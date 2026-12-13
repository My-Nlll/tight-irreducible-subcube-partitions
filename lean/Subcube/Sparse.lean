import Subcube.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Sparse families of marked triples

Count triples with multiplicity across distinct marks. Two maximal
saturated vertex sets cannot share two vertices. Counting over these
sets gives both the rank inequality and the exchange argument we need.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

abbrev Triple (ι : Type) := ι × ι × ι

def vertices (e : Triple ι) : Finset ι := {e.1, e.2.1, e.2.2}

theorem vertices_sub {e : Triple ι} {U : Finset ι} :
    vertices e ⊆ U ↔ e.1 ∈ U ∧ e.2.1 ∈ U ∧ e.2.2 ∈ U := by
  simp [vertices, insert_subset_iff]

theorem triple_size {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    #(vertices (i,j,k)) = 3 := by simp [vertices, hij, hik, hjk]

def inside (B : Finset (Triple ι)) (U : Finset ι) := B.filter fun e => vertices e ⊆ U

structure Sparse (B : Finset (Triple ι)) : Prop where
  size : ∀ e ∈ B, #(vertices e) = 3
  bound : ∀ U, 2 ≤ #U → #(inside B U) + 2 ≤ #U

def Full (B : Finset (Triple ι)) (U : Finset ι) : Prop :=
  3 ≤ #U ∧ #(inside B U) + 2 = #U

def Spans (B : Finset (Triple ι)) (e : Triple ι) : Prop :=
  ∃ U, Full B U ∧ vertices e ⊆ U

variable {B D : Finset (Triple ι)} {U V : Finset ι} {e : Triple ι}

theorem mem_inside : e ∈ inside B U ↔ e ∈ B ∧ vertices e ⊆ U := mem_filter

theorem inside_sub : inside B U ⊆ B := filter_subset _ _

theorem sparse_empty : Sparse (∅ : Finset (Triple ι)) := by
  constructor
  · simp
  · simp [inside]

theorem Full.mono (h : Full B U) (hD : Sparse D) (hs : B ⊆ D) : Full D U := by
  have hle : inside B U ⊆ inside D U := by
    intro e he
    exact mem_inside.mpr ⟨hs (mem_inside.mp he).1, (mem_inside.mp he).2⟩
  have hl := card_le_card hle
  obtain ⟨hU, hc⟩ := h
  have hh := hD.bound U (by omega)
  exact ⟨hU, by omega⟩

theorem Spans.mono (h : Spans B e) (hD : Sparse D) (hs : B ⊆ D) : Spans D e := by
  obtain ⟨U, hu, he⟩ := h
  exact ⟨U, hu.mono hD hs, he⟩

namespace Sparse
variable (h : Sparse B)
include h

theorem spans_mem (he : e ∈ B) : Spans B e := by
  have hs := h.size e he
  have hl : 0 < #(inside B (vertices e)) :=
    card_pos.mpr ⟨e, mem_inside.mpr ⟨he, subset_refl _⟩⟩
  have hh := h.bound (vertices e) (by omega)
  exact ⟨vertices e, ⟨by omega, by omega⟩, subset_refl _⟩

theorem extend (hs : #(vertices e) = 3) (hn : ¬Spans B e) : Sparse (insert e B) := by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha'
    · exact hs
    · exact h.size a ha'
  intro U hu
  have hb := h.bound U hu
  unfold inside at *
  rw [filter_insert]
  split
  · rename_i he
    have hle := card_le_card he
    have hc := card_insert_le e (B.filter fun a => vertices a ⊆ U)
    by_contra! hlt
    apply hn
    exact ⟨U, ⟨by omega, by unfold inside; omega⟩, he⟩
  exact hb

theorem full_union (hu : Full B U) (hv : Full B V) (hi : 2 ≤ #(U ∩ V)) :
    Full B (U ∪ V) := by
  have hsub : inside B U ∪ inside B V ⊆ inside B (U ∪ V) := by
    intro a ha
    rcases mem_union.mp ha with h'|h'
    · obtain ⟨hb, he⟩ := mem_inside.mp h'
      exact mem_inside.mpr ⟨hb, he.trans subset_union_left⟩
    · obtain ⟨hb, he⟩ := mem_inside.mp h'
      exact mem_inside.mpr ⟨hb, he.trans subset_union_right⟩
  have hisub : inside B U ∩ inside B V ⊆ inside B (U ∩ V) := by
    intro a ha
    obtain ⟨ha₁, ha₂⟩ := mem_inter.mp ha
    obtain ⟨hb, he⟩ := mem_inside.mp ha₁
    exact mem_inside.mpr ⟨hb, subset_inter he (mem_inside.mp ha₂).2⟩
  have h₁ := card_le_card hsub
  have h₂ := card_le_card hisub
  have h₃ := card_union_add_card_inter (inside B U) (inside B V)
  have h₄ := card_union_add_card_inter U V
  have h₅ := h.bound (U ∩ V) hi
  have h₆ := card_le_card (subset_union_left (s₁ := U) (s₂ := V))
  obtain ⟨hU, hU'⟩ := hu
  have hV' := hv.2
  have h₇ := h.bound (U ∪ V) (by omega)
  exact ⟨by omega, by omega⟩

end Sparse

variable [Fintype ι]

def blocks (B : Finset (Triple ι)) : Finset (Finset ι) :=
  (univ : Finset ι).powerset.filter fun U => Full B U ∧ ∀ V, Full B V → U ⊆ V → V = U

theorem mem_blocks : U ∈ blocks B ↔ Full B U ∧ ∀ V, Full B V → U ⊆ V → V = U := by
  simp [blocks]

theorem Spans.block (he : Spans B e) : ∃ U ∈ blocks B, vertices e ⊆ U := by
  let s := (univ : Finset ι).powerset.filter fun U => Full B U ∧ vertices e ⊆ U
  have hs : s.Nonempty := by
    obtain ⟨U, hu, hsub⟩ := he
    exact ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hu, hsub⟩⟩
  obtain ⟨U, hm, hmax⟩ := exists_max_image s card hs
  obtain ⟨hu, hsub⟩ := (mem_filter.mp hm).2
  refine ⟨U, mem_blocks.mpr ⟨hu, fun V hv hle => ?_⟩, hsub⟩
  have hv' : V ∈ s := mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _), hv, hsub.trans hle⟩
  exact (eq_of_subset_of_card_le hle (hmax V hv')).symm

namespace Sparse

variable (h : Sparse B)
include h

theorem block_eq (hu : U ∈ blocks B) (hv : V ∈ blocks B)
    (hi : 2 ≤ #(U ∩ V)) : U = V := by
  obtain ⟨hU, hm⟩ := mem_blocks.mp hu
  obtain ⟨hV, hn⟩ := mem_blocks.mp hv
  have hfull := h.full_union hU hV hi
  exact (hm _ hfull subset_union_left).symm.trans (hn _ hfull subset_union_right)

theorem block_pair (hu : U ∈ blocks B) (hv : V ∈ blocks B) {i j : ι}
    (hij : i ≠ j) (hiu : i ∈ U) (hju : j ∈ U) (hiv : i ∈ V) (hjv : j ∈ V) :
    U = V :=
  h.block_eq hu hv
    (one_lt_card.mpr ⟨i, mem_inter.mpr ⟨hiu, hiv⟩, j, mem_inter.mpr ⟨hju, hjv⟩, hij⟩)

theorem block_sum : (∑ U ∈ blocks B, #(inside B U)) = #B := by
  have hdis : (↑(blocks B) : Set (Finset ι)).PairwiseDisjoint (inside B) := by
    intro U hu V hv hn
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨hm, hs⟩ := mem_inside.mp ha
    have hc := card_le_card (subset_inter hs (mem_inside.mp hb).2)
    have ht := h.size a hm
    exact hn (h.block_eq hu hv (by omega))
  have he : (blocks B).biUnion (inside B) = B := by
    ext a
    rw [mem_biUnion]
    constructor
    · rintro ⟨_, _, ha⟩
      exact inside_sub ha
    intro ha
    obtain ⟨U, hu, hs⟩ := (h.spans_mem ha).block
    exact ⟨U, hu, mem_inside.mpr ⟨ha, hs⟩⟩
  rw [← card_biUnion hdis, he]

theorem count {α : Type} {s : Finset α} (f : Finset ι → Finset α)
    (hc : ∀ a ∈ s, ∃ U ∈ blocks B, a ∈ f U)
    (hb : ∀ U ∈ blocks B, #(f U) + 2 ≤ #U) : #s ≤ #B := by
  have hle : s ⊆ (blocks B).biUnion f := fun a ha => mem_biUnion.mpr (hc a ha)
  refine (card_le_card hle).trans (card_biUnion_le.trans ?_)
  rw [← h.block_sum]
  apply sum_le_sum
  intro U hu
  have he := (mem_blocks.mp hu).1.2
  have hl := hb U hu
  omega

theorem count_spanned (hD : Sparse D) (hs : ∀ e ∈ D, Spans B e) : #D ≤ #B := by
  apply h.count (inside D)
  · intro e he
    obtain ⟨U, hu, hsub⟩ := (hs e he).block
    exact ⟨U, hu, mem_inside.mpr ⟨he, hsub⟩⟩
  intro U hu
  have hc := (mem_blocks.mp hu).1.1
  exact hD.bound _ (by omega)

end Sparse
end Subcube
