import Subcube.Tree
import Subcube.Volumes

/-! # Geometry of the three-dimensional leaves -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable [Fintype ι] {c a : Cell ι} {P : Finset (Cell ι)} {i : ι}

def localSupport (c : Cell ι) (a : Cell ι) :=
  univ.filter fun i => c i = none ∧ a i ≠ none

def gaps (P : Finset (Cell ι)) (i : ι) := P.filter fun a => a i = none

theorem mem_support : i ∈ localSupport c a ↔ c i = none ∧ a i ≠ none := by
  simp [localSupport]

omit [Fintype ι] in
theorem gap_counts (P : Finset (Cell ι)) (i : ι) :
    #(gaps P i) + #(signCells P i false) + #(signCells P i true) = #P := by
  simp only [gaps, signCells, card_filter, ← sum_add_distrib]
  conv => rhs; rw [card_eq_sum_ones]
  apply sum_congr rfl
  intro a _
  cases e : a i with
  | none => simp
  | some b => cases b <;> simp

theorem Tiles.support_pos (h : Tiles c P) (hn : 1 < #P) (ha : a ∈ P) :
    0 < #(localSupport c a) := by
  by_contra! he
  have heq : a = c := by
    funext j
    cases hj : c j with
    | some v => exact (h.contains ha).at_bit hj
    | none =>
      by_contra hd
      exact he.not_gt (card_pos.mpr ⟨j, mem_support.mpr ⟨hj, hd⟩⟩)
  exact hn.not_ge (h.ambient_small (heq ▸ ha))

theorem Tiles.universal_of_facet (h : Tiles c P) (ha : a ∈ P)
    (hs : localSupport c a = {i}) : Universal c P i := by
  obtain ⟨hc, hi⟩ := mem_support.mp (hs.symm ▸ mem_singleton_self i : i ∈ localSupport c a)
  refine ⟨hc, fun b hb he => ?_⟩
  obtain ⟨x, hx⟩ := has_point a
  let y := complete b x
  have hy : Fits b y := fits_complete _ _
  have hf : Fits a y := by
    intro j v hj
    cases e : c j with
    | none =>
      have hj' : j ∈ localSupport c a := mem_support.mpr ⟨e, by simp [hj]⟩
      rw [hs, mem_singleton] at hj'
      subst j
      simp [y, complete, he, hx _ _ hj]
    | some u =>
      have eq := (h.contains ha).at_bit e
      have hcy := h.contains hb y hy j u e
      grind
  exact hi ((h.uniq hb ha hy hf) ▸ he)

theorem volume_ratio (hc : Contains c a) :
    volume (Fits c) = volume (Fits a) * 2 ^ #(localSupport c a) := by
  have he : freeCoords c = freeCoords a ∪ localSupport c a := by
    ext i
    simp only [freeCoords, mem_filter, mem_univ, true_and, mem_union, mem_support]
    cases e : c i with
    | none => tauto
    | some b => simp [hc.at_bit e]
  have hd : Disjoint (freeCoords a) (localSupport c a) := by
    exact disjoint_left.mpr fun _ hi hj => (mem_support.mp hj).2 (mem_filter.mp hi).2
  rw [face_volume, face_volume, he, card_union_of_disjoint hd, pow_add]

namespace AtomicFive

variable (ha : AtomicFive c P) (h : Tiles c P)
include ha h

theorem no_universal (hi : i ∈ active c P) : ¬ Universal c P i := by
  letI : Nontrivial ↥(active c P) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_coe, ha.2.1]; decide)
  intro hu
  apply h.local_part.not_always Tiles.local_tight (h.local_irr ha.1) ⟨i, hi⟩
  intro x
  have hm := h.local_part.mem x
  obtain ⟨a, hm', he⟩ := mem_image.mp hm
  unfold IsPartition.Uses
  rw [← he]
  exact hu.2 _ hm'

theorem counts (hi : i ∈ active c P) :
    #(gaps P i) = 1 ∧ ∀ v, #(signCells P i v) = 2 := by
  have hc := ha.2.1
  have hp := ha.2.2
  have hs := h.nonsingular (h.large_atom ha.1 (by omega)).2.2
  have hne : 0 < #(gaps P i) := by
    by_contra! he
    apply ha.no_universal h hi
    exact ⟨(mem_active.mp hi).1, fun a hm hv =>
      he.not_gt (card_pos.mpr ⟨a, mem_filter.mpr ⟨hm, hv⟩⟩)⟩
  have h0 := hs i hi false
  have h1 := hs i hi true
  have := gap_counts P i
  exact ⟨by omega, fun v => by cases v <;> omega⟩

theorem support_ge (hm : a ∈ P) : 2 ≤ #(localSupport c a) := by
  have hp := ha.2.2
  have hpos := h.support_pos (by omega) hm
  by_contra! hn
  obtain ⟨j, hj⟩ := card_eq_one.mp (show #(localSupport c a) = 1 by omega)
  have hu := h.universal_of_facet hm hj
  exact ha.no_universal h (hu.active_mem h) hu

theorem edge (hi : i ∈ active c P) (hg : a ∈ gaps P i) :
    localSupport c a = (active c P).erase i ∧ #(localSupport c a) = 2 := by
  obtain ⟨hm, he⟩ := mem_filter.mp hg
  have sub : localSupport c a ⊆ (active c P).erase i := by
    intro j hj
    obtain ⟨cj, aj⟩ := mem_support.mp hj
    exact mem_erase.mpr ⟨by grind, mem_active.mpr ⟨cj, a, hm, aj⟩⟩
  have hc := ha.2.1
  have hl := ha.support_ge h hm
  have hu := card_le_card sub
  have hr := card_erase_of_mem hi
  exact ⟨eq_of_subset_of_card_le sub (by omega), by omega⟩

/-- One edge is free at i. It occupies one quarter of the ambient face. -/
theorem three_quarters (hi : i ∈ active c P) :
    4 * volume (event P i) = 3 * volume (Fits c) := by
  obtain ⟨a, he⟩ := card_eq_one.mp (ha.counts h hi).1
  have hg : a ∈ gaps P i := he.symm ▸ mem_singleton_self _
  have hn := (ha.edge h hi hg).2
  obtain ⟨hm, hf⟩ := mem_filter.mp hg
  have hc := volume_ratio (h.contains hm)
  rw [hn] at hc
  let V := univ.filter (Fits a)
  let W := univ.filter (event P i)
  have hd : Disjoint V W := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨b, hb, hb', hy⟩ := (mem_filter.mp hx').2
    exact hb' ((h.uniq hm hb (mem_filter.mp hx).2 hy) ▸ hf)
  have hu : V ∪ W = univ.filter (Fits c) := by
    ext x
    simp only [V, W, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (hx|⟨b, hb, _, hx⟩)
      · exact h.contains hm x hx
      · exact h.contains hb x hx
    intro hx
    obtain ⟨b, hb, hy⟩ := (h.fits_iff x).mp hx
    by_cases hv : b i = none
    · have hb' : b ∈ gaps P i := mem_filter.mpr ⟨hb, hv⟩
      rw [he, mem_singleton] at hb'
      exact Or.inl (hb' ▸ hy)
    exact Or.inr ⟨b, hb, hv, hy⟩
  have hvol : volume (Fits c) = volume (Fits a) + volume (event P i) :=
    (congrArg card hu.symm).trans (card_union_of_disjoint hd)
  norm_num at hc
  omega

theorem not_dyadic (hi : i ∈ active c P) :
    ¬ ∃ k : ℕ, volume (event P i) * 2^k = 2^Fintype.card ι := by
  rintro ⟨k, hk⟩
  have hd : 3 ∣ 4 * 2 ^ Fintype.card ι := by
    rw [← hk, ← mul_assoc, ha.three_quarters h hi, mul_assoc]
    exact dvd_mul_right _ _
  have hd' : 3 ∣ 2 ^ (Fintype.card ι + 2) := by rw [pow_add, mul_comm]; exact hd
  have hpow (n : ℕ) : ¬ 3 ∣ 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  exact hpow _ hd'

end AtomicFive

end Subcube
