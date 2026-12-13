import Subcube.Capacity
import Subcube.Order

/-! # An ordered pair of successors at every non-root coordinate -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

private theorem two_exits {M : Finset ι} {J : Finset (Triple ι)}
    (hs : Sparse J) (g : ι → Triple ι) (hg : ∀ i ∈ M, g i ∈ J ∧ (g i).1 = i) :
    Ordering.TwoExits (fun i j => j = (g i).2.1 ∨ j = (g i).2.2) M := by
  intro X hx hX a
  by_contra hn
  let U := insert a X
  have sub (i) (hi : i ∈ X) : vertices (g i) ⊆ U := by
    have he : (g i).1 = i := (hg i (hx hi)).2
    have ends (j) (hj : j = (g i).2.1 ∨ j = (g i).2.2) : j ∈ U := by
      by_contra h
      exact hn ⟨i, hi, j, hj, fun e => h (mem_insert_of_mem e),
        fun e => h (mem_insert.mpr (Or.inl e))⟩
    exact vertices_sub.mpr ⟨he.symm ▸ (mem_insert_of_mem hi : i ∈ insert a X),
      ends _ (Or.inl rfl), ends _ (Or.inr rfl)⟩
  have hsub : X ⊆ (inside J U).image Prod.fst := fun i hi =>
    mem_image.mpr ⟨g i, mem_inside.mpr ⟨(hg _ (hx hi)).1, sub _ hi⟩, (hg _ (hx hi)).2⟩
  have hle : #X ≤ #(inside J U) := (card_le_card hsub).trans card_image_le
  obtain ⟨i, hi⟩ := hX
  have hle' := card_le_card (sub i hi)
  rw [hs.size _ (hg _ (hx hi)).1] at hle'
  have hbound := hs.bound U (by omega)
  have hup : #U ≤ #X + 1 := card_insert_le _ _
  omega

namespace IsPartition

variable [Fintype ι] {P : Finset (Cell ι)} (h : IsPartition P)

/-- The combinatorial input to the triangular pairing. -/
theorem ordered_choices (hn : 3 ≤ Fintype.card ι) (ht : Tight P) (irr : Irreducible P) :
    ∃ M : Finset ι, #M + 2 = Fintype.card ι ∧
    ∃ f : ι → ℕ, ∀ i ∈ M,
      ∃ j k, h.Allowed i j k ∧ f j < f i ∧ f i < f k := by
  have hu : 1 < #(univ : Finset ι) := by rw [card_univ]; omega
  obtain ⟨r, _, s, _, hrs⟩ := one_lt_card.mp hu
  letI : Nontrivial ι := ⟨r, s, hrs⟩
  let M := (univ : Finset ι) \ {r, s}
  have hr : r ∉ M := by simp [M]
  have hs : s ∉ M := by simp [M]
  have hm (i) : i ∈ M ∨ i = r ∨ i = s := by simp [M]; tauto
  have hc : #M + 2 = Fintype.card ι := by
    dsimp [M]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hrs]
    omega
  obtain ⟨J, rep⟩ := Selection.select h.valid sparse_empty (h.options_enough ht irr hrs hr hs)
  let g (i : ι) := if hi : i ∈ M then (rep.represented i hi).choose else (i,i,i)
  have hg (i) (hi : i ∈ M) : g i ∈ J ∧ (g i).1 = i ∧ h.OptionAt (g i) := by
    rw [show g i = (rep.represented i hi).choose by simp [g, hi]]
    exact (rep.represented i hi).choose_spec
  have hex := two_exits rep.sparse g (fun i hi => ⟨(hg i hi).1, (hg i hi).2.1⟩)
  obtain ⟨f, hf⟩ := Ordering.from_roots hr hm hex
  refine ⟨M, hc, f, fun i hi => ?_⟩
  have hopt : h.Allowed i (g i).2.1 (g i).2.2 := by
    have ho := (hg i hi).2.2
    unfold OptionAt at ho
    rwa [(hg i hi).2.1] at ho
  obtain ⟨⟨j, hj, hj'⟩, k, hk, hk'⟩ := hf i hi
  refine ⟨j, k, ?_, hj', hk'⟩
  rcases hj with rfl|rfl <;> rcases hk with rfl|rfl
  · omega
  · exact hopt
  · exact hopt.swap
  · omega

end IsPartition

end Subcube
