import Subcube.Tiles

/-! # What changes when a subpartition is collapsed -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

def collapse (P : Finset (Cell ι)) (d : Cell ι) (Q : Finset (Cell ι)) :=
  insert d (P \ Q)

structure Refinement (c : Cell ι) (P : Finset (Cell ι))
    (d : Cell ι) (Q : Finset (Cell ι)) : Prop where
  outer : Tiles c P
  inner : Tiles d Q
  sub : Q ⊆ P

variable {P Q : Finset (Cell ι)} {c d a : Cell ι} {i : ι}

theorem of_collapsed (ha : a ∈ collapse P d Q) : a = d ∨ a ∈ P ∧ a ∉ Q := by
  simpa only [collapse, mem_insert, mem_sdiff] using ha

theorem in_collapse (ha : a ∈ P) (hn : a ∉ Q) (d : Cell ι) :
    a ∈ collapse P d Q := mem_insert_of_mem (mem_sdiff.mpr ⟨ha, hn⟩)

theorem merged_mem (P Q : Finset (Cell ι)) (d : Cell ι) :
    d ∈ collapse P d Q := mem_insert_self _ _

namespace Refinement

variable (r : Refinement c P d Q)
include r

theorem contained : Contains c d := r.outer.parent r.sub r.inner

theorem excluded (ha : a ∈ P) (hn : a ∉ Q) : ¬ Meets a d := by
  rintro ⟨x, hx, he⟩
  obtain ⟨b, hb, hx'⟩ := (r.inner.fits_iff x).mp he
  exact hn ((r.outer.uniq (r.sub hb) ha hx' hx) ▸ hb)

theorem coarse : Tiles c (collapse P d Q) := by
  constructor
  · ext x
    change (∃ a ∈ collapse P d Q, Fits a x) ↔ Fits c x
    constructor
    · rintro ⟨a, ha, hx⟩
      rcases of_collapsed ha with rfl|⟨ha', _⟩
      · exact r.contained x hx
      · exact r.outer.contains ha' x hx
    intro hx
    obtain ⟨a, ha, he⟩ := (r.outer.fits_iff _).mp hx
    by_cases hq : a ∈ Q
    · exact ⟨d, merged_mem _ _ _, r.inner.contains hq _ he⟩
    exact ⟨a, in_collapse ha hq _, he⟩
  intro a b x ha hb hx hy
  rcases of_collapsed ha with rfl|⟨ha', haQ⟩ <;>
    rcases of_collapsed hb with rfl|⟨hb', hbQ⟩
  · rfl
  · exact (r.excluded hb' hbQ ⟨x, hy, hx⟩).elim
  · exact (r.excluded ha' haQ ⟨x, hx, hy⟩).elim
  · exact r.outer.uniq ha' hb' hx hy

theorem card : #(collapse P d Q) + #Q = #P + 1 := by
  have hn : d ∉ P \ Q := by
    intro e
    obtain ⟨ha, hb⟩ := mem_sdiff.mp e
    obtain ⟨x, hx⟩ := has_point d
    exact r.excluded ha hb ⟨x, hx, hx⟩
  rw [collapse, card_insert_of_notMem hn, card_sdiff_of_subset r.sub]
  have := card_le_card r.sub
  omega

theorem inherits (hu : Universal c (collapse P d Q) i) : Universal c P i := by
  refine ⟨hu.1, fun a ha => ?_⟩
  by_cases hq : a ∈ Q
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hu.2 _ (merged_mem _ _ _))
    simp [(r.inner.contains hq).at_bit hv]
  exact hu.2 _ (in_collapse ha hq _)

variable [Fintype ι]

theorem inner_free (hi : i ∈ active d Q) : c i = none := by
  cases he : c i with
  | none => rfl
  | some v =>
    have hne := (mem_active.mp hi).1
    rw [r.contained.at_bit he] at hne
    contradiction

theorem active_union : active c P = active c (collapse P d Q) ∪ active d Q := by
  ext i
  rw [mem_union]
  constructor
  · intro hi
    obtain ⟨hc, a, ha, he⟩ := mem_active.mp hi
    by_cases hq : a ∈ Q
    · by_cases hd : d i = none
      · exact Or.inr (mem_active.mpr ⟨hd, a, hq, he⟩)
      exact Or.inl (mem_active.mpr ⟨hc, d, merged_mem _ _ _, hd⟩)
    exact Or.inl (mem_active.mpr ⟨hc, a, in_collapse ha hq d, he⟩)
  rintro (hi|hi)
  · obtain ⟨hc, a, ha, he⟩ := mem_active.mp hi
    rcases of_collapsed ha with rfl|⟨ha', _⟩
    · obtain ⟨b, hb⟩ := r.inner.nonempty
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp he
      exact mem_active.mpr ⟨hc, b, r.sub hb, by simp [(r.inner.contains hb).at_bit hv]⟩
    exact mem_active.mpr ⟨hc, a, ha', he⟩
  obtain ⟨a, ha, he⟩ := (mem_active.mp hi).2
  exact mem_active.mpr ⟨r.inner_free hi, a, r.sub ha, he⟩

theorem event_coarse (hi : i ∉ active d Q) :
    event P i = event (collapse P d Q) i := by
  funext x
  apply propext
  constructor
  · rintro ⟨a, ha, he, hx⟩
    by_cases hq : a ∈ Q
    · rw [r.inner.outside hq hi] at he
      exact ⟨d, merged_mem _ _ _, he, r.inner.contains hq _ hx⟩
    exact ⟨a, in_collapse ha hq d, he, hx⟩
  rintro ⟨a, ha, he, hx⟩
  rcases of_collapsed ha with rfl|⟨ha', _⟩
  · obtain ⟨b, hb, hy⟩ := (r.inner.fits_iff _).mp hx
    exact ⟨b, r.sub hb, by rwa [r.inner.outside hb hi], hy⟩
  exact ⟨a, ha', he, hx⟩

theorem event_inner (hi : i ∈ active d Q) (hn : i ∉ active c (collapse P d Q)) :
    event P i = event Q i := by
  funext x
  apply propext
  constructor
  · rintro ⟨a, ha, he, hx⟩
    have hq : a ∈ Q := by
      by_contra hne
      exact he ((r.coarse.outside (in_collapse ha hne d) hn).trans (r.inner_free hi))
    exact ⟨a, hq, he, hx⟩
  exact fun ⟨a, ha, he, hx⟩ => ⟨a, r.sub ha, he, hx⟩

def repeats (c : Cell ι) (P : Finset (Cell ι)) (d : Cell ι) (Q : Finset (Cell ι)) :=
  active c (collapse P d Q) ∩ active d Q

theorem active_card : #(active c P) + #(repeats c P d Q) =
    #(active c (collapse P d Q)) + #(active d Q) := by
  rw [r.active_union]
  exact card_union_add_card_inter _ _

theorem irregular_bound :
    #(irregular c P) ≤ #(irregular c (collapse P d Q)) + #(irregular d Q) +
      #(repeats c P d Q) := by
  have hsub : irregular c P ⊆
      (irregular c (collapse P d Q) ∪ irregular d Q) ∪ repeats c P d Q := by
    intro i hi
    obtain ⟨hact, he⟩ := mem_filter.mp hi
    rw [r.active_union, mem_union] at hact
    by_cases hq : i ∈ active d Q
    · by_cases hb : i ∈ active c (collapse P d Q)
      · exact mem_union_right _ (mem_inter.mpr ⟨hb, hq⟩)
      rw [r.event_inner hq hb] at he
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, he⟩))
    rw [r.event_coarse hq] at he
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hact.resolve_right hq, he⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl))

theorem preserve_coarse (ha : a ∈ critical (collapse P d Q) i)
    (hd : a ≠ d) (hi : i ∉ active d Q) : a ∈ critical P i ∧ a ∉ Q := by
  obtain ⟨hm, hn, hu⟩ := mem_critical.mp ha
  obtain ⟨haP, haQ⟩ := (of_collapsed hm).resolve_left hd
  refine ⟨mem_critical.mpr ⟨haP, hn, fun b hb he => ?_⟩, haQ⟩
  by_cases hbQ : b ∈ Q
  · rw [r.inner.outside hbQ hi] at he
    exact (hd (hu _ (merged_mem _ _ _) he).symm).elim
  exact hu b (in_collapse hb hbQ d) he

theorem preserve_inner (ha : a ∈ critical Q i) (hi : i ∈ active d Q)
    (hn : i ∉ active c (collapse P d Q)) : a ∈ critical P i ∧ a ∈ Q := by
  obtain ⟨hm, he, hu⟩ := mem_critical.mp ha
  refine ⟨mem_critical.mpr ⟨r.sub hm, he, fun b hb hba => ?_⟩, hm⟩
  by_cases hq : b ∈ Q
  · exact hu b hq hba
  exact (he (hba.symm.trans
    ((r.coarse.outside (in_collapse hb hq d) hn).trans (r.inner_free hi)))).elim

/-- The extra 1 is needed only when the merged cell was singular.
Each repeated coordinate can destroy at most two witnesses on each side. -/
theorem singular_bound :
    #(singular c (collapse P d Q)) + #(singular d Q) ≤ #(singular c P) +
      (if d ∈ singular c (collapse P d Q) then 1 else 0) + 4 * #(repeats c P d Q) := by
  let R := collapse P d Q
  let U := repeats c P d Q
  have hs : (singular c R).erase d ⊆ (singular c P \ Q) ∪ U.biUnion (critical R) := by
    intro a ha
    obtain ⟨hd, hm⟩ := mem_erase.mp ha
    obtain ⟨i, hi, hc⟩ := mem_singular.mp hm
    by_cases hq : i ∈ active d Q
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_inter.mpr ⟨hi, hq⟩, hc⟩)
    obtain ⟨ha', hn⟩ := r.preserve_coarse hc hd hq
    have hiP : i ∈ active c P := by rw [r.active_union]; exact mem_union_left _ hi
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_singular.mpr ⟨i, hiP, ha'⟩, hn⟩)
  have ht : singular d Q ⊆ (singular c P ∩ Q) ∪ U.biUnion (critical Q) := by
    intro a ha
    obtain ⟨i, hi, hc⟩ := mem_singular.mp ha
    by_cases hb : i ∈ active c R
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_inter.mpr ⟨hb, hi⟩, hc⟩)
    obtain ⟨ha', hq⟩ := r.preserve_inner hc hi hb
    have hiP : i ∈ active c P := by rw [r.active_union]; exact mem_union_right _ hi
    exact mem_union_left _ (mem_inter.mpr ⟨mem_singular.mpr ⟨i, hiP, ha'⟩, hq⟩)
  have h₁ := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (critical_union_bound R U)))
  have h₂ := (card_le_card ht).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (critical_union_bound Q U)))
  have h₅ := card_sdiff_add_card_inter (singular c P) Q
  have h₆ : #((singular c R).erase d) + (if d ∈ singular c R then 1 else 0)
      = #(singular c R) := by
    split
    · exact card_erase_add_one ‹_›
    · rw [erase_eq_of_notMem ‹_›, add_zero]
  change #(singular c R) + #(singular d Q) ≤
    #(singular c P) + (if d ∈ singular c R then 1 else 0) + 4 * #U
  omega

end Refinement

end Subcube
