import Subcube.Structure

/-! # Splitting along a coordinate fixed by every cell -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable {P : Finset (Cell ι)} {c a : Cell ι} {i j : ι} {b : Bool}

def half (c : Cell ι) (i : ι) (b : Bool) : Cell ι := fun j =>
  if j = i then some b else c j

theorem mem_sign : a ∈ signCells P i b ↔ a ∈ P ∧ a i = some b := mem_filter

theorem fits_half {x : Word ι} (hc : c i = none) :
    Fits (half c i b) x ↔ Fits c x ∧ x i = b := by
  constructor
  · intro hx
    refine ⟨fun j v he => ?_, hx i b (by simp [half])⟩
    have hn : j ≠ i := by grind
    exact hx j v (by simp [half, hn, he])
  rintro ⟨hx, he⟩ j v hj
  by_cases hn : j = i
  · subst j
    simp [half] at hj
    exact he.trans hj
  exact hx j v (by simpa [half, hn] using hj)

def sideVars [Fintype ι] (c : Cell ι) (P : Finset (Cell ι)) (i : ι) (b : Bool) :=
  active (half c i b) (signCells P i b)

section
variable [Fintype ι]

theorem mem_side : j ∈ sideVars c P i b ↔
    j ≠ i ∧ c j = none ∧ ∃ a ∈ signCells P i b, a j ≠ none := by
  rw [sideVars, mem_active]
  by_cases he : j = i <;> simp [half, he]

omit [Fintype ι] in
theorem sign_sub : signCells P i b ⊆ P := filter_subset _ _

theorem side_sub : sideVars c P i b ⊆ active c P := by
  intro j hj
  obtain ⟨_, hc, a, ha, he⟩ := mem_side.mp hj
  exact mem_active.mpr ⟨hc, a, sign_sub ha, he⟩

end

namespace Universal
variable (hu : Universal c P i)
include hu

theorem signs (ha : a ∈ P) : a ∈ signCells P i b ∨ a ∈ signCells P i (!b) := by
  have he := hu.2 a ha
  simp only [mem_sign, ha, true_and]
  cases b <;> cases hx : a i with
  | none => contradiction
  | some v => cases v <;> simp

theorem sides (h : Tiles c P) (b : Bool) :
    Tiles (half c i b) (signCells P i b) := by
  refine h.restrict (filter_subset _ _) ?_
  ext x
  change (∃ a ∈ signCells P i b, Fits a x) ↔ Fits (half c i b) x
  rw [fits_half hu.1]
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨hm, he⟩ := mem_sign.mp ha
    exact ⟨h.contains hm x hx, hx i b he⟩
  rintro ⟨hx, he⟩
  obtain ⟨a, ha, hf⟩ := (h.fits_iff _).mp hx
  exact ⟨a, mem_sign.mpr ⟨ha, (hf.value (hu.2 _ ha)).trans (congrArg some he)⟩, hf⟩

variable [Fintype ι]

theorem active_mem (h : Tiles c P) : i ∈ active c P := by
  obtain ⟨a, ha⟩ := h.nonempty
  exact mem_active.mpr ⟨hu.1, a, ha, hu.2 _ ha⟩

theorem sign_card :
    #(signCells P i false) + #(signCells P i true) = #P := by
  have he : signCells P i false ∪ signCells P i true = P := by
    ext a
    rw [mem_union]
    exact ⟨fun h => h.elim (fun e => sign_sub e) (fun e => sign_sub e), hu.signs (b := false)⟩
  have hd : Disjoint (signCells P i false) (signCells P i true) := by
    apply disjoint_left.mpr
    intro a ha hb
    have ea := (mem_sign.mp ha).2
    have eb := (mem_sign.mp hb).2
    grind
  exact (card_union_of_disjoint hd).symm.trans (congrArg card he)

theorem side_union (h : Tiles c P) :
    active c P = insert i (sideVars c P i false ∪ sideVars c P i true) := by
  apply Subset.antisymm
  · intro j hj
    by_cases he : j = i
    · exact mem_insert.mpr (.inl he)
    obtain ⟨hc, a, ha, hn⟩ := mem_active.mp hj
    apply mem_insert_of_mem
    rcases hu.signs (b := false) ha with hl|hr
    · exact mem_union_left _ (mem_side.mpr ⟨he, hc, a, hl, hn⟩)
    · exact mem_union_right _ (mem_side.mpr ⟨he, hc, a, hr, hn⟩)
  exact insert_subset_iff.mpr ⟨hu.active_mem h, union_subset side_sub side_sub⟩

theorem side_count (h : Tiles c P) :
    #(active c P) + #(sideVars c P i false ∩ sideVars c P i true) =
    #(sideVars c P i false) + #(sideVars c P i true) + 1 := by
  have hn : i ∉ sideVars c P i false ∪ sideVars c P i true := by simp [mem_side]
  rw [hu.side_union h, card_insert_of_notMem hn]
  have := card_union_add_card_inter (sideVars c P i false) (sideVars c P i true)
  omega

theorem lost (hs : Nonsingular c P) (b : Bool) :
    #(singular (half c i b) (signCells P i b)) ≤
      2 * #(sideVars c P i b ∩ sideVars c P i (!b)) := by
  refine (card_le_card ?_).trans
    (critical_union_bound (signCells P i b) (sideVars c P i b ∩ sideVars c P i (!b)))
  intro a ha
  obtain ⟨j, hj, hc⟩ := mem_singular.mp ha
  have hj' : j ∈ sideVars c P i (!b) := by
    obtain ⟨hne, hjc, _⟩ := mem_side.mp hj
    obtain ⟨hm, hn, he⟩ := mem_critical.mp hc
    by_contra hh
    have hcrit : a ∈ critical P j := by
      refine mem_critical.mpr ⟨sign_sub hm, hn, fun d hd he' => ?_⟩
      rcases hu.signs (b := b) hd with hd'|hd'
      · exact he d hd' he'
      exact (hh (mem_side.mpr ⟨hne, hjc, d, hd', by rwa [he']⟩)).elim
    have hm' : a ∈ singular c P := mem_singular.mpr ⟨j, side_sub hj, hcrit⟩
    simp [hs.empty] at hm'
  exact mem_biUnion.mpr ⟨j, mem_inter.mpr ⟨hj, hj'⟩, hc⟩

theorem parent_nonsingular (h : Tiles c P) (hs : ∀ b,
    Nonsingular (half c i b) (signCells P i b)) (hc : ∀ b, 1 < #(signCells P i b)) :
    Nonsingular c P := by
  intro j hj v
  have hsub (b : Bool) : signCells (signCells P i b) j v ⊆ signCells P j v := by
    intro a ha
    obtain ⟨hm, he⟩ := mem_sign.mp ha
    exact mem_sign.mpr ⟨sign_sub hm, he⟩
  rw [hu.side_union h, mem_insert, mem_union] at hj
  rcases hj with rfl|hl|hr
  · exact hc v
  · exact (hs false j hl v).trans (card_le_card (hsub _))
  · exact (hs true j hr v).trans (card_le_card (hsub _))

theorem split_equality (h : Tiles c P) (hs : Nonsingular c P)
    (he : 5 * (#(active c P) + 1) = 4 * #P) :
    Disjoint (sideVars c P i false) (sideVars c P i true) ∧
    ∀ b, 1 < #(signCells P i b) ∧ #(signCells P i b) < #P ∧
      Nonsingular (half c i b) (signCells P i b) ∧
      5 * (#(sideVars c P i b) + 1) = 4 * #(signCells P i b) := by
  have h₀ : 1 < #(signCells P i false) := hs i (hu.active_mem h) false
  have h₁ : 1 < #(signCells P i true) := hs i (hu.active_mem h) true
  have h₂ := hu.sign_card
  have h₃ := hu.side_count h
  have h₄ := hu.lost hs false
  have h₅ := hu.lost hs true
  simp only [Bool.not_false, Bool.not_true] at h₄ h₅
  rw [inter_comm] at h₅
  have h₆ := (hu.sides h false).variable_bound h₀
  have h₇ := (hu.sides h true).variable_bound h₁
  unfold sideVars at *
  refine ⟨disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)), ?_⟩
  intro b
  cases b
  · exact ⟨h₀, by omega, (hu.sides h false).nonsingular (card_eq_zero.mp (by omega)), by omega⟩
  · exact ⟨h₁, by omega, (hu.sides h true).nonsingular (card_eq_zero.mp (by omega)), by omega⟩

end Universal

end Subcube
