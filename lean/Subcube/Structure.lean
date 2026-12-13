import Subcube.Restriction
import Subcube.Merge

/-! # Two bounds from a common decomposition

At each proper refinement, the coordinates active on both sides are
counted as repetitions. No canonical choice of decomposition is needed.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable [Fintype ι] {P Q : Finset (Cell ι)} {c d : Cell ι} {r s : ℕ}

/-- An irreducible decomposition with exactly r repeated coordinate uses. -/
inductive Decomposition : Cell ι → Finset (Cell ι) → ℕ → Prop where
  | atom {P : Finset (Cell ι)} {c : Cell ι} (irr : Irreducible P) : Decomposition c P 0
  | refine {P Q : Finset (Cell ι)} {c d : Cell ι} {r s : ℕ} (step : Refinement c P d Q)
      (large : 1 < #Q) (proper : #Q < #P)
      (coarse : Decomposition c (collapse P d Q) r)
      (inner : Decomposition d Q s) :
      Decomposition c P (r + s + #(Refinement.repeats c P d Q))

theorem Tiles.decomposes (h : Tiles c P) : ∃ r, Decomposition c P r := by
  induction ht : #P using Nat.strong_induction_on generalizing c P with
  | h t ih =>
    by_cases hi : Irreducible P
    · exact ⟨0, .atom hi⟩
    unfold Irreducible at hi
    push Not at hi
    obtain ⟨Q, hq, hn, hp, d, hd⟩ := hi
    have step : Refinement c P d Q := ⟨h, h.restrict hq hd, hq⟩
    obtain ⟨s, sq⟩ := ih #Q (by omega) step.inner rfl
    obtain ⟨r, sr⟩ := ih #(collapse P d Q) (by have := step.card; omega) step.coarse rfl
    exact ⟨_, .refine step hn hp sr sq⟩

def AtomicFive (c : Cell ι) (P : Finset (Cell ι)) : Prop :=
  Irreducible P ∧ #(active c P) = 3 ∧ #P = 5

structure Estimates (c : Cell ι) (P : Finset (Cell ι)) (r : ℕ) : Prop where
  regions : #(irregular c P) + 3 * (#(active c P) + 1) + 2 * r ≤ 3 * #P
  cells : 5 * (#(active c P) + 1) + r ≤ 4 * #P + #(singular c P)
  equality : 5 * (#(active c P) + 1) = 4 * #P + #(singular c P) →
    (∃ i, Universal c P i) ∨ (AtomicFive c P ∧ singular c P = ∅)

private theorem atom_estimates (h : Tiles c P) (hn : 1 < #P)
    (hi : Irreducible P) : Estimates c P 0 := by
  have ha := card_pos.mpr (h.active_nonempty hn)
  by_cases hs : #(active c P) = 1
  · obtain ⟨hp, hu, he, ha'⟩ := h.binary hn hs
    refine ⟨?_, ?_, fun _ => .inl ha'⟩
    · rw [he, card_empty]; omega
    · rw [hu]; omega
  obtain ⟨hc, hl, hu⟩ := h.large_atom hi (by omega)
  have hir : #(irregular c P) ≤ #(active c P) := card_filter_le _ _
  constructor
  · omega
  · rw [hu, card_empty]; omega
  intro he
  rw [hu, card_empty] at he
  exact Or.inr ⟨⟨hi, by omega, by omega⟩, hu⟩

private theorem refine_estimates (step : Refinement c P d Q)
    (hR : Estimates c (collapse P d Q) r) (hQ : Estimates d Q s) :
    Estimates c P (r + s + #(Refinement.repeats c P d Q)) := by
  have ht := step.card
  have ha := step.active_card
  have hi := step.irregular_bound
  have hr := hR.regions
  have hq := hQ.regions
  have hs := step.singular_bound
  have hu := hR.cells
  have hv := hQ.cells
  constructor
  · omega
  · split at hs <;> omega
  intro he
  have hd : d ∈ singular c (collapse P d Q) := by
    split at hs
    · assumption
    · omega
  rcases hR.equality (by rw [if_pos hd] at hs; omega) with ⟨i, hi'⟩|⟨_, hem⟩
  · exact Or.inl ⟨i, step.inherits hi'⟩
  simp [hem] at hd

theorem Decomposition.bounds (hd : Decomposition c P r)
    (h : Tiles c P) (hn : 1 < #P) : Estimates c P r := by
  induction hd with
  | atom hi => exact atom_estimates h hn hi
  | refine step large proper _ _ ih₁ ih₂ =>
    exact refine_estimates step (ih₁ step.coarse (by have := step.card; omega))
      (ih₂ step.inner large)

theorem Tiles.estimates (h : Tiles c P) (hn : 1 < #P) :
    ∃ r, Decomposition c P r ∧ Estimates c P r := by
  obtain ⟨r, hr⟩ := h.decomposes
  exact ⟨r, hr, hr.bounds h hn⟩

theorem Tiles.large (h : Tiles c P) (ha : (active c P).Nonempty) : 1 < #P := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨a, ha⟩ := h.sign_nonempty hi false
  obtain ⟨b, hb⟩ := h.sign_nonempty hi true
  obtain ⟨ha', he⟩ := mem_filter.mp ha
  obtain ⟨hb', hf⟩ := mem_filter.mp hb
  exact one_lt_card.mpr ⟨a, ha', b, hb', by grind⟩

/-- At most 3D local use regions fail to be faces, for D = t - c - 1. -/
theorem Tiles.irregular_bound (h : Tiles c P) :
    #(irregular c P) + 3 * (#(active c P) + 1) ≤ 3 * #P := by
  rcases (active c P).eq_empty_or_nonempty with he|ha
  · have hp := card_pos.mpr h.nonempty
    have hh : #(irregular c P) = 0 := by simp [irregular, he]
    rw [he, card_empty, hh]
    omega
  obtain ⟨_, _, he⟩ := h.estimates (h.large ha)
  have := he.regions
  omega

/-- A singular-cell correction to the nonsingular variable bound. -/
theorem Tiles.variable_bound (h : Tiles c P) (hn : 1 < #P) :
    5 * (#(active c P) + 1) ≤ 4 * #P + #(singular c P) := by
  obtain ⟨_, _, he⟩ := h.estimates hn
  have := he.cells
  omega

theorem irregular_regions (h : IsPartition P) (ht : Tight P) :
    #(univ.filter (fun i => ¬Rect (h.Uses i))) ≤ 3 * (#P - Fintype.card ι - 1) := by
  have he (i : ι) : event P i = h.Uses i := by
    funext x
    apply propext
    constructor
    · rintro ⟨a, ha, hi, hx⟩
      unfold IsPartition.Uses
      rwa [h.box_eq ha hx]
    · exact fun hx => ⟨_, h.mem x, hx, h.fits x⟩
  have hl := h.tiles.irregular_bound
  simp only [irregular, active_free ht, card_univ, he] at hl
  omega

/-- The Kullmann–Zhao bound, with repeated local uses recorded. -/
theorem repetition_bound [Nonempty ι] (h : IsPartition P) (ht : Tight P)
    (hs : Nonsingular free P) (hd : Decomposition free P r) :
    5 * (Fintype.card ι + 1) + r ≤ 4 * #P := by
  have hl := (hd.bounds h.tiles (h.tiles.large (by rw [active_free ht]; exact univ_nonempty))).cells
  rwa [active_free ht, card_univ, hs.empty, card_empty, add_zero] at hl

theorem nonsingular_bound [Nonempty ι] (h : IsPartition P)
    (hs : ∀ i : ι, ∀ b, 2 ≤ #(P.filter fun a => a i = some b)) :
    Fintype.card ι + 5 ≤ 4 * (#P - Fintype.card ι) := by
  have ht : Tight P := by
    intro i
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #(P.filter fun a => a i = some true) from
      Nat.lt_of_succ_lt (hs i true))
    exact ⟨a, (mem_filter.mp ha).1, by simp [(mem_filter.mp ha).2]⟩
  obtain ⟨r, hr⟩ := h.tiles.decomposes
  have := repetition_bound h ht (fun i _ => hs i) hr
  omega
end Subcube
