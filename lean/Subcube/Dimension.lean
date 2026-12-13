import Subcube.Moments
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Dimension bound from triangular pairings on the cells -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable [Fintype ι] {α : Type} [Fintype α]

theorem triangular (p : Bias ι) (a b : α → Word ι → ℚ) (r : α → ℕ)
    (hd : ∀ i, pairing p (a i) (b i) ≠ 0)
    (hz : ∀ i j, i ≠ j → r i ≤ r j → pairing p (a i) (b j) = 0) :
    LinearIndependent ℚ a := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  by_contra hi
  let s := (univ : Finset α).filter (fun j => g j ≠ 0)
  obtain ⟨j, hj, hm⟩ := exists_max_image s r ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hgj := (mem_filter.mp hj).2
  have hsum : (∑ l, g l * pairing p (a l) (b j)) = 0 := by
    simp only [pairing, mean, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    have he := congrFun hg x
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    calc
      _ = wt p x * (∑ l, g l * a l x) * b j x := by
        rw [mul_sum, sum_mul]
        apply sum_congr rfl
        intro l _
        dsimp only [Pi.mul_apply]
        ring
      _ = 0 := by rw [he]; ring
  rw [sum_eq_single j] at hsum
  · exact mul_ne_zero hgj (hd j) hsum
  · intro l _ hlj
    by_cases hl : g l = 0
    · simp [hl]
    rw [hz l j hlj (hm _ (mem_filter.mpr ⟨mem_univ _, hl⟩)), mul_zero]
  · simp

/-- Pull back from cell functions using a chosen vertex of each cell. -/
theorem IsPartition.card_bound {P : Finset (Cell ι)} (h : IsPartition P)
    (a : α → Word ι → ℚ) (hc : ∀ i x y, h.box x = h.box y → a i x = a i y)
    (hli : LinearIndependent ℚ a) : Fintype.card α ≤ #P := by
  let u (x : Word ι) : ↥P := ⟨h.box x, h.mem x⟩
  let pull : (↥P → ℚ) →ₗ[ℚ] (Word ι → ℚ) :=
    { toFun := fun g => g ∘ u
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let v (i : α) (c : ↥P) := a i (complete c.val (fun _ => false))
  have he : pull ∘ v = a := by
    funext i x
    exact hc i _ x (h.same (fits_complete _ _))
  have hv : LinearIndependent ℚ v := LinearIndependent.of_comp pull (he.symm ▸ hli)
  simpa only [Module.finrank_pi, Fintype.card_coe] using hv.fintype_card_le_finrank

end Subcube
