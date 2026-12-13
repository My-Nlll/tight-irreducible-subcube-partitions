import Subcube.Weights

/-! # Exponential costs for weight vectors

The first four upper tails suffice to optimize the cost of a binary
partition expanded over a larger alphabet.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

def expCost [Fintype ι] (r : ℕ) (P : Finset (Cell ι)) : ℕ :=
  ∑ a ∈ P, (r+1) ^ weight a

namespace Expansion

/-- Here q = r + 2. -/
def truncated (r m : ℕ) :=
  1 + (if 1 ≤ m then r else 0) + (if 2 ≤ m then r*(r+1) else 0) +
    (if 3 ≤ m then r*(r+1)^2 else 0)

theorem trunc_le (r m : ℕ) : truncated r m ≤ (r+1)^m := by
  match m with
  | 0 | 1 | 2 => exact le_of_eq (by norm_num [truncated] <;> ring)
  | m+3 =>
    refine le_trans (b := (r+1)^3) ?_ (Nat.pow_le_pow_right (by omega) (by omega))
    apply le_of_eq
    simp only [truncated, if_pos (show 1 ≤ m+3 by omega), if_pos (show 2 ≤ m+3 by omega),
      if_pos (show 3 ≤ m+3 by omega)]
    ring

theorem trunc_eq (r m : ℕ) (hm : m ≤ 2) : truncated r m = (r+1)^m := by
  match m with
  | 0 | 1 | 2 => norm_num [truncated] <;> ring
  | _+3 => omega

variable {n : ℕ} {P : Finset (Cell (Fin n))}

def cost4 (n r : ℕ) (w : ℕ → ℕ) :=
  tailSum n w 0 + tailSum n w 1 * r +
  tailSum n w 2 * (r*(r+1)) + tailSum n w 3 * (r*(r+1)^2)

theorem mono {v w : ℕ → ℕ} (r : ℕ) (h : Majorizes n w v) : cost4 n r v ≤ cost4 n r w :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h 0) (Nat.mul_le_mul_right _ (h 1)))
    (Nat.mul_le_mul_right _ (h 2))) (Nat.mul_le_mul_right _ (h 3))

theorem cost4_eq (r : ℕ) :
    cost4 n r (profile P) = ∑ a ∈ P, truncated r (weight a) := by
  simp only [cost4, tail_profile, card_filter, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp [truncated, ite_mul]

theorem cost_A (r : ℕ) (hn : 3 ≤ n) :
    cost4 n r (vectorA n) = (n-1)*(r+2)*(r+1)+1 := by
  obtain ⟨h0, h1, h2, h3⟩ := tails_A hn
  rw [cost4, h0, h1, h2, h3 3 le_rfl, show 2*n-1 = 2*(n-1)+1 by omega,
    show 2*n-2 = 2*(n-1) by omega]
  ring

theorem cost_B (r : ℕ) (hn : 3 ≤ n) :
    cost4 n r (vectorB n) = (n-1)*(r+2)*(r+1)+1 + r^2*(r+1) := by
  obtain ⟨h0, h1, h2, h3, _⟩ := tails_B hn
  rw [cost4, h0, h1, h2, h3, show 2*n-1 = 2*(n-2)+3 by omega,
    show 2*n-2 = 2*(n-2)+2 by omega, show n-1 = (n-2)+1 by omega]
  ring

theorem lower (r : ℕ) (hn : 3 ≤ n) (hp : Admissible P) :
    (n-1)*(r+2)*(r+1)+1 ≤ expCost r P := by
  have hle : (n-1)*(r+2)*(r+1)+1 ≤ cost4 n r (profile P) := by
    have hw : Realizable n (profile P) := ⟨P, hp, rfl⟩
    rcases weight_dichotomy hn hw with h|h
    · exact (cost_A r hn).symm.le.trans (mono r h)
    · apply le_trans _ (mono r h)
      rw [cost_B r hn]
      exact Nat.le_add_right _ _
  rw [cost4_eq] at hle
  exact hle.trans (sum_le_sum fun _ _ => trunc_le _ _)

theorem attained (r : ℕ) (hn : 3 ≤ n) (he : profile P = vectorA n) :
    expCost r P = (n-1)*(r+2)*(r+1)+1 := by
  have h0 := (tails_A hn).2.2.2 3 le_rfl
  rw [← he, tail_profile, card_eq_zero] at h0
  rw [← cost_A r hn, ← he, cost4_eq]
  apply sum_congr rfl
  intro a ha
  apply Eq.symm
  apply trunc_eq
  by_contra! h
  have hm : a ∈ P.filter (fun b => 3 ≤ weight b) := mem_filter.mpr ⟨ha, h⟩
  rw [h0] at hm
  contradiction

end Expansion

end Subcube
