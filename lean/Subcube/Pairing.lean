import Subcube.Generic

/-! # Quadratic columns and their tests

Only the test side needs an adjustment by linear terms. We clear
denominators, so every identity works for arbitrary rational biases.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

namespace IsPartition

variable [Fintype ι] {P : Finset (Cell ι)} (h : IsPartition P) (p : Bias ι)

def test (i k : ι) (x : Word ι) : ℚ :=
  h.variance p i * h.variance p k * (h.X p i x * h.X p k x) -
  h.third p i k * h.variance p k * h.X p i x -
  h.third p k i * h.variance p i * h.X p k x

theorem pair_test (f : Word ι → ℚ) (i k : ι) :
    pairing p f (h.test p i k) =
      h.variance p i * h.variance p k * mean p (f * (h.X p i * h.X p k)) -
      h.third p i k * h.variance p k * mean p (f * h.X p i) -
      h.third p k i * h.variance p i * mean p (f * h.X p k) := by
  unfold pairing mean
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  dsimp only [test, Pi.mul_apply]
  ring

variable {i j k l m : ι}

theorem constant_test (hik : i ≠ k) : pairing p 1 (h.test p i k) = 0 := by
  rw [h.pair_test]
  simp [h.m1, h.m2 p hik]

theorem linear_test (hik : i ≠ k) (l : ι) : pairing p (h.X p l) (h.test p i k) = 0 := by
  rw [h.pair_test]
  by_cases hli : l = i
  · subst l
    rw [← mul_assoc (h.X p i), h.m2 p hik]
    unfold third variance
    ring
  by_cases hlk : l = k
  · subst l
    rw [mul_left_comm (h.X p k), mul_comm (h.X p i), h.m2 p hik.symm]
    unfold third variance
    ring
  rw [← mul_assoc (h.X p l), h.m3 p hli hlk hik, h.m2 p hli, h.m2 p hlk]
  ring

theorem off_diagonal (hij : i ≠ j) (hlm : l ≠ m)
    (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) :
    pairing p (h.X p i * h.X p j) (h.test p l m) = 0 := by
  rw [h.pair_test, h.m4 p hij hil him hjl hjm hlm, h.m3 p hij hil hjl,
    h.m3 p hij him hjm]
  ring

theorem diagonal (ho : h.Allowed i j k) :
    pairing p (h.X p i * h.X p j) (h.test p i k) = h.variance p k * h.delta p i j k := by
  have he : h.X p i * h.X p j * (h.X p i * h.X p k) =
      h.X p i * h.X p i * h.X p j * h.X p k := by ring
  have he' : h.X p i * h.X p j * h.X p i = h.X p i * h.X p i * h.X p j := by ring
  rw [h.pair_test, h.m3 p ho.ne ho.swap.ne ho.1, he, he']
  unfold delta fourth third
  ring

end IsPartition

end Subcube
