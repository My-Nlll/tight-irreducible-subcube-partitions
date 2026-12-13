import Subcube.Usage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted square-free moments

All sums are unnormalized, over rational parameters. No positivity is
needed for cancellation. A free bit can be flipped within its own cell.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

abbrev Bias (ι : Type) := ι → ℚ

def spin (b : Bool) : ℚ := if b then 1 else -1

def Z (p : Bias ι) (i : ι) (x : Word ι) := spin (x i) - p i

def wt [Fintype ι] (p : Bias ι) (x : Word ι) : ℚ :=
  ∏ i, (1 + spin (x i) * p i)

def mean [Fintype ι] (p : Bias ι) (f : Word ι → ℚ) : ℚ := ∑ x, wt p x * f x

def pairing [Fintype ι] (p : Bias ι) (f g : Word ι → ℚ) : ℚ := mean p (f * g)

variable {P : Finset (Cell ι)}

section
variable [Fintype ι] (p : Bias ι)

theorem wt_flip (i : ι) (x : Word ι) :
    wt p (flip i x) * Z p i (flip i x) = -(wt p x * Z p i x) := by
  let m (y : Word ι) (j : ι) := 1 + spin (y j) * p j
  let r := (univ : Finset ι).erase i
  have he (y) : wt p y = m y i * ∏ j ∈ r, m y j :=
    (mul_prod_erase _ (m y) (mem_univ i)).symm
  have hprod : (∏ j ∈ r, m (flip i x) j) = ∏ j ∈ r, m x j := by
    apply prod_congr rfl
    intro j hj
    simp [m, flip_other (mem_erase.mp hj).1]
  rw [he, he, hprod]
  unfold Z
  dsimp only [m]
  rw [flip_self]
  cases h : x i <;> simp [spin] <;> ring

theorem cancel_flip (i : ι) (g : Word ι → ℚ)
    (hg : ∀ x, g (flip i x) = g x) :
    (∑ x, wt p x * Z p i x * g x) = 0 := by
  let e : Word ι ≃ Word ι := ⟨flip i, flip i, flip_flip i, flip_flip i⟩
  have he := Equiv.sum_comp e (fun x => wt p x * Z p i x * g x)
  change (∑ x, wt p (flip i x) * Z p i (flip i x) * g (flip i x)) = _ at he
  simp only [wt_flip, hg, neg_mul, sum_neg_distrib] at he
  linarith

theorem raw_moment (S : Finset ι) (hs : S.Nonempty) :
    mean p (fun x => ∏ i ∈ S, Z p i x) = 0 := by
  obtain ⟨i, hi⟩ := hs
  let g (x) := ∏ j ∈ S.erase i, Z p j x
  have hg (x) : g (flip i x) = g x := by
    apply prod_congr rfl
    intro j hj
    simp [Z, flip_other (mem_erase.mp hj).1]
  rw [← cancel_flip p i g hg]
  apply sum_congr rfl
  intro x _
  dsimp only
  rw [← mul_prod_erase S (fun j => Z p j x) hi, ← mul_assoc]

end

namespace IsPartition

variable (h : IsPartition P) (p : Bias ι)

def X (i : ι) (x : Word ι) : ℚ := if h.Uses i x then Z p i x else 0

theorem X_same (i : ι) {x y : Word ι} (he : h.box x = h.box y) :
    h.X p i x = h.X p i y := by
  by_cases hx : h.Uses i x
  · have hy := h.uses_sat i x y he hx
    have hf := (h.fits x).value hx
    rw [he] at hf
    simp [X, hx, hy, Z, h.fits y i _ hf]
  have hy : ¬ h.Uses i y := fun hu => hx (h.uses_sat i y x he.symm hu)
  simp [X, hx, hy]

variable [Fintype ι]

theorem unmask (S : Finset ι) (g : Word ι → ℚ)
    (hg : ∀ i ∈ S, ∀ x, g (flip i x) = g x) :
    (∑ x, wt p x * g x * ∏ i ∈ S, h.X p i x) =
      ∑ x, wt p x * g x * ∏ i ∈ S, Z p i x := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i S hi ih =>
    let u (x) := g x * Z p i x
    have hu (j) (hj : j ∈ S) (x) : u (flip j x) = u x := by
      have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
      simp [u, Z, hg _ (mem_insert_of_mem hj), flip_other hij]
    let v (x) := if h.Uses i x then (0 : ℚ) else g x * ∏ j ∈ S, h.X p j x
    have hv (x) : v (flip i x) = v x := by
      unfold v
      simp only [h.uses_flip, hg i (mem_insert_self _ _)]
      split
      · rfl
      · rename_i hx
        exact congrArg (g x * ·) (prod_congr rfl (fun j _ => h.X_same p j (h.same_flip hx)))
    have he := ih u hu
    rw [← sub_eq_zero, ← sum_sub_distrib]
    rw [← sub_eq_zero, ← sum_sub_distrib] at he
    have hc := cancel_flip p i v hv
    have hd := congrArg₂ (· - ·) he hc
    rw [sub_zero, ← sum_sub_distrib] at hd
    rw [← hd]
    apply sum_congr rfl
    intro x _
    rw [prod_insert hi, prod_insert hi]
    dsimp only [u, v, X]
    split <;> ring

theorem squarefree (S : Finset ι) (hs : S.Nonempty) :
    mean p (fun x => ∏ i ∈ S, h.X p i x) = 0 := by
  have he := h.unmask p S (fun _ => 1) (by simp)
  simpa only [mul_one, mean] using he.trans (by
    simpa only [mul_one, mean] using raw_moment p S hs)

theorem m1 (i : ι) : mean p (h.X p i) = 0 := by
  simpa [mean] using h.squarefree p {i} (singleton_nonempty _)

theorem m2 {i j : ι} (hij : i ≠ j) : mean p (h.X p i * h.X p j) = 0 := by
  simpa [mean, hij] using h.squarefree p {i,j} (insert_nonempty _ _)

theorem m3 {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    mean p (h.X p i * h.X p j * h.X p k) = 0 := by
  simpa [mean, hij, hik, hjk, mul_assoc] using h.squarefree p {i,j,k} (insert_nonempty _ _)

theorem m4 {i j k l : ι} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    mean p (h.X p i * h.X p j * (h.X p k * h.X p l)) = 0 := by
  simpa [mean, hij, hik, hil, hjk, hjl, hkl, mul_assoc] using
    h.squarefree p {i,j,k,l} (insert_nonempty _ _)

def variance (i : ι) := mean p (h.X p i * h.X p i)

def third (i j : ι) := mean p (h.X p i * h.X p i * h.X p j)

def fourth (i j k : ι) := mean p (h.X p i * h.X p i * h.X p j * h.X p k)

/-- The determinant controlling a pair of quadratic terms sharing i. -/
def delta (i j k : ι) :=
  h.variance p i * h.fourth p i j k - h.third p i j * h.third p i k

end IsPartition

end Subcube
