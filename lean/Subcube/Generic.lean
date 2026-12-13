import Subcube.Witness
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # One common choice of rational biases -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

open MvPolynomial

private def Generic (A : Bias ι → Prop) : Prop :=
  ∃ g : MvPolynomial ι ℚ, g ≠ 0 ∧ ∀ p, eval p g ≠ 0 → A p

namespace Generic
variable {A B : Bias ι → Prop}

private theorem common (h : Generic A) : ∃ p, A p := by
  obtain ⟨g, hg, ha⟩ := h
  by_contra! hn
  apply hg
  apply MvPolynomial.funext
  intro p
  rw [map_zero]
  by_contra he
  exact hn p (ha p he)

private theorem trivial (h : ∀ p, A p) : Generic A :=
  ⟨1, one_ne_zero, fun p _ => h p⟩

private theorem both (ha : Generic A) (hb : Generic B) :
    Generic (fun p => A p ∧ B p) := by
  obtain ⟨g, hg, ha'⟩ := ha
  obtain ⟨f, hf, hb'⟩ := hb
  refine ⟨g * f, mul_ne_zero hg hf, fun p hp => ?_⟩
  rw [map_mul] at hp
  exact ⟨ha' p (left_ne_zero_of_mul hp), hb' p (right_ne_zero_of_mul hp)⟩

private theorem all {α : Type} [Fintype α] {Q : α → Bias ι → Prop}
    (h : ∀ i, Generic (Q i)) : Generic (fun p => ∀ i, Q i p) := by
  choose g hg he using h
  refine ⟨∏ i, g i, prod_ne_zero_iff.mpr (fun i _ => hg i), fun p hp i => ?_⟩
  rw [map_prod] at hp
  exact he i p (prod_ne_zero_iff.mp hp i (mem_univ _))

private theorem nonvanishing {f : Bias ι → ℚ} (g : MvPolynomial ι ℚ)
    (he : ∀ p, eval p g = f p) (hw : ∃ p, f p ≠ 0) :
    Generic (fun p => f p ≠ 0) := by
  obtain ⟨p, hp⟩ := hw
  refine ⟨g, ?_, fun q hq => by rwa [he] at hq⟩
  intro hn
  exact hp (by rw [← he, hn, map_zero])

end Generic

namespace IsPartition
variable [Fintype ι] {P : Finset (Cell ι)} (h : IsPartition P)

private def weightPoly (x : Word ι) : MvPolynomial ι ℚ :=
  ∏ i, (1 + C (spin (x i)) * MvPolynomial.X i)

private def xPoly (i : ι) (x : Word ι) : MvPolynomial ι ℚ :=
  if h.Uses i x then C (spin (x i)) - MvPolynomial.X i else 0

private theorem eval_weight (p : Bias ι) (x : Word ι) : eval p (weightPoly x) = wt p x := by
  simp [weightPoly, wt]

omit [Fintype ι] in
private theorem eval_x (p : Bias ι) (i : ι) (x : Word ι) :
    eval p (h.xPoly i x) = h.X p i x := by
  by_cases hx : h.Uses i x <;> simp [hx, xPoly, X, Z]

private theorem generic_mass : Generic (fun p : Bias ι => mean p 1 ≠ 0) := by
  apply Generic.nonvanishing (∑ x, weightPoly x)
  · intro p
    simp [eval_weight, mean]
  exact ⟨0, mass_ne_zero⟩

private theorem generic_variance (ht : Tight P) (i : ι) :
    Generic (fun p => h.variance p i ≠ 0) := by
  apply Generic.nonvanishing (∑ x, weightPoly x * (h.xPoly i x * h.xPoly i x))
  · intro p
    simp [eval_weight, eval_x, variance, mean]
  exact ⟨0, h.variance_ne_zero ht i⟩

private theorem generic_delta (i j k : ι) :
    Generic (fun p => h.Allowed i j k → h.delta p i j k ≠ 0) := by
  by_cases ha : h.Allowed i j k
  swap
  · exact Generic.trivial (fun _ e => (ha e).elim)
  simp only [ha, true_implies]
  let sq (x) := h.xPoly i x * h.xPoly i x
  let v := ∑ x, weightPoly x * sq x
  let t (l) := ∑ x, weightPoly x * (sq x * h.xPoly l x)
  let u := ∑ x, weightPoly x * (sq x * h.xPoly j x * h.xPoly k x)
  apply Generic.nonvanishing (v * u - t j * t k)
  · intro p
    simp [v, u, t, sq, eval_weight, eval_x, delta, variance, third, fourth, mean]
  exact h.delta_witness ha

structure Regular (p : Bias ι) : Prop where
  mass : mean p 1 ≠ 0
  var : ∀ i, h.variance p i ≠ 0
  det : ∀ i j k, h.Allowed i j k → h.delta p i j k ≠ 0

theorem regular_bias (ht : Tight P) : ∃ p, h.Regular p := by
  have hd : Generic (fun p => ∀ i j k, h.Allowed i j k → h.delta p i j k ≠ 0) := by
    apply Generic.all
    intro i
    apply Generic.all
    intro j
    exact Generic.all (h.generic_delta i j)
  obtain ⟨p, hm, hv, hd'⟩ := (Generic.both generic_mass
    (Generic.both (Generic.all (h.generic_variance ht)) hd)).common
  exact ⟨p, hm, hv, hd'⟩

end IsPartition

end Subcube
