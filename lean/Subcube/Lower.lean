import Subcube.Choice
import Subcube.Pairing
import Subcube.Dimension
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-! # The sharp lower bound for tight irreducible subcube partitions -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable [Fintype ι] {P : Finset (Cell ι)}

/-- Filmus et al., Conjecture 14 (Conjecture 1 in arXiv v4).
The parameter is an arbitrary finite coordinate type. -/
theorem lower_bound (hn : 3 ≤ Fintype.card ι) (h : IsPartition P)
    (ht : Tight P) (irr : Irreducible P) : 2 * Fintype.card ι - 1 ≤ #P := by
  obtain ⟨M, hc, f, hf⟩ := h.ordered_choices hn ht irr
  obtain ⟨p, reg⟩ := h.regular_bias ht
  choose j k hk using fun i : ↥M => hf i.val i.property
  let a : Option ι ⊕ ↥M → Word ι → ℚ
    | .inl none => 1
    | .inl (some i) => h.X p i
    | .inr i => h.X p i.val * h.X p (j i)
  let b : Option ι ⊕ ↥M → Word ι → ℚ
    | .inl none => 1
    | .inl (some i) => h.X p i
    | .inr i => h.test p i.val (k i)
  let r : Option ι ⊕ ↥M → ℕ
    | .inl _ => 0
    | .inr i => f i.val + 1
  have hd (u) : pairing p (a u) (b u) ≠ 0 := by
    rcases u with (_|i)|i
    · simpa [a, b, pairing] using reg.mass
    · exact reg.var i
    · change pairing p (h.X p i.val * h.X p (j i)) (h.test p i.val (k i)) ≠ 0
      rw [h.diagonal p (hk i).1]
      exact mul_ne_zero (reg.var _) (reg.det _ _ _ (hk i).1)
  have hz (u v) (hne : u ≠ v) (hle : r u ≤ r v) :
      pairing p (a u) (b v) = 0 := by
    rcases u with (_|l)|l <;> rcases v with (_|i)|i
    · contradiction
    · simpa [a, b, pairing] using h.m1 p i
    · exact h.constant_test p (hk i).1.swap.ne
    · simpa [a, b, pairing] using h.m1 p l
    · exact h.m2 p (show l ≠ i by grind)
    · exact h.linear_test p (hk i).1.swap.ne l
    · simp [r] at hle
    · simp [r] at hle
    · have hli : l.val ≠ i.val := fun he => hne (congrArg Sum.inr (Subtype.ext he))
      have hel : f (j l) < f l.val := (hk l).2.1
      have hei : f i.val < f (k i) := (hk i).2.2
      have hr : f l.val ≤ f i.val := Nat.le_of_succ_le_succ hle
      apply h.off_diagonal p (hk l).1.ne (hk i).1.swap.ne hli
      · exact fun he => (show f l.val < f (k i) by omega).ne (congrArg f he)
      · exact fun he => (show f (j l) < f i.val by omega).ne (congrArg f he)
      · exact fun he => (show f (j l) < f (k i) by omega).ne (congrArg f he)
  have hconst : ∀ u x y, h.box x = h.box y → a u x = a u y := by
    rintro ((_ | i) | i) x y he
    · rfl
    · exact h.X_same p i he
    · exact congrArg₂ (· * ·) (h.X_same p i.val he) (h.X_same p (j i) he)
  have hcard := h.card_bound a hconst (triangular p a b r hd hz)
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe] at hcard
  omega

theorem filmus_lower {n : ℕ} (hn : 3 ≤ n) (P : Finset (Cell (Fin n))) (h : IsPartition P)
    (ht : Tight P) (irr : Irreducible P) : 2 * n - 1 ≤ #P := by
  simpa using lower_bound (by simpa using hn) h ht irr

end Subcube
