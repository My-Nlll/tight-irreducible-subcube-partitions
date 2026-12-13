import Subcube.Profiles
import Mathlib.Tactic.Linarith

/-! # Moving each alphabet split to an endpoint -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

namespace Expansion

abbrev Sizes (ι : Type) := ι → Bool → ℕ

def Valid (r : ℕ) (s : Sizes ι) : Prop :=
  ∀ i, 1 ≤ s i false ∧ 1 ≤ s i true ∧ s i false + s i true = r + 2

def extreme (r : ℕ) (t b : Bool) : ℕ := if b = t then r+1 else 1

def factor (s : Sizes ι) (a : Cell ι) (i : ι) : ℕ :=
  match a i with
  | none => 1
  | some b => s i b

variable [Fintype ι]

def cost (P : Finset (Cell ι)) (s : Sizes ι) := ∑ a ∈ P, ∏ i, factor s a i

def coeff (P : Finset (Cell ι)) (s : Sizes ι) (i : ι) (b : Option Bool) :=
  ∑ a ∈ P, if a i = b then ∏ j ∈ univ.erase i, factor s a j else 0

theorem cost_split (P : Finset (Cell ι)) (i : ι) (s u : Sizes ι)
    (he : ∀ j, j ≠ i → u j = s j) :
    cost P u = coeff P s i none + coeff P s i (some false) * u i false +
      coeff P s i (some true) * u i true := by
  simp only [cost, coeff, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have hp : (∏ j ∈ univ.erase i, factor u a j) = ∏ j ∈ univ.erase i, factor s a j := by
    apply prod_congr rfl
    intro j hj
    simp [factor, he _ (mem_erase.mp hj).1]
  rw [← mul_prod_erase univ _ (mem_univ i), hp]
  cases e : a i with
  | none => simp [factor, e]
  | some b => cases b <;> simp [factor, e, mul_comm]

variable {s : Sizes ι} {r : ℕ}

theorem one_endpoint (P : Finset (Cell ι)) (hs : Valid r s) (i : ι) :
    ∃ u, Valid r u ∧ cost P u ≤ cost P s ∧ (∃ t, u i = extreme r t) ∧
      ∀ j, j ≠ i → u j = s j := by
  obtain ⟨h₀, h₁, he⟩ := hs i
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h₀
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h₁
  have hr : r = m+n := by omega
  let a := coeff P s i (some false)
  let b := coeff P s i (some true)
  let t := decide (b ≤ a)
  let u : Sizes ι := fun j => if j = i then extreme r t else s j
  have hsame (j) (hj : j ≠ i) : u j = s j := if_neg hj
  have hui : u i = extreme r t := if_pos rfl
  refine ⟨u, ?_, ?_, ⟨t, hui⟩, hsame⟩
  · intro j
    by_cases hj : j = i
    · rw [hj, hui]
      cases t <;> simp [extreme]
      omega
    rw [hsame j hj]
    exact hs j
  rw [cost_split P i s u hsame, cost_split P i s s (fun _ _ => rfl), hui, hm, hn]
  change coeff P s i none + a * extreme r t false + b * extreme r t true ≤
    coeff P s i none + a * (1+m) + b * (1+n)
  by_cases hba : b ≤ a
  · have et : t = true := decide_eq_true hba
    rw [et, hr]
    simp only [extreme, Bool.false_eq_true, ↓reduceIte]
    nlinarith [Nat.mul_le_mul_right m hba]
  have et : t = false := decide_eq_false hba
  rw [et, hr]
  simp only [extreme, Bool.true_eq_false, ↓reduceIte]
  nlinarith [Nat.mul_le_mul_right n (le_of_not_ge hba)]

theorem endpoints (P : Finset (Cell ι)) (hs : Valid r s) :
    ∃ z : Word ι, cost P (fun i => extreme r (z i)) ≤ cost P s := by
  have aux (S : Finset ι) :
      ∃ u, Valid r u ∧ cost P u ≤ cost P s ∧ ∀ i ∈ S, ∃ t, u i = extreme r t := by
    induction S using Finset.induction_on with
    | empty => exact ⟨s, hs, le_rfl, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨v, hv, hle, he⟩ := ih
      obtain ⟨u, hu, hle', hui, hsame⟩ := one_endpoint P hv i
      refine ⟨u, hu, hle'.trans hle, fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj'
      · exact hui
      rw [hsame j (show j ≠ i by grind)]
      exact he j hj'
  obtain ⟨u, _, hl, he⟩ := aux univ
  choose z hz using fun i => he i (mem_univ _)
  exact ⟨z, (funext hz : u = fun i => extreme r (z i)) ▸ hl⟩

end Expansion

end Subcube
