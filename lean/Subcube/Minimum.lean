import Subcube.Lower
import Subcube.Seeds

/-! # The minimum size, including attainment -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

def Admissible (P : Finset (Cell ι)) : Prop :=
  IsPartition P ∧ Tight P ∧ Irreducible P

def sizes (n : ℕ) : Set ℕ :=
  { t | ∃ P : Finset (Cell (Fin n)), Admissible P ∧ #P = t }

theorem constructions (z : Bool) {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Finset (Cell (Fin n)), Admissible P ∧
      #P = 2*n-1 ∧ profile P = Extension.candidate z n := by
  obtain ⟨P, _, _, _, h, hc, hv⟩ := Extension.build z hn
  exact ⟨P, ⟨h.part, h.tight, h.part.irreducible h.simple⟩, hc, hv⟩

/-- The exact minimum in dimension n, with both sides of the assertion. -/
theorem minimum_size {n : ℕ} (hn : 3 ≤ n) : IsLeast (sizes n) (2*n-1) := by
  constructor
  · obtain ⟨P, hp, hc, _⟩ := constructions false hn
    exact ⟨P, hp, hc⟩
  rintro t ⟨P, ⟨h, ht, hi⟩, rfl⟩
  exact filmus_lower hn P h ht hi

/-- In clause terminology, deficiency is the number of clauses minus the
number of variables. This is the corresponding bound on variables. -/
theorem irreducible_deficiency_bound {n : ℕ} (hn : 3 ≤ n)
    {P : Finset (Cell (Fin n))} (hp : Admissible P) : n ≤ (#P - n) + 1 := by
  have := (minimum_size hn).2 (show #P ∈ sizes n from ⟨P, hp, rfl⟩)
  omega

end Subcube
