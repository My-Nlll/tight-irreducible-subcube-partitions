import Subcube.Profiles
import Mathlib.Data.Fin.VecNotation

/-! # Three-dimensional starting partitions -/

open Finset


noncomputable section
namespace Subcube

variable {ι : Type}

namespace Extension

def common3 : Cell (Fin 3) := ![some false, some true, none]
def sideA : Cell (Fin 3) := ![some true, none, none]
def sideB : Cell (Fin 3) := ![some false, some false, none]

/-- Flipping the last bit switches the two seeds. -/
def seed (z : Bool) : Finset (Cell (Fin 3)) :=
  {common3, ![none, some false, some z], ![some false, some false, some (!z)],
    ![some true, some true, some z], ![some true, none, some (!z)]}

local instance (a : Cell (Fin 3)) (x : Word (Fin 3)) : Decidable (Fits a x) := by
  unfold Fits
  infer_instance

local instance (a b : Cell (Fin 3)) : Decidable (Meets a b) := by
  unfold Meets
  infer_instance

local instance (a b : Cell (Fin 3)) : Decidable (Contains a b) := by
  unfold Contains
  infer_instance

local instance (P : Finset (Cell (Fin 3))) (a : Cell (Fin 3)) : Decidable (Whole P a) := by
  unfold Whole
  infer_instance

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 4000000 in
theorem seed_frame (z : Bool) : Frame (seed z) common3 sideA sideB := by
  constructor
  · unfold IsPartition ExistsUnique
    dsimp only
    cases z <;> decide +kernel
  · unfold Tight
    cases z <;> decide +kernel
  · unfold Simple
    cases z <;> decide +kernel
  · unfold IsPartition ExistsUnique
    dsimp only
    decide +kernel
  · cases z <;> decide +kernel
  · cases z <;> decide +kernel
  · cases z <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def candidate (z : Bool) (n : ℕ) : ℕ → ℕ := if z then vectorB n else vectorA n

theorem seed_count (z : Bool) : #(seed z) = 5 := by cases z <;> decide +kernel

theorem seed_profile (z : Bool) : profile (seed z) = candidate z 3 := by
  funext m
  match m with
  | 0 | 1 | 2 | 3 => cases z <;> decide +kernel
  | m+4 =>
    have he : ((seed z).filter (fun a => weight a = m+4)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      have hle := weight_le a
      rw [Fintype.card_fin] at hle
      have hma := (mem_filter.mp ha).2
      omega
    unfold profile
    rw [he, card_empty]
    cases z <;> rfl

theorem candidate_succ (z : Bool) {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    candidate z (n+1) m =
      candidate z n m + (if 1 = m then 1 else 0) + (if 2 = m then 1 else 0) := by
  match m with
  | 0 | 1 | 2 | 3 | _+4 =>
    cases z <;> simp [candidate, vectorA, vectorB] <;> omega

theorem build (z : Bool) {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Finset (Cell (Fin n)), ∃ p A B, Frame P p A B ∧
      #P = 2 * n - 1 ∧ profile P = candidate z n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨_, _, _, _, seed_frame z, seed_count z, seed_profile z⟩
  | succ n hn ih =>
    obtain ⟨P, p, A, B, h, hc, hv⟩ := ih
    have hne : A ≠ B := by
      have := h.wtA
      have := h.wtB
      grind
    refine ⟨_, _, _, _, h.next, ?_, ?_⟩
    · rw [step_count _ _ hne, hc]
      omega
    funext m
    rw [step_profile P p h.wtA h.wtB, hv, candidate_succ z hn]

end Extension

end Subcube
