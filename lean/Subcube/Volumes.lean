import Subcube.Structure

/-! # Uniform usage probabilities

We express probability 2^(-k) by a natural-number identity, clearing
the denominator 2^n. In particular the conclusion includes exact counts.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable [Fintype ι] {P : Finset (Cell ι)}

def volume (H : Word ι → Prop) := #(univ.filter H)

def freeCoords (c : Cell ι) := univ.filter fun i => c i = none

theorem face_volume (c : Cell ι) : volume (Fits c) = 2 ^ #(freeCoords c) := by
  let S := freeCoords c
  let w (y : Word ↥S) := complete c (fill S (fun _ => false) y)
  let e : {x // Fits c x} ≃ Word ↥S :=
    { toFun := fun x => restrictTo S x.val
      invFun := fun y => ⟨w y, fits_complete _ _⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change w (restrictTo S x.val) = x.val
        funext i
        cases hc : c i with
        | none =>
          have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, hc⟩
          simp [w, complete, hc, fill, hi, restrictTo]
        | some b => simp [w, complete, hc, x.property i b hc]
      right_inv := by
        intro y
        change restrictTo S (w y) = y
        funext i
        have he := (mem_filter.mp i.property).2
        simp [restrictTo, w, complete, he, fill] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at hc
  exact hc

theorem Rect.volume_eq {H : Word ι → Prop} (hr : Rect H) (hne : ∃ x, H x) :
    ∃ k, volume H * 2 ^ k = 2 ^ Fintype.card ι := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, he⟩ := hr.face hx
  have hh : H = Fits c := funext fun y => propext (he y)
  have hl : #(freeCoords c) ≤ Fintype.card ι := card_le_univ _
  refine ⟨Fintype.card ι - #(freeCoords c), ?_⟩
  rw [hh, face_volume, ← pow_add, Nat.add_sub_of_le hl]

def exceptional (h : IsPartition P) : Finset ι :=
  univ.filter fun i => ¬ ∃ k : ℕ, volume (h.Uses i) * 2 ^ k = 2 ^ Fintype.card ι

theorem exceptional_bound (h : IsPartition P) (ht : Tight P) :
    #(exceptional h) ≤ 3 * (#P - Fintype.card ι - 1) := by
  refine (card_le_card ?_).trans (irregular_regions h ht)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, fun hr => (mem_filter.mp hi).2
    (hr.volume_eq (h.used ht i))⟩

end Subcube
