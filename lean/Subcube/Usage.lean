import Subcube.Basic

/-! # Sets of points on which a coordinate is fixed -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

def flip (i : ι) (x : Word ι) : Word ι := fun j => if j = i then !x j else x j

@[simp] theorem flip_self (i : ι) (x : Word ι) : flip i x i = !x i := by simp [flip]

theorem flip_other {j i : ι} (h : j ≠ i) (x : Word ι) : flip i x j = x j :=
  if_neg h

@[simp] theorem flip_flip (i : ι) (x : Word ι) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

theorem flip_ne (i : ι) (x : Word ι) : flip i x i ≠ x i := by
  simp

theorem Fits.flip_of_free {x : Word ι} {a : Cell ι} {i : ι}
    (hx : Fits a x) (hi : a i = none) : Fits a (flip i x) := by
  intro j b hj
  rw [flip_other (show j ≠ i by grind)]
  exact hx j b hj

theorem Fits.value {a : Cell ι} {x : Word ι} {i : ι}
    (hx : Fits a x) (hi : a i ≠ none) : a i = some (x i) := by
  cases he : a i with
  | none => contradiction
  | some b => rw [hx i b he]

variable {P : Finset (Cell ι)}

namespace IsPartition

variable (h : IsPartition P)

def Uses (i : ι) (x : Word ι) : Prop := h.box x i ≠ none

theorem uses_sat (i : ι) : h.Saturated (h.Uses i) := by
  intro x y e
  unfold Uses
  rw [e]
  exact id

theorem used (ht : Tight P) (i : ι) : ∃ x, h.Uses i x := by
  obtain ⟨a, ha, hi⟩ := ht i
  obtain ⟨x, hx⟩ := has_point a
  exact ⟨x, by unfold Uses; rw [h.box_eq ha hx]; exact hi⟩

theorem same_flip {i : ι} {x : Word ι} (hx : ¬ h.Uses i x) :
    h.box (flip i x) = h.box x :=
  h.same ((h.fits x).flip_of_free (not_not.mp hx))

theorem uses_flip (i : ι) (x : Word ι) : h.Uses i (flip i x) ↔ h.Uses i x := by
  constructor
  · intro hf
    by_contra hn
    exact hn (h.uses_sat i _ _ (h.same_flip hn) hf)
  · intro hx
    by_contra hn
    have hs := h.same_flip hn
    rw [flip_flip] at hs
    exact hn (h.uses_sat i _ _ hs hx)

theorem diff_flip {i : ι} {x : Word ι} (hx : h.Uses i x) :
    h.box (flip i x) ≠ h.box x := by
  intro he
  have hf := h.fits (flip i x)
  rw [he] at hf
  exact flip_ne i x (hf i _ ((h.fits x).value hx))

theorem uses_of_change {i j : ι} {x : Word ι} (hx : h.Uses i x)
    (hf : ¬h.Uses i (flip j x)) : h.Uses j x := by
  by_contra hn
  exact hf (h.uses_sat i _ _ (h.same_flip hn).symm hx)

theorem full_of_rect (irr : Irreducible P)
    {H : Word ι → Prop} (hr : Rect H) (hs : h.Saturated H)
    {i : ι} (hu : ∀ x, h.Uses i x → H x) (ht : Tight P) : ∀ x, H x := by
  refine (h.dichotomy irr hr hs).resolve_right fun he => ?_
  obtain ⟨x, hx⟩ := h.used ht i
  exact h.diff_flip hx (he _ _ (hu _ ((h.uses_flip i x).mpr hx)) (hu x hx))

theorem not_always (ht : Tight P) (irr : Irreducible P)
    [Nontrivial ι] (i : ι) : ¬∀ x, h.Uses i x := by
  intro hu
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x, hx⟩ := h.used ht j
  let H : Word ι → Prop := fun y => y i = x i
  have hr : Rect H := by
    intro z hz
    obtain ⟨w, hw, hw'⟩ := hz i
    exact hw'.symm.trans hw
  have hs : h.Saturated H := by
    intro y z he hy
    have e := (h.fits y).value (hu y)
    rw [he] at e
    exact ((h.fits z) i _ e).trans hy
  rcases h.dichotomy irr hr hs with hf|he
  · exact flip_ne i x (hf (flip i x))
  · exact h.diff_flip hx (he _ _ (flip_other (Ne.symm hj) x) rfl)

theorem uses_not_rect (ht : Tight P) (irr : Irreducible P)
    [Nontrivial ι] (i : ι) : ¬ Rect (h.Uses i) :=
  fun hr => h.not_always ht irr i (h.full_of_rect irr hr (h.uses_sat i) (fun _ => id) ht)

end IsPartition

end Subcube
