import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Push

/-! # Boolean subcubes and partitions

A cell is a partial assignment. Our definition of irreducibility quantifies
over *all* proper subfamilies. The equivalent pointwise criterion below
lets us work with unions without having to choose representatives.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

abbrev Word (ι : Type) := ι → Bool
abbrev Cell (ι : Type) := ι → Option Bool

def Fits (a : Cell ι) (x : Word ι) : Prop :=
  ∀ i b, a i = some b → x i = b

def cube (a : Cell ι) : Set (Word ι) := { x | Fits a x }

def region (P : Finset (Cell ι)) : Set (Word ι) := { x | ∃ a ∈ P, Fits a x }

def IsPartition (P : Finset (Cell ι)) : Prop :=
  ∀ x : Word ι, ∃! a, a ∈ P ∧ Fits a x

def Tight (P : Finset (Cell ι)) : Prop :=
  ∀ i, ∃ a ∈ P, a i ≠ none

def Irreducible (P : Finset (Cell ι)) : Prop :=
  ∀ Q ⊆ P, 2 ≤ #Q → #Q < #P → ∀ a, region Q ≠ cube a

def free : Cell ι := fun _ => none

theorem fits_free (x : Word ι) : Fits free x := by simp [Fits, free]

def complete (a : Cell ι) (x : Word ι) : Word ι := fun i => (a i).getD (x i)

theorem fits_complete (a : Cell ι) (x : Word ι) : Fits a (complete a x) := by
  intro i b h
  simp [complete, h]

theorem has_point (a : Cell ι) : ∃ x, Fits a x :=
  ⟨_, fits_complete a (fun _ => false)⟩

theorem fixed_iff {a : Cell ι} {i : ι} {b : Bool} :
    a i = some b ↔ ∀ x, Fits a x → x i = b := by
  refine ⟨fun h _ h' => h' i b h, fun h => ?_⟩
  have h₀ := h _ (fits_complete a (fun _ => false))
  have h₁ := h _ (fits_complete a (fun _ => true))
  cases e : a i <;> simp [complete, e] at h₀ h₁ ⊢ <;> grind

theorem fits_ext {a b : Cell ι} (h : ∀ x, Fits a x ↔ Fits b x) : a = b := by
  funext i
  have he (t : Bool) : a i = some t ↔ b i = some t := by
    simp only [fixed_iff, h]
  cases ha : a i <;> cases hb : b i <;> grind

/-- A point set closed under coordinatewise recombination. -/
def Rect (H : Word ι → Prop) : Prop :=
  ∀ x, (∀ i, ∃ y, H y ∧ y i = x i) → H x

theorem rect_fits (a : Cell ι) : Rect (Fits a) := by
  intro x h i b e
  obtain ⟨y, hy, he⟩ := h i
  exact he.symm.trans (hy i b e)

theorem Rect.face {H : Word ι → Prop} (h : Rect H) {x : Word ι} (hx : H x) :
    ∃ a, ∀ y, H y ↔ Fits a y := by
  let a : Cell ι := fun i => if ∀ z, H z → z i = x i then some (x i) else none
  use a
  intro y
  constructor
  · intro hy i b e
    dsimp [a] at e
    split at e <;> grind
  · intro hy
    apply h y
    intro i
    by_cases he : ∀ z, H z → z i = x i
    · exact ⟨x, hx, (hy i (x i) (by dsimp [a]; rw [if_pos he])).symm⟩
    push Not at he
    obtain ⟨z, hz, hne⟩ := he
    by_cases ey : y i = x i
    · exact ⟨x, hx, ey.symm⟩
    exact ⟨z, hz, by cases hx' : x i <;> cases hy' : y i <;> cases hz' : z i <;> grind⟩

variable {P : Finset (Cell ι)}

namespace IsPartition

theorem uniq (h : IsPartition P) {a b : Cell ι} {x : Word ι}
    (ha : a ∈ P) (hb : b ∈ P) (hx : Fits a x) (hy : Fits b x) : a = b :=
  (h x).unique ⟨ha, hx⟩ ⟨hb, hy⟩

def box (h : IsPartition P) (x : Word ι) : Cell ι := (h x).choose

variable (h : IsPartition P)

theorem mem (x : Word ι) : h.box x ∈ P := (h x).choose_spec.1.1

theorem fits (x : Word ι) : Fits (h.box x) x := (h x).choose_spec.1.2

theorem box_eq {a : Cell ι} {x : Word ι} (ha : a ∈ P) (hx : Fits a x) :
    h.box x = a := h.uniq (h.mem x) ha (h.fits x) hx

theorem same {x y : Word ι} (hy : Fits (h.box x) y) : h.box y = h.box x :=
  h.box_eq (h.mem x) hy

def Saturated (H : Word ι → Prop) : Prop :=
  ∀ x y, h.box x = h.box y → H x → H y

theorem dichotomy (irr : Irreducible P)
    {H : Word ι → Prop} (hr : Rect H) (hs : h.Saturated H) :
    (∀ x, H x) ∨ (∀ x y, H x → H y → h.box x = h.box y) := by
  by_cases hf : ∀ x, H x
  · exact Or.inl hf
  right
  intro x y hx hy
  by_contra hn
  obtain ⟨a, ha⟩ := hr.face hx
  let Q := P.filter (fun c => ∃ z, Fits c z ∧ H z)
  have hm (z) : h.box z ∈ Q ↔ H z := by
    refine ⟨fun e => ?_, fun hz => mem_filter.mpr ⟨h.mem z, z, h.fits z, hz⟩⟩
    obtain ⟨w, hw, hw'⟩ := (mem_filter.mp e).2
    exact hs w z (h.same hw) hw'
  have hQ : Q ⊆ P := filter_subset _ _
  have hl : 1 < #Q := one_lt_card.mpr ⟨_, (hm _).mpr hx, _, (hm _).mpr hy, hn⟩
  have hlt : #Q < #P := by
    apply card_lt_card
    exact ⟨hQ, fun e => hf fun z => (hm _).mp (e (h.mem z))⟩
  apply irr Q hQ hl hlt a
  ext z
  change (∃ c ∈ Q, Fits c z) ↔ Fits a z
  rw [← ha, ← hm]
  exact ⟨fun ⟨_, hc, hz⟩ => (h.box_eq (hQ hc) hz).symm ▸ hc,
    fun e => ⟨_, e, h.fits z⟩⟩

end IsPartition

end Subcube
