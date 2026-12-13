import Subcube.Usage

/-! # Subcubes that are unions of whole cells -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

def Contains (d a : Cell ι) : Prop := ∀ x, Fits a x → Fits d x

def Meets (a b : Cell ι) : Prop := ∃ x, Fits a x ∧ Fits b x

def Whole (P : Finset (Cell ι)) (d : Cell ι) : Prop :=
  ∀ a ∈ P, Meets d a → Contains d a

def Simple (P : Finset (Cell ι)) : Prop :=
  ∀ d, Whole P d → d = free ∨ d ∈ P

variable {P : Finset (Cell ι)} {a b d : Cell ι}

theorem Contains.antisymm (ha : Contains a b) (hb : Contains b a) : a = b :=
  fits_ext fun x => ⟨hb x, ha x⟩

theorem Contains.at_bit (ha : Contains d a) {i : ι} {t : Bool} (e : d i = some t) :
    a i = some t := fixed_iff.mpr fun x hx => ha x hx i t e

theorem IsPartition.simple (h : IsPartition P) (irr : Irreducible P) : Simple P := by
  intro d hd
  have hs : h.Saturated (Fits d) := by
    intro x y e hx
    have hy := h.fits y
    rw [← e] at hy
    exact hd _ (h.mem x) ⟨x, hx, h.fits x⟩ y hy
  rcases h.dichotomy irr (rect_fits d) hs with hf|he
  · exact Or.inl (fits_ext fun x => iff_of_true (hf x) (fits_free x))
  obtain ⟨x, hx⟩ := has_point d
  have ha : d = h.box x := by
    refine Contains.antisymm (hd _ (h.mem x) ⟨x, hx, h.fits x⟩) ?_
    intro y hy
    rw [he x y hx hy]
    exact h.fits y
  exact Or.inr (ha.symm ▸ h.mem x)

theorem IsPartition.irreducible (h : IsPartition P) (hs : Simple P) : Irreducible P := by
  intro Q hQ h2 hlt d he
  have hc (x) : (∃ a ∈ Q, Fits a x) ↔ Fits d x := Set.ext_iff.mp he x
  have hd : Whole P d := by
    rintro a ha ⟨x, hx, hx'⟩ y hy
    obtain ⟨b, hb, hb'⟩ := (hc x).mpr hx
    have e := h.uniq ha (hQ hb) hx' hb'
    exact (hc y).mp ⟨a, e.symm ▸ hb, hy⟩
  rcases hs d hd with e|hm
  · have hin : P ⊆ Q := by
      intro a ha
      obtain ⟨x, hx⟩ := has_point a
      obtain ⟨b, hb, hb'⟩ := (hc x).mpr (e.symm ▸ fits_free x)
      exact (h.uniq (hQ hb) ha hb' hx) ▸ hb
    exact (card_le_card hin).not_gt hlt
  have hall (a) (ha : a ∈ Q) : a = d := by
    obtain ⟨x, hx⟩ := has_point a
    exact h.uniq (hQ ha) hm hx ((hc _).mp ⟨a, ha, hx⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
  exact hab ((hall _ ha).trans (hall _ hb).symm)

theorem singleton_face (ha : a ∈ P)
    (hc : Contains a d) (hd : Whole P d) : d = a := by
  obtain ⟨x, hx⟩ := has_point d
  exact (hd a ha ⟨x, hx, hc _ hx⟩).antisymm hc

theorem IsPartition.no_pair (h : IsPartition P) (irr : Irreducible P)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) (hd : d ≠ free)
    (he : ∀ x, Fits d x ↔ Fits a x ∨ Fits b x) : False := by
  have hw : Whole P d := by
    rintro c hc ⟨x, hx, hx'⟩ y hy
    apply (he y).mpr
    rcases (he x).mp hx with hx₁|hx₂
    · exact Or.inl (h.uniq hc ha hx' hx₁ ▸ hy)
    · exact Or.inr (h.uniq hc hb hx' hx₂ ▸ hy)
  have hm := (h.simple irr _ hw).resolve_left hd
  obtain ⟨x, hx⟩ := has_point a
  obtain ⟨y, hy⟩ := has_point b
  exact hne ((h.uniq ha hm hx ((he x).mpr (.inl hx))).trans
    (h.uniq hm hb ((he y).mpr (.inr hy)) hy))

end Subcube
