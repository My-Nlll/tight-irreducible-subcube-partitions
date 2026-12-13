import Subcube.Obstructions

/-! # A gluing obstruction for irreducible partitions

Suppose several coordinates have the same rectangular exterior
projection. Their pattern on a cell cannot be controlled, internally,
by just these coordinates and at most one additional bit.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

private theorem boundary_witness {A : Finset ι} (hA : #A ≤ 1)
    {H : Word ι → Prop} (hne : ∃ y, H y) {x : Word ι}
    (hx : ∀ i, ∃ y, H y ∧ y i = x i) :
    ∃ y, H y ∧ ∀ i ∈ A, y i = x i := by
  rcases A.eq_empty_or_nonempty with he|⟨j, hj⟩
  · obtain ⟨y, hy⟩ := hne
    exact ⟨_, hy, by simp [he]⟩
  obtain ⟨y, hy, he⟩ := hx j
  exact ⟨_, hy, fun k hk => (card_le_one.mp hA j hj k hk) ▸ he⟩

namespace IsPartition

variable {P : Finset (Cell ι)} (h : IsPartition P)

theorem same_mix {x y : Word ι} {S : Finset ι}
    (he : ∀ i ∈ S, h.Uses i x → y i = x i) :
    h.box (mix S y x) = h.box x := by
  apply h.same
  intro i b hi
  have hx := h.fits x i b hi
  by_cases hs : i ∈ S
  · have hu : h.Uses i x := by simp [Uses, hi]
    simp [mix, hs, he i hs hu, hx]
  simp [mix, hs, hx]

variable [Fintype ι]

/-- The only possible additional internal information is the value on A,
where A has cardinality at most one. -/
theorem no_gluing (ht : Tight P) (irr : Irreducible P)
    {U S A : Finset ι} {C : Word ι → Prop}
    {w : ι} (hw : w ∉ U) (hS : S.Nonempty) (hSU : S ⊆ U) (hAU : A ⊆ U)
    (hA : #A ≤ 1) (hr : Rect C)
    (hp : ∀ i ∈ S, Proj U (h.Uses i) = C)
    (hf : ∀ i ∈ S, Factors U (h.Uses i))
    (hd : ∀ i ∈ S, ∀ j ∈ U, Depends (h.Uses i) j → j ∈ S ∨ j ∈ A) : False := by
  let H (x : Word ι) := ∃ i ∈ S, h.Uses i x
  have hc {x} (hx : H x) : C x := by
    obtain ⟨i, hi, hu⟩ := hx
    rw [← hp i hi]
    exact proj_of U hu
  have transfer {i} (hi : i ∈ S) {x y} (hu : h.Uses i x) (hy : C y)
      (hs : ∀ j ∈ S, x j = y j) (ha : ∀ j ∈ A, x j = y j) : h.Uses i y := by
    rw [← hp i hi] at hy
    apply of_agree_depends (hf i hi _ _ hu hy)
    intro j hj
    by_cases hju : j ∈ U
    · rw [mix, if_pos hju]
      exact (hd i hi j hju hj).elim (hs j) (ha j)
    simp [mix, hju]
  obtain ⟨i₀, hi₀⟩ := hS
  have hu : ∀ x, h.Uses i₀ x → H x := fun _ hx => ⟨_, hi₀, hx⟩
  have hH : ∀ x, H x := by
    apply h.full_of_rect irr _ _ hu ht
    · intro x hx
      have hcx : C x := by
        apply hr x
        intro j
        obtain ⟨y, hy, he⟩ := hx j
        exact ⟨y, hc hy, he⟩
      obtain ⟨t, ht'⟩ := h.used ht i₀
      obtain ⟨y, ⟨i, hi, hy⟩, ha⟩ := boundary_witness hA ⟨t, hu _ ht'⟩ hx
      by_contra hn
      let z := mix S y x
      have ez : h.box z = h.box x :=
        h.same_mix fun j hj hj' => (hn ⟨j, hj, hj'⟩).elim
      have hz : C z := by
        rw [← hp i hi] at hcx ⊢
        obtain ⟨v, hv, he⟩ := hcx
        exact ⟨v, hv, fun j hj => by
          have hn' : j ∉ S := fun e => hj (hSU e)
          simp [z, mix, hn', he j hj]⟩
      have uz : h.Uses i z := by
        apply transfer hi hy hz
        · intro j hj
          simp [z, mix, hj]
        intro j hj
        by_cases hs : j ∈ S <;> simp [z, mix, hs, ha j hj]
      exact hn ⟨_, hi, h.uses_sat i _ _ ez uz⟩
    · rintro x y e ⟨i, hi, hx⟩
      exact ⟨_, hi, h.uses_sat i _ _ e hx⟩
  have hC (x) : C x := hc (hH x)
  have pattern {x y : Word ι} (hs : ∀ j ∈ S, x j = y j)
      (ha : ∀ j ∈ A, x j = y j) (i) (hi : i ∈ S) : h.box x i = h.box y i := by
    by_cases ux : h.Uses i x
    · have uy := transfer hi ux (hC y) hs ha
      rw [(h.fits x).value ux, (h.fits y).value uy, hs i hi]
    have ny : ¬ h.Uses i y := fun uy =>
      ux (transfer hi uy (hC x) (fun j hj => (hs j hj).symm) (fun j hj => (ha j hj).symm))
    rw [not_not.mp ux, not_not.mp ny]
  obtain ⟨t, htw⟩ := h.used ht w
  let K (x : Word ι) := ∀ i ∈ S, h.box x i = h.box t i
  have hKt : K t := fun _ _ => rfl
  have hkr : Rect K := by
    intro x hx
    obtain ⟨y, hy, ha⟩ := boundary_witness hA ⟨t, hKt⟩ hx
    have ez : h.box (mix S x y) = h.box y := by
      apply h.same_mix
      intro j hj hj'
      obtain ⟨u, hu, he⟩ := hx j
      have e : h.box u j = some (y j) := by
        rw [hu j hj, ← hy j hj, (h.fits y).value hj']
      exact he.symm.trans (h.fits u _ _ e)
    have hs (j) (hj : j ∈ S) : x j = mix S x y j := by simp [mix, hj]
    have ha' (j) (hj : j ∈ A) : x j = mix S x y j := by
      by_cases he : j ∈ S <;> simp [mix, he, ha j hj]
    intro i hi
    rw [pattern hs ha' i hi, ez, hy i hi]
  have hks : h.Saturated K := by
    intro x y e hx
    unfold K at *
    rw [← e]
    exact hx
  rcases h.dichotomy irr hkr hks with all|single
  · obtain ⟨i, hi, hx⟩ := hH t
    have e := all (flip i t) i hi
    rw [(h.fits t).value hx] at e
    exact flip_ne i t (h.fits _ _ _ e)
  have he : K (flip w t) := by
    apply pattern
    · exact fun j hj => flip_other (fun (ej : j = w) => hw (ej ▸ hSU hj)) t
    · exact fun j hj => flip_other (fun (ej : j = w) => hw (ej ▸ hAU hj)) t
  exact h.diff_flip htw (single _ _ he hKt)

end IsPartition

end Subcube
