import Subcube.Minimum

/-! # The lightest cells and a parity obstruction -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable [Fintype ι] {P : Finset (Cell ι)} {a : Cell ι}

def PointCell (a : Cell ι) : Prop := ∀ i, a i ≠ none

def bottomWord (a : Cell ι) : Word ι := fun i => decide (i ∈ ones a)

@[simp] theorem mem_ones {i : ι} : i ∈ ones a ↔ a i = some true := by simp [ones]

theorem fits_bottom (a : Cell ι) : Fits a (bottomWord a) := by
  intro i b he
  cases b <;> simp [bottomWord, he]

theorem point_iff (ha : PointCell a) (x : Word ι) :
    Fits a x ↔ ∀ i, x i = bottomWord a i := by
  constructor
  · intro hx i
    exact ((fits_bottom a) i _ (hx.value (ha i))).symm
  intro he
  rw [funext he]
  exact fits_bottom _

theorem weight_zero_iff : weight a = 0 ↔ Fits a (fun _ => false) := by
  rw [weight, card_eq_zero]
  constructor
  · intro he
    have he' : bottomWord a = fun _ => false := by
      funext i
      simp [bottomWord, he, -mem_ones]
    exact he' ▸ fits_bottom a
  intro hf
  apply eq_empty_of_forall_notMem
  intro i hi
  exact Bool.false_ne_true (hf i _ (mem_ones.mp hi))

namespace IsPartition
variable (h : IsPartition P)
include h

theorem profile_zero : profile P 0 = 1 := by
  let x : Word ι := fun _ => false
  have he : P.filter (fun a => weight a = 0) = {h.box x} := by
    ext a
    rw [mem_filter, mem_singleton, weight_zero_iff]
    exact ⟨fun ⟨ha, hx⟩ => (h.box_eq ha hx).symm, by
      rintro rfl
      exact ⟨h.mem _, h.fits _⟩⟩
  rw [profile, he, card_singleton]

theorem ones_injective : Set.InjOn ones (↑P : Set (Cell ι)) := by
  intro a ha b hb he
  have he' : bottomWord a = bottomWord b := by funext i; simp [bottomWord, he, -mem_ones]
  exact h.uniq ha hb (fits_bottom a) (he'.symm ▸ fits_bottom b)

theorem profile_one : profile P 1 ≤ Fintype.card ι ∧
    (profile P 1 = Fintype.card ι → ∀ i, ∃ a ∈ P, ones a = {i}) := by
  let R := P.filter fun a => weight a = 1
  let T := (univ : Finset ι).image fun i => ({i} : Finset ι)
  have hsub : R.image ones ⊆ T := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    obtain ⟨i, he⟩ := card_eq_one.mp (mem_filter.mp ha).2
    exact mem_image.mpr ⟨i, mem_univ _, he.symm⟩
  have he : #(R.image ones) = profile P 1 :=
    card_image_iff.mpr (h.ones_injective.mono (by exact_mod_cast filter_subset _ _))
  have ht : #T ≤ Fintype.card ι := card_image_le.trans (le_of_eq card_univ)
  refine ⟨he.symm.le.trans ((card_le_card hsub).trans ht), fun hc i => ?_⟩
  have heq := eq_of_subset_of_card_le hsub (ht.trans (hc.symm.trans he.symm).le)
  have hi : ({i} : Finset ι) ∈ R.image ones := by
    rw [heq]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨a, ha, he'⟩ := mem_image.mp hi
  exact ⟨a, (mem_filter.mp ha).1, he'⟩

theorem zero_point (hc : profile P 1 = Fintype.card ι) :
    PointCell (h.box (fun _ => false)) := by
  let x : Word ι := fun _ => false
  intro i hi
  obtain ⟨a, ha, hA⟩ := h.profile_one.2 hc i
  have hf : Fits (h.box x) (bottomWord a) := by
    intro j b hj
    have hji : j ≠ i := by
      intro e
      subst j
      rw [show h.box x i = none from hi] at hj
      contradiction
    have he : false = b := h.fits x j b hj
    simp [bottomWord, -mem_ones, hA, hji, ← he]
  have he := h.uniq (h.mem x) ha hf (fits_bottom a)
  have hbit := mem_ones.mp (hA.symm ▸ mem_singleton_self i : i ∈ ones a)
  change h.box x i = none at hi
  rw [he, hbit] at hi
  contradiction

theorem no_adjacent (irr : Irreducible P) [Nontrivial ι]
    (hc : profile P 1 = Fintype.card ι) (ha : a ∈ P)
    (hp : PointCell a) (hw : weight a = 1) : False := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hw
  obtain ⟨j, hj⟩ := exists_ne i
  let x : Word ι := fun _ => false
  let d : Cell ι := fun k => if k = i then none else some false
  have hne : h.box x ≠ a := by
    intro e
    have h0 : weight (h.box x) = 0 := weight_zero_iff.mpr (h.fits x)
    rw [e, hw] at h0
    contradiction
  have hdf : d ≠ free := fun e => by
    have := congrFun e j
    simp [d, free, hj] at this
  apply h.no_pair irr (h.mem x) ha hne hdf
  intro y
  have hz (l) : bottomWord (h.box x) l = false :=
    ((point_iff (h.zero_point hc) x).mp (h.fits x) l).symm
  rw [point_iff (show PointCell (h.box x) from h.zero_point hc), point_iff hp]
  simp only [hz]
  constructor
  · intro hy
    have he (l) (hl : l ≠ i) : y l = false := hy l _ (by simp [d, hl])
    cases ei : y i with
    | false => exact Or.inl fun l => if hli : l = i then hli.symm ▸ ei else he l hli
    | true =>
      right
      intro l
      by_cases hl : l = i
      · simp [hl, bottomWord, -mem_ones, hi, ei]
      simp [bottomWord, -mem_ones, hi, hl, he l hl]
  rintro (hy|hy) l b hb
  · simp [d] at hb
    grind
  · simp [d] at hb
    simp [hy l, bottomWord, -mem_ones, hi, hb]

/-- The alternating sum contributed by point cells is zero. -/
theorem point_parity [Nonempty ι] :
    (∑ x : Word ι, if PointCell (h.box x) then (-1 : ℚ) ^ weight (h.box x) else 0) = 0 := by
  have he : (∑ x : Word ι, ∏ i, h.X 0 i x) = 0 := by
    simpa [mean, wt] using h.squarefree 0 univ univ_nonempty
  have hneg : (∑ x : Word ι, ∏ i, -h.X 0 i x) = 0 := by
    simp only [prod_neg, ← mul_sum, he, mul_zero]
  refine Eq.trans ?_ hneg
  apply sum_congr rfl
  intro x _
  split
  · rename_i hx
    rw [weight, ones, ← prod_const, prod_filter]
    apply prod_congr rfl
    intro i _
    have hu : h.Uses i x := hx i
    rw [(h.fits x).value hu]
    cases e : x i <;> simp [X, hu, Z, spin, e]
  rename_i hn
  unfold PointCell at hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  exact (prod_eq_zero (f := fun j => -h.X 0 j x) (mem_univ i) (by simp [X, Uses, hi])).symm

theorem heavy_cell (irr : Irreducible P) [Nontrivial ι]
    (hc : profile P 1 = Fintype.card ι) : ∃ a ∈ P, 3 ≤ weight a := by
  by_contra! hn
  have hpos (x : Word ι) (hx : PointCell (h.box x)) :
      (0 : ℚ) < (-1 : ℚ) ^ weight (h.box x) := by
    have hlt := hn _ (h.mem x)
    have hne : weight (h.box x) ≠ 1 := h.no_adjacent irr hc (h.mem x) hx
    have he : weight (h.box x) = 0 ∨ weight (h.box x) = 2 := by omega
    rcases he with h0|h2 <;> simp [*]
  refine (ne_of_gt ?_) h.point_parity
  apply sum_pos'
  · intro x _
    split
    · rename_i hx
      exact (hpos x hx).le
    · exact le_rfl
  exact ⟨fun _ => false, mem_univ _, by rw [if_pos (h.zero_point hc)]; exact hpos _ (h.zero_point hc)⟩

end IsPartition

end Subcube
