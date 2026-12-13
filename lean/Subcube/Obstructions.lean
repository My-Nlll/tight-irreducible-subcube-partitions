import Subcube.Usage

/-! # Minimal forbidden partial assignments

A minimal obstruction always certifies simultaneous dependence on each
coordinate in its support. An event without an obstruction crossing a cut
is closed under splicing along that cut.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

def Realizes (E : Word ι → Prop) (a : Word ι) (F : Finset ι) : Prop :=
  ∃ x, E x ∧ ∀ j ∈ F, x j = a j

structure Obstruction (E : Word ι → Prop) (a : Word ι) (F : Finset ι) : Prop where
  forbidden : ¬ Realizes E a F
  minimal : ∀ j ∈ F, Realizes E a (F.erase j)

def Depends (E : Word ι → Prop) (j : ι) : Prop := ∃ x, E x ∧ ¬ E (flip j x)

def Proj (U : Finset ι) (E : Word ι → Prop) (x : Word ι) : Prop :=
  ∃ y, E y ∧ ∀ j ∉ U, y j = x j

def mix (U : Finset ι) (x y : Word ι) : Word ι := fun j => if j ∈ U then x j else y j

def Factors (U : Finset ι) (E : Word ι → Prop) : Prop :=
  ∀ x y, E x → Proj U E y → E (mix U x y)

variable {E : Word ι → Prop} {a x y : Word ι} {F U : Finset ι} {j : ι}

theorem Obstruction.depends (h : Obstruction E a F) (hj : j ∈ F) : Depends E j := by
  obtain ⟨x, hx, he⟩ := h.minimal j hj
  have hn : x j ≠ a j := by
    intro e
    apply h.forbidden
    refine ⟨_, hx, fun k hk => ?_⟩
    by_cases hkj : k = j
    · exact hkj.symm ▸ e
    exact he k (mem_erase.mpr ⟨hkj, hk⟩)
  refine ⟨x, hx, fun hf => h.forbidden ⟨_, hf, fun k hk => ?_⟩⟩
  by_cases hkj : k = j
  · subst k
    rw [flip_self]
    cases ex : x j <;> cases ea : a j <;> grind
  rw [flip_other hkj]
  exact he k (mem_erase.mpr ⟨hkj, hk⟩)

theorem proj_of (U : Finset ι) (hx : E x) : Proj U E x := ⟨x, hx, fun _ _ => rfl⟩

theorem Obstruction.outside (h : Obstruction (Proj U E) a F) (hj : j ∈ F) : j ∉ U := by
  intro hU
  obtain ⟨x, ⟨y, hy, he⟩, hn⟩ := h.depends hj
  apply hn
  refine ⟨y, hy, fun k hk => ?_⟩
  rw [flip_other (show k ≠ j by grind), he k hk]

theorem Obstruction.lift (h : Obstruction (Proj U E) a F) : Obstruction E a F := by
  constructor
  · exact fun ⟨_, hx, he⟩ => h.forbidden ⟨_, proj_of U hx, he⟩
  intro k hk
  obtain ⟨x, ⟨y, hy, he⟩, ha⟩ := h.minimal k hk
  exact ⟨y, hy, fun l hl =>
    (he l (h.outside (mem_erase.mp hl).2)).trans (ha l hl)⟩

section
variable [Fintype ι]

theorem obstruction_of_not (hn : ¬ E a) : ∃ F, Obstruction E a F := by
  let fs := (univ : Finset ι).powerset.filter (fun F => ¬Realizes E a F)
  have ht : univ ∈ fs := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _), fun ⟨x, hx, he⟩ => ?_⟩
    exact hn ((funext fun i => he i (mem_univ i) : x = a) ▸ hx)
  obtain ⟨F, hF, hmin⟩ := exists_min_image fs card ⟨_, ht⟩
  refine ⟨F, (mem_filter.mp hF).2, fun j hj => ?_⟩
  by_contra hc
  exact (card_erase_lt_of_mem hj).not_ge
    (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hc⟩))

theorem obstruction_of_nonrect (h : ¬ Rect E) (hne : ∃ x, E x) :
    ∃ a F, Obstruction E a F ∧ 1 < #F := by
  unfold Rect at h
  push Not at h
  obtain ⟨a, hw, hn⟩ := h
  obtain ⟨F, hF⟩ := obstruction_of_not hn
  refine ⟨a, F, hF, ?_⟩
  by_contra! hc
  apply hF.forbidden
  rcases F.eq_empty_or_nonempty with he|⟨j, hj⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨_, hx, by simp [he]⟩
  obtain ⟨x, hx, hx'⟩ := hw j
  exact ⟨_, hx, fun k hk => (card_le_one.mp hc j hj k hk) ▸ hx'⟩

theorem of_agree_depends (hx : E x) (he : ∀ j, Depends E j → x j = y j) : E y := by
  by_contra hn
  obtain ⟨F, hF⟩ := obstruction_of_not hn
  exact hF.forbidden ⟨_, hx, fun j hj => he j (hF.depends hj)⟩

theorem factors_of_no_cross
    (h : ∀ a F, Obstruction E a F → ∀ j ∈ F, j ∈ U → ∀ k ∈ F, k ∈ U) :
    Factors U E := by
  rintro x y hx ⟨z, hz, he⟩
  by_contra hn
  obtain ⟨F, hF⟩ := obstruction_of_not hn
  apply hF.forbidden
  by_cases hc : ∃ j ∈ F, j ∈ U
  · obtain ⟨j, hj, hu⟩ := hc
    exact ⟨_, hx, fun k hk => by simp [mix, h _ _ hF j hj hu k hk]⟩
  refine ⟨_, hz, fun k hk => ?_⟩
  have hku : k ∉ U := fun hu => hc ⟨_, hk, hu⟩
  simp [mix, hku, he k hku]

end

variable {P : Finset (Cell ι)}

namespace IsPartition

variable (h : IsPartition P)

theorem avoids {i : ι} (ho : Obstruction (h.Uses i) a F) : i ∉ F := by
  intro hi
  obtain ⟨x, hx, hn⟩ := ho.depends hi
  exact hn ((h.uses_flip i x).mpr hx)

/-- Internal dependence forces containment of exterior projections. -/
theorem proj_imp {i : ι} (hf : Factors U (h.Uses i))
    (hj : j ∈ U) (hd : Depends (h.Uses i) j)
    (hp : Proj U (h.Uses i) x) : Proj U (h.Uses j) x := by
  obtain ⟨y, hy, hn⟩ := hd
  refine ⟨mix U y x, h.uses_of_change (hf y x hy hp) ?_, fun k hk => by simp [mix, hk]⟩
  intro hc
  apply hn
  have e : mix U (flip j (mix U y x)) y = flip j y := by
    funext k
    by_cases hu : k ∈ U
    · simp [mix, flip, hu]
    have hne : k ≠ j := by grind
    simp [mix, flip, hu, hne]
  exact e ▸ hf _ y hc (proj_of U hy)

end IsPartition

end Subcube
