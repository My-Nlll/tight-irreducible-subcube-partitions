import Subcube.Faces
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Partitions inside an arbitrary face

Only coordinates free on the ambient face and fixed by at least one
of its cells count as local coordinates. All statements are intrinsic
under adding unused ambient coordinates.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable {P Q : Finset (Cell ι)} {c a b d : Cell ι} {x : Word ι} {i : ι}

structure Tiles (c : Cell ι) (P : Finset (Cell ι)) : Prop where
  cover : region P = cube c
  uniq : ∀ {a b : Cell ι} {x}, a ∈ P → b ∈ P → Fits a x → Fits b x → a = b

theorem IsPartition.tiles (h : IsPartition P) : Tiles free P := by
  refine ⟨?_, fun ha hb => h.uniq ha hb⟩
  ext x
  exact iff_of_true (h x).exists (fits_free x)

def event (P : Finset (Cell ι)) (i : ι) (x : Word ι) : Prop :=
  ∃ a ∈ P, a i ≠ none ∧ Fits a x

def active [Fintype ι] (c : Cell ι) (P : Finset (Cell ι)) :=
  univ.filter fun i => c i = none ∧ ∃ a ∈ P, a i ≠ none

def irregular [Fintype ι] (c : Cell ι) (P : Finset (Cell ι)) :=
  (active c P).filter fun i => ¬Rect (event P i)

/-- A cell that is the sole occurrence of one sign at i. -/
def critical (P : Finset (Cell ι)) (i : ι) :=
  P.filter fun a => a i ≠ none ∧ ∀ b ∈ P, b i = a i → b = a

/-- Count cells, even if one cell carries several unique signs. -/
def singular [Fintype ι] (c : Cell ι) (P : Finset (Cell ι)) :=
  (active c P).biUnion (critical P)

def signCells (P : Finset (Cell ι)) (i : ι) (v : Bool) :=
  P.filter fun a => a i = some v

def Nonsingular [Fintype ι] (c : Cell ι) (P : Finset (Cell ι)) : Prop :=
  ∀ i ∈ active c P, ∀ v, 2 ≤ #(signCells P i v)

def Universal (c : Cell ι) (P : Finset (Cell ι)) (i : ι) : Prop :=
  c i = none ∧ ∀ a ∈ P, a i ≠ none

theorem mem_critical : a ∈ critical P i ↔
    a ∈ P ∧ a i ≠ none ∧ ∀ b ∈ P, b i = a i → b = a := mem_filter

theorem critical_bound (P : Finset (Cell ι)) (i : ι) : #(critical P i) ≤ 2 := by
  let f (a : Cell ι) := (a i).getD false
  have hinj : Set.InjOn f (↑(critical P i)) := by
    intro a ha b hb he
    obtain ⟨ha', hia, _⟩ := mem_critical.mp ha
    obtain ⟨_, hib, hu⟩ := mem_critical.mp hb
    apply hu a ha'
    unfold f at he
    cases ea : a i <;> cases eb : b i <;> simp [ea, eb] at he hia hib ⊢
    exact he
  rw [← card_image_iff.mpr hinj]
  simpa using card_le_univ ((critical P i).image f)

theorem critical_union_bound [DecidableEq (Cell ι)] (P : Finset (Cell ι)) (S : Finset ι) :
    #(S.biUnion (critical P)) ≤ 2 * #S := by
  calc
    _ ≤ ∑ i ∈ S, #(critical P i) := card_biUnion_le
    _ ≤ ∑ _i ∈ S, 2 := sum_le_sum fun i _ => critical_bound P i
    _ = _ := by simp [Nat.mul_comm]

section
variable [Fintype ι]

theorem mem_active : i ∈ active c P ↔ c i = none ∧ ∃ a ∈ P, a i ≠ none := by
  simp [active]

theorem active_free (ht : Tight P) : active free P = univ := by
  ext i
  exact iff_of_true (mem_active.mpr ⟨rfl, ht i⟩) (mem_univ i)

theorem mem_singular : a ∈ singular c P ↔ ∃ i ∈ active c P, a ∈ critical P i :=
  mem_biUnion

theorem singular_subset : singular c P ⊆ P := by
  intro a ha
  obtain ⟨_, _, hm⟩ := mem_singular.mp ha
  exact (mem_critical.mp hm).1

theorem Nonsingular.empty (hn : Nonsingular c P) : singular c P = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨i, hi, hc⟩ := mem_singular.mp ha
  obtain ⟨_, he, hu⟩ := mem_critical.mp hc
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp he
  have hs (b) (hb : b ∈ signCells P i v) : b = a :=
    hu b (mem_filter.mp hb).1 ((mem_filter.mp hb).2.trans hv.symm)
  have hle : #(signCells P i v) ≤ 1 :=
    card_le_one.mpr fun b hb d hd => (hs b hb).trans (hs d hd).symm
  have := hn i hi v
  omega

end

namespace Tiles

variable (h : Tiles c P)
include h

theorem fits_iff (x : Word ι) : Fits c x ↔ ∃ a ∈ P, Fits a x :=
  (Set.ext_iff.mp h.cover x).symm

theorem contains (ha : a ∈ P) : Contains c a :=
  fun x hx => (h.fits_iff x).mpr ⟨a, ha, hx⟩

theorem nonempty : P.Nonempty := by
  obtain ⟨x, hx⟩ := has_point c
  obtain ⟨a, ha, _⟩ := (h.fits_iff x).mp hx
  exact ⟨a, ha⟩

theorem restrict (hs : Q ⊆ P) (he : region Q = cube d) : Tiles d Q :=
  ⟨he, fun ha hb => h.uniq (hs ha) (hs hb)⟩

theorem parent (hs : Q ⊆ P) (hq : Tiles d Q) : Contains c d := by
  intro x hx
  obtain ⟨a, ha, hf⟩ := (hq.fits_iff x).mp hx
  exact h.contains (hs ha) x hf

variable [Fintype ι]

theorem outside (ha : a ∈ P) (hi : i ∉ active c P) : a i = c i := by
  cases e : c i with
  | none => by_contra hn; exact hi (mem_active.mpr ⟨e, a, ha, hn⟩)
  | some b => exact (h.contains ha).at_bit e

theorem sign_nonempty (hi : i ∈ active c P) (v : Bool) :
    (signCells P i v).Nonempty := by
  obtain ⟨hc, a, ha, he⟩ := mem_active.mp hi
  obtain ⟨x, hx⟩ := has_point a
  have ea := hx.value he
  by_cases hv : x i = v
  · exact ⟨a, mem_filter.mpr ⟨ha, ea.trans (congrArg some hv)⟩⟩
  have hf := (h.contains ha x hx).flip_of_free hc
  obtain ⟨b, hb, hy⟩ := (h.fits_iff _).mp hf
  have hn : b i ≠ none := by
    intro e
    have hb' := hy.flip_of_free e
    rw [flip_flip] at hb'
    exact he ((h.uniq hb ha hb' hx) ▸ e)
  have ev : flip i x i = v := by
    rw [flip_self]
    cases ex : x i <;> cases v <;> grind
  exact ⟨b, mem_filter.mpr ⟨hb, (hy.value hn).trans (congrArg some ev)⟩⟩

theorem nonsingular (hu : singular c P = ∅) : Nonsingular c P := by
  intro i hi v
  obtain ⟨a, ha⟩ := h.sign_nonempty hi v
  obtain ⟨hm, he⟩ := mem_filter.mp ha
  by_contra! hn
  have hc : a ∈ critical P i := by
    refine mem_critical.mpr ⟨hm, by simp [he], fun b hb hb' => ?_⟩
    exact card_le_one.mp (by omega : #(signCells P i v) ≤ 1) b
      (mem_filter.mpr ⟨hb, hb'.trans he⟩) a ha
  have hs : a ∈ singular c P := mem_singular.mpr ⟨i, hi, hc⟩
  simp [hu] at hs

omit [Fintype ι] in
theorem ambient_small (ha : c ∈ P) : #P ≤ 1 := by
  have he (a) (ha' : a ∈ P) : a = c := by
    obtain ⟨x, hx⟩ := has_point a
    exact h.uniq ha' ha hx (h.contains ha' x hx)
  exact card_le_one.mpr fun a ha' b hb => (he a ha').trans (he b hb).symm

theorem active_nonempty (hp : 1 < #P) : (active c P).Nonempty := by
  by_contra hn
  obtain ⟨a, ha⟩ := h.nonempty
  have he : a = c := funext fun i => h.outside ha (fun hi => hn ⟨i, hi⟩)
  exact hp.not_ge (h.ambient_small (he ▸ ha))

omit [Fintype ι] in
theorem universal_event (hi : Universal c P i) : event P i = Fits c := by
  funext x
  apply propext
  refine ⟨fun ⟨_, ha, _, hx⟩ => h.contains ha _ hx, fun hx => ?_⟩
  obtain ⟨a, ha, he⟩ := (h.fits_iff _).mp hx
  exact ⟨a, ha, hi.2 _ ha, he⟩

theorem binary (hp : 1 < #P) (hs : #(active c P) = 1) :
    #P = 2 ∧ singular c P = P ∧ irregular c P = ∅ ∧ ∃ i, Universal c P i := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hs
  have hic := (mem_active.mp (hi.symm ▸ mem_singleton_self i : i ∈ active c P)).1
  have he (a) (ha : a ∈ P) (j : ι) (hj : j ≠ i) : a j = c j :=
    h.outside ha (by simp [hi, hj])
  have hu : Universal c P i := by
    refine ⟨hic, fun a ha hn => ?_⟩
    have eq : a = c := by
      funext j
      by_cases hj : j = i
      · rw [hj, hn, hic]
      exact he a ha j hj
    exact hp.not_ge (h.ambient_small (eq ▸ ha))
  have hc : critical P i = P := by
    apply Subset.antisymm (fun _ hm => (mem_critical.mp hm).1)
    intro a ha
    refine mem_critical.mpr ⟨ha, hu.2 _ ha, fun b hb e => ?_⟩
    funext j
    by_cases hj : j = i
    · exact hj.symm ▸ e
    rw [he _ ha j hj, he _ hb j hj]
  have hle := critical_bound P i
  rw [hc] at hle
  refine ⟨by omega, by simp [singular, hi, hc], ?_, i, hu⟩
  simp [irregular, hi, h.universal_event hu, rect_fits]

end Tiles

end Subcube
