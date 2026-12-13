import Subcube.Equality
import Subcube.Minimum

/-! # Sharp examples at every deficiency at least two -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable {κ : Type} {P : Finset (Cell ι)} {Q : Finset (Cell κ)}

def Doubled (P : Finset (Cell ι)) : Prop :=
  ∀ i b, 2 ≤ #(signCells P i b)

theorem Doubled.tight (hp : Doubled P) : Tight P := by
  intro i
  obtain ⟨a, ha⟩ := card_pos.mp (Nat.lt_of_succ_lt (hp i true))
  obtain ⟨hm, he⟩ := mem_sign.mp ha
  exact ⟨a, hm, by simp [he]⟩

namespace Graft

abbrev Join (ι κ : Type) := Option (ι ⊕ κ)

def left (κ : Type) (a : Cell ι) : Cell (Join ι κ)
  | none => some false
  | some (.inl i) => a i
  | some (.inr _) => none

def right (ι : Type) (a : Cell κ) : Cell (Join ι κ)
  | none => some true
  | some (.inl _) => none
  | some (.inr j) => a j

theorem left_inj (κ : Type) : Function.Injective (left (ι := ι) κ) :=
  fun _ _ he => funext fun i => congrFun he (some (.inl i))

theorem right_inj (ι : Type) : Function.Injective (right (κ := κ) ι) :=
  fun _ _ he => funext fun i => congrFun he (some (.inr i))

def join (P : Finset (Cell ι)) (Q : Finset (Cell κ)) :=
  P.image (left κ) ∪ Q.image (right ι)

theorem join_card (P : Finset (Cell ι)) (Q : Finset (Cell κ)) : #(join P Q) = #P + #Q := by
  have hd : Disjoint (P.image (left κ)) (Q.image (right ι)) := by
    apply disjoint_left.mpr
    intro a hl hr
    obtain ⟨b, _, rfl⟩ := mem_image.mp hl
    obtain ⟨d, _, e⟩ := mem_image.mp hr
    have := congrFun e none
    simp [left, right] at this
  rw [join, card_union_of_disjoint hd, card_image_of_injective _ (left_inj _),
    card_image_of_injective _ (right_inj _)]

theorem join_part (hp : IsPartition P) (hq : IsPartition Q) : IsPartition (join P Q) := by
  intro x
  cases hx : x none with
  | false =>
    let y : Word ι := fun i => x (some (.inl i))
    let a := hp.box y
    refine ⟨left κ a, ⟨mem_union_left _ (mem_image_of_mem _ (hp.mem y)), ?_⟩, ?_⟩
    · rintro (_|(_|_)) v he
      · simp [left] at he
        exact hx.trans he.symm
      · exact hp.fits y _ _ he
      · contradiction
    rintro b ⟨hm, hf⟩
    rcases mem_union.mp hm with hl|hr
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp hl
      have he : Fits d y := fun i v hi => hf (some (.inl i)) v hi
      exact congrArg _ (hp.box_eq hd he).symm
    obtain ⟨d, _, rfl⟩ := mem_image.mp hr
    exact (Bool.false_ne_true (hx.symm.trans (hf none true rfl))).elim
  | true =>
    let y : Word κ := fun i => x (some (.inr i))
    let a := hq.box y
    refine ⟨right ι a, ⟨mem_union_right _ (mem_image_of_mem _ (hq.mem y)), ?_⟩, ?_⟩
    · rintro (_|(_|_)) v he
      · simp [right] at he
        exact hx.trans he.symm
      · contradiction
      · exact hq.fits y _ _ he
    rintro b ⟨hm, hf⟩
    rcases mem_union.mp hm with hl|hr
    · obtain ⟨d, _, rfl⟩ := mem_image.mp hl
      exact (Bool.false_ne_true ((hf none false rfl).symm.trans hx)).elim
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hr
    have he : Fits d y := fun i v hi => hf (some (.inr i)) v hi
    exact congrArg _ (hq.box_eq hd he).symm

theorem join_double (hp : Doubled P) (hq : Doubled Q) (hl : 2 ≤ #P) (hr : 2 ≤ #Q) :
    Doubled (join P Q) := by
  rintro (_|(i|j)) b
  · cases b
    · rw [← card_image_of_injective _ (left_inj κ)] at hl
      refine hl.trans (card_le_card ?_)
      intro a ha
      obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
      exact mem_sign.mpr ⟨mem_union_left _ (mem_image_of_mem _ hd), rfl⟩
    · rw [← card_image_of_injective _ (right_inj ι)] at hr
      refine hr.trans (card_le_card ?_)
      intro a ha
      obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
      exact mem_sign.mpr ⟨mem_union_right _ (mem_image_of_mem _ hd), rfl⟩
  · have hc := hp i b
    rw [← card_image_of_injective _ (left_inj κ)] at hc
    refine hc.trans (card_le_card ?_)
    intro a ha
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
    obtain ⟨hm, he⟩ := mem_sign.mp hd
    exact mem_sign.mpr ⟨mem_union_left _ (mem_image_of_mem _ hm), he⟩
  · have hc := hq j b
    rw [← card_image_of_injective _ (right_inj ι)] at hc
    refine hc.trans (card_le_card ?_)
    intro a ha
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
    obtain ⟨hm, he⟩ := mem_sign.mp hd
    exact mem_sign.mpr ⟨mem_union_right _ (mem_image_of_mem _ hm), he⟩

theorem renumber (e : ι ≃ κ) (hp : IsPartition P) (hd : Doubled P) :
    ∃ Q : Finset (Cell κ), IsPartition Q ∧ Doubled Q ∧ #Q = #P := by
  let f : Cell ι → Cell κ := fun a j => a (e.symm j)
  have inj : Function.Injective f := by
    intro a b he
    funext i
    simpa [f] using congrFun he (e i)
  refine ⟨P.image f, ?_, ?_, card_image_of_injective _ inj⟩
  · intro x
    let y : Word ι := fun i => x (e i)
    have he (a : Cell ι) : Fits (f a) x ↔ Fits a y := by
      constructor
      · intro hx i b hi
        exact hx (e i) b (by simpa [f] using hi)
      intro hy j b hj
      simpa [y] using hy (e.symm j) b hj
    refine ⟨f (hp.box y), ⟨mem_image_of_mem _ (hp.mem _), (he _).mpr (hp.fits _)⟩, ?_⟩
    rintro a ⟨ha, hx⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact congrArg f (hp.box_eq hb ((he b).mp hx)).symm
  intro j v
  have hc := hd (e.symm j) v
  rw [← card_image_of_injective _ inj] at hc
  refine hc.trans (card_le_card ?_)
  intro a ha
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
  obtain ⟨hm, he⟩ := mem_sign.mp hb
  exact mem_sign.mpr ⟨mem_image_of_mem _ hm, he⟩

theorem base : ∃ P : Finset (Cell (Fin 3)), IsPartition P ∧ Doubled P ∧ #P = 5 := by
  obtain ⟨P, ⟨hp, ht, hi⟩, hc, _⟩ := constructions true (n := 3) le_rfl
  have hlarge : 2 ≤ #(active free P) := by
    rw [active_free ht, card_univ, Fintype.card_fin]
    decide
  have hn := hp.tiles.nonsingular (hp.tiles.large_atom hi hlarge).2.2
  exact ⟨P, hp, fun i => hn i (by rw [active_free ht]; exact mem_univ _), hc⟩

theorem build (m : ℕ) : ∃ P : Finset (Cell (Fin (4*m+3))),
    IsPartition P ∧ Doubled P ∧ #P = 5*(m+1) := by
  induction m with
  | zero => exact base
  | succ m ih =>
    obtain ⟨P, hp, hd, hc⟩ := ih
    obtain ⟨Q, hq, hd', hc'⟩ := base
    have hcard : Fintype.card (Join (Fin (4*m+3)) (Fin 3)) = 4*(m+1)+3 := by
      unfold Join
      rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    obtain ⟨R, hr, hdR, hsize⟩ := renumber (Fintype.equivFinOfCardEq hcard)
      (join_part hp hq) (join_double hd hd' (by omega) (by omega))
    rw [join_card] at hsize
    exact ⟨R, hr, hdR, by omega⟩

end Graft

/-- Both bounds are attained by the same examples at every deficiency k ≥ 2. -/
theorem sharp_examples {k : ℕ} (hk : 2 ≤ k) :
    ∃ P : Finset (Cell (Fin (4*k-5))), ∃ h : IsPartition P,
      Doubled P ∧ #P = 5 * (k-1) ∧ #(exceptional h) = 3 * (k-1) := by
  obtain ⟨P, hp, hd, hc⟩ := Graft.build (k-2)
  have he : Fintype.card (Fin (4*(k-2)+3)) = 4*k-5 := by rw [Fintype.card_fin]; omega
  obtain ⟨Q, hq, hdq, hcq⟩ := Graft.renumber (Fintype.equivFinOfCardEq he) hp hd
  have ht : FiveTree free Q := (nonsingular_extremal_iff hq hdq.tight).mpr
    ⟨hdq, by rw [Fintype.card_fin]; omega⟩
  refine ⟨Q, hq, hdq, by omega, ?_⟩
  rw [exceptional_eq hq hdq.tight ht, Fintype.card_fin]
  omega

def variableCounts (k : ℕ) : Set ℕ :=
  {n | ∃ P : Finset (Cell (Fin n)), IsPartition P ∧ Doubled P ∧ #P = n + k}

theorem nonsingular_maximum {k : ℕ} (hk : 2 ≤ k) :
    IsGreatest (variableCounts k) (4*k-5) := by
  constructor
  · obtain ⟨P, h, hd, hc, _⟩ := sharp_examples hk
    exact ⟨P, h, hd, by omega⟩
  rintro n ⟨P, h, hd, hc⟩
  by_cases hn : 0 < n
  · letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hl := nonsingular_bound h hd
    rw [Fintype.card_fin] at hl
    omega
  omega
end Subcube
