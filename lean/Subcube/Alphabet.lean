import Subcube.WeightCost
import Subcube.LiftValidity

/-! # The optimal size among direct alphabet expansions

This concerns only the construction in Proposition 3.2 of the source
paper. It imposes no claim on arbitrary nonbinary partitions.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

namespace Expansion

def twist (z : Word ι) (a : Cell ι) : Cell ι := fun i =>
  if z i then a i else (a i).map Bool.not

def wire (z x : Word ι) : Word ι := fun i => if z i then x i else !x i

theorem twist_inv (z : Word ι) : Function.Involutive (twist z) := by
  intro a
  funext i
  cases h : z i <;> cases e : a i <;> simp [twist, h, e]

theorem wire_inv (z : Word ι) : Function.Involutive (wire z) := by
  intro x
  funext i
  cases h : z i <;> simp [wire, h]

theorem twist_fits (z : Word ι) (a : Cell ι) (x : Word ι) :
    Fits (twist z a) x ↔ Fits a (wire z x) := by
  constructor
  · intro h i v he
    cases e : z i
    · have hf := h i (!v) (by simp [twist, e, he])
      simp [wire, e, hf]
    · simp [wire, e, h i v (by simp [twist, e, he])]
  intro h i v he
  cases ha : a i with
  | none => simp [twist, ha] at he
  | some u =>
    have hx := h i _ ha
    cases e : z i <;> simp [twist, wire, ha, e] at he hx <;> simp [hx, he]

variable [Fintype ι] {P : Finset (Cell ι)}

theorem twist_admissible (z : Word ι) (hp : Admissible P) :
    Admissible (P.image (twist z)) := by
  obtain ⟨h, ht, hi⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, ⟨ha, hf⟩, hu⟩ := h (wire z x)
    refine ⟨twist z a, ⟨mem_image_of_mem _ ha, (twist_fits z a x).mpr hf⟩, ?_⟩
    rintro b ⟨hb, hy⟩
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    exact congrArg _ (hu c ⟨hc, (twist_fits _ _ _).mp hy⟩)
  · intro i
    obtain ⟨a, ha, he⟩ := ht i
    refine ⟨_, mem_image_of_mem _ ha, ?_⟩
    cases e : z i <;> simp [twist, e, he]
  intro R hs h2 hlt d he
  obtain ⟨Q, hq, rfl⟩ := subset_image_iff.mp hs
  have inj := (twist_inv z).injective
  simp only [card_image_of_injective _ inj] at h2 hlt
  apply hi Q hq h2 hlt (twist z d)
  ext x
  change (∃ a ∈ Q, Fits a x) ↔ Fits (twist z d) x
  rw [twist_fits]
  have hd := Set.ext_iff.mp he (wire z x)
  constructor
  · rintro ⟨a, ha, hx⟩
    apply hd.mp
    exact ⟨_, mem_image_of_mem _ ha, (twist_fits _ _ _).mpr (by rwa [wire_inv z x])⟩
  intro hx
  obtain ⟨a, ha, hf⟩ := hd.mpr hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
  rw [twist_fits, wire_inv z x] at hf
  exact ⟨b, hb, hf⟩

theorem extreme_cost (z : Word ι) (r : ℕ) (P : Finset (Cell ι)) :
    cost P (fun i => extreme r (z i)) = expCost r (P.image (twist z)) := by
  rw [expCost, sum_image (twist_inv z).injective.injOn]
  apply sum_congr rfl
  intro a _
  rw [weight, ones, ← prod_const, prod_filter]
  apply prod_congr rfl
  intro i _
  cases e : a i with
  | none => cases h : z i <;> simp [factor, twist, e, h]
  | some b => cases h : z i <;> cases b <;> simp [factor, twist, extreme, e, h]

theorem standard_cost (r : ℕ) (P : Finset (Cell ι)) :
    #(liftFamily (standard ι r) P) = expCost r P := by
  have he : twist (fun _ : ι => true) = id := by
    funext a i
    simp [twist]
  rw [lift_count, standard_sizes]
  simpa [he] using extreme_cost (fun _ : ι => true) r P

variable {n q : ℕ}

theorem lift_lower (hn : 3 ≤ n) (hq : 2 ≤ q)
    {P : Finset (Cell (Fin n))} (hp : Admissible P)
    (φ : Maps (Fin n) q) (hs : ∀ i, Function.Surjective (φ i)) :
    (n-1)*q*(q-1)+1 ≤ #(liftFamily φ P) := by
  let r := q-2
  have he : q = r+2 := by unfold r; omega
  obtain ⟨z, hz⟩ := endpoints P (valid_of_surjective hs he)
  rw [lift_count]
  rw [extreme_cost] at hz
  have hl := (lower r hn (twist_admissible z hp)).trans hz
  rw [show q-1 = r+1 by omega]
  exact (show (n-1)*q*(r+1)+1 = (n-1)*(r+2)*(r+1)+1 by rw [← he]).le.trans hl

def expansionSizes (n q : ℕ) : Set ℕ :=
  { t | ∃ (P : Finset (Cell (Fin n))) (φ : Maps (Fin n) q),
    Admissible P ∧ (∀ i, Function.Surjective (φ i)) ∧
    PartitionQ (liftFamily φ P) ∧ TightQ (liftFamily φ P) ∧
    IrreducibleQ (liftFamily φ P) ∧ #(liftFamily φ P) = t }

/-- The minimum within the class of direct expansions, for every q ≥ 2. -/
theorem expansion_minimum (hn : 3 ≤ n) (hq : 2 ≤ q) :
    IsLeast (expansionSizes n q) ((n-1)*q*(q-1)+1) := by
  constructor
  · obtain ⟨r, rfl⟩ : ∃ r, q = r+2 := ⟨q-2, by omega⟩
    obtain ⟨P, hp, _, he⟩ := constructions false hn
    let φ := standard (Fin n) r
    have hs : ∀ i, Function.Surjective (φ i) := standard_surj r
    refine ⟨P, φ, hp, hs, lift_part hp.1 _, lift_tight hp.1 hp.2.1 hs,
      lift_irr hp.1 hp.2.2 hs, ?_⟩
    exact (standard_cost r P).trans (attained r hn he)
  rintro t ⟨P, φ, hp, hs, _, _, _, rfl⟩
  exact lift_lower hn hq hp φ hs

end Expansion

end Subcube
