import Subcube.Lift
import Subcube.Minimum

/-! # Validity of the direct q-ary expansion -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

namespace Expansion
variable {q : ℕ} {φ : Maps ι q} {P : Finset (Cell ι)}

abbrev Input (ι : Type) (q : ℕ) := ι → Fin q

def CoversQ (a : Pattern ι q) (y : Input ι q) : Prop :=
  ∀ i v, a i = some v → y i = v

def PartitionQ (G : Finset (Pattern ι q)) : Prop :=
  ∀ y, ∃! a, a ∈ G ∧ CoversQ a y

def TightQ (G : Finset (Pattern ι q)) : Prop :=
  ∀ i, ∃ a ∈ G, a i ≠ none

def IrreducibleQ (G : Finset (Pattern ι q)) : Prop :=
  ∀ A ⊆ G, 2 ≤ #A → #A < #G → ∀ d : Pattern ι q,
    ¬ ∀ y, (∃ a ∈ A, CoversQ a y) ↔ CoversQ d y

def project (φ : Maps ι q) (y : Input ι q) : Word ι := fun i => φ i (y i)

theorem proj_fits {a : Pattern ι q} {y : Input ι q} (hy : CoversQ a y) (φ : Maps ι q) :
    Fits (code φ a) (project φ y) := by
  intro i b he
  unfold code at he
  cases ea : a i with
  | none => simp [ea] at he
  | some v =>
    simp [ea] at he
    exact (congrArg (φ i) (hy i v ea)).trans he

theorem extend_input (hs : ∀ i, Function.Surjective (φ i))
    {a : Pattern ι q} {x : Word ι} (hx : Fits (code φ a) x) :
    ∃ y, CoversQ a y ∧ project φ y = x := by
  choose f hf using fun i => hs i (x i)
  let y : Input ι q := fun i => (a i).getD (f i)
  refine ⟨y, fun i v he => by simp [y, he], ?_⟩
  funext i
  cases he : a i with
  | none => simp [project, y, he, hf]
  | some v =>
    have h := hx i (φ i v) (by simp [code, he])
    simp [project, y, he, h]

theorem pattern_eq {a b : Pattern ι q} {y : Input ι q}
    (ha : CoversQ a y) (hb : CoversQ b y) (he : code φ a = code φ b) : a = b := by
  funext i
  have hi := congrFun he i
  unfold code at hi
  cases ea : a i <;> cases eb : b i <;> simp [ea, eb] at hi ⊢
  exact (ha _ _ ea).symm.trans (hb _ _ eb)

variable [Fintype ι]

theorem lift_part (h : IsPartition P) (φ : Maps ι q) : PartitionQ (liftFamily φ P) := by
  intro y
  let c := h.box (project φ y)
  let a : Pattern ι q := fun i => if c i = none then none else some (y i)
  have he : code φ a = c := by
    funext i
    by_cases hi : c i = none
    · simp [code, a, hi]
    have hx : c i = some (φ i (y i)) := (h.fits _).value hi
    simp [code, a, hx]
  have ha : CoversQ a y := by
    intro i v hv
    unfold a at hv
    split at hv <;> simp_all only [Option.some.injEq, reduceCtorEq]
  refine ⟨a, ⟨mem_lift.mpr (he.symm ▸ h.mem _), ha⟩, ?_⟩
  rintro b ⟨hm, hb⟩
  exact pattern_eq hb ha (((h.box_eq (mem_lift.mp hm) (proj_fits hb φ)).symm).trans he.symm)

theorem lift_tight (h : IsPartition P) (ht : Tight P)
    (hs : ∀ i, Function.Surjective (φ i)) : TightQ (liftFamily φ P) := by
  intro i
  obtain ⟨x, hx⟩ := h.used ht i
  choose y hy using fun j => hs j (x j)
  obtain ⟨a, ⟨ha, hf⟩, _⟩ := lift_part h φ y
  have he : project φ y = x := funext hy
  have eq := h.box_eq (mem_lift.mp ha) (proj_fits hf φ)
  rw [he] at eq
  refine ⟨a, ha, fun hi => hx ?_⟩
  rw [eq]
  simp [code, hi]

theorem lift_irr (h : IsPartition P) (irr : Irreducible P)
    (hs : ∀ i, Function.Surjective (φ i)) : IrreducibleQ (liftFamily φ P) := by
  intro A hA hn hp d hd
  let B := A.image (code φ)
  have hB : B ⊆ P := image_subset_iff.mpr fun _ ha => mem_lift.mp (hA ha)
  have eq (x) : (∃ b ∈ B, Fits b x) ↔ Fits (code φ d) x := by
    constructor
    · rintro ⟨b, hb, hf⟩
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      obtain ⟨y, hy, he⟩ := extend_input hs hf
      exact he ▸ proj_fits ((hd y).mp ⟨a, ha, hy⟩) φ
    intro hx
    obtain ⟨y, hy, he⟩ := extend_input hs hx
    obtain ⟨a, ha, hf⟩ := (hd y).mpr hy
    exact ⟨_, mem_image_of_mem _ ha, he ▸ proj_fits hf φ⟩
  have hw : Whole P (code φ d) := by
    rintro b hb ⟨x, hx, hf⟩ z hz
    obtain ⟨c, hc, hc'⟩ := (eq x).mpr hx
    exact (eq z).mp ⟨b, h.uniq (hB hc) hb hc' hf ▸ hc, hz⟩
  have witness (a : Pattern ι q) : ∃ y, CoversQ a y := by
    obtain ⟨x, hx⟩ := has_point (code φ a)
    obtain ⟨y, hy, _⟩ := extend_input hs hx
    exact ⟨y, hy⟩
  rcases h.simple irr _ hw with he|hm
  · have freeQ (y) : CoversQ d y := by
      intro i v hi
      have := congrFun he i
      simp [code, hi, free] at this
    apply hp.not_ge
    apply card_le_card
    intro a ha
    obtain ⟨y, hy⟩ := witness a
    obtain ⟨b, hb, hf⟩ := (hd y).mpr (freeQ y)
    have e := (lift_part h φ y).unique ⟨hA hb, hf⟩ ⟨ha, hy⟩
    exact e ▸ hb
  have only (a) (ha : a ∈ A) : a = d := by
    obtain ⟨y, hy⟩ := witness a
    have hf := (hd y).mp ⟨a, ha, hy⟩
    exact pattern_eq hy hf (h.uniq (mem_lift.mp (hA ha)) hm (proj_fits hy φ) (proj_fits hf φ))
  obtain ⟨a, ha, b, hb, hne⟩ := one_lt_card.mp hn
  exact hne ((only a ha).trans (only b hb).symm)

end Expansion

end Subcube
