import Subcube.Endpoint

/-! # Size of a coordinatewise expansion over a larger alphabet -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

namespace Expansion

abbrev Maps (ι : Type) (q : ℕ) := ι → Fin q → Bool
abbrev Pattern (ι : Type) (q : ℕ) := ι → Option (Fin q)

variable {q r : ℕ}

def sizesOf (φ : Maps ι q) : Sizes ι :=
  fun i b => #(univ.filter fun t => φ i t = b)

theorem valid_of_surjective {φ : Maps ι q} (hs : ∀ i, Function.Surjective (φ i))
    (hq : q = r+2) : Valid r (sizesOf φ) := by
  intro i
  have hpos (b) : 1 ≤ sizesOf φ i b := by
    obtain ⟨v, hv⟩ := hs i b
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  refine ⟨hpos _, hpos _, ?_⟩
  have he := card_filter_add_card_filter_not (s := univ) (fun j => φ i j = false)
  simpa [sizesOf, hq] using he

def code (φ : Maps ι q) (a : Pattern ι q) : Cell ι := fun i => (a i).map (φ i)

variable [Fintype ι]

/-- All preimage patterns, preserving every star. -/
def liftFamily (φ : Maps ι q) (P : Finset (Cell ι)) :=
  univ.filter fun a : Pattern ι q => code φ a ∈ P

theorem mem_lift {φ : Maps ι q} {P : Finset (Cell ι)} {a : Pattern ι q} :
    a ∈ liftFamily φ P ↔ code φ a ∈ P := by simp [liftFamily]

private def choices (φ : Maps ι q) (a : Cell ι) (i : ι) : Finset (Option (Fin q)) :=
  univ.filter fun v => v.map (φ i) = a i

omit [Fintype ι] in
private theorem choices_size (φ : Maps ι q) (a : Cell ι) (i : ι) :
    #(choices φ a i) = factor (sizesOf φ) a i := by
  cases h : a i with
  | none =>
    have he : choices φ a i = {none} := by
      ext b
      cases b <;> simp [choices, h]
    rw [he, card_singleton, factor, h]
  | some b =>
    have he : choices φ a i = (univ.filter (fun j => φ i j = b)).image some := by
      ext v
      cases v <;> simp [choices, h]
    rw [he, card_image_of_injective _ (Option.some_injective _), factor, h]
    rfl

private def fiber (φ : Maps ι q) (a : Cell ι) : Finset (Pattern ι q) :=
  Fintype.piFinset (choices φ a)

private theorem mem_fiber {φ : Maps ι q} {a : Cell ι} {x : Pattern ι q} :
    x ∈ fiber φ a ↔ code φ x = a := by
  simp [fiber, Fintype.mem_piFinset, choices, code, funext_iff]

theorem lift_count (φ : Maps ι q) (P : Finset (Cell ι)) :
    #(liftFamily φ P) = cost P (sizesOf φ) := by
  have he : liftFamily φ P = P.biUnion (fiber φ) := by
    ext x
    simp [mem_lift, mem_fiber]
  have hd : (↑P : Set (Cell ι)).PairwiseDisjoint (fiber φ) := by
    intro a _ b _ hn
    apply disjoint_left.mpr
    exact fun _ ha hb => hn ((mem_fiber.mp ha).symm.trans (mem_fiber.mp hb))
  rw [he, card_biUnion hd]
  simp only [fiber, Fintype.card_piFinset, choices_size, cost]

/-- One letter in the false class and all remaining letters in the true class. -/
def standard (ι : Type) (r : ℕ) : Maps ι (r+2) :=
  fun _ j => decide (j ≠ 0)

omit [Fintype ι] in
theorem standard_surj (r : ℕ) (i : ι) : Function.Surjective (standard ι r i) := by
  intro b
  cases b
  · exact ⟨0, by simp [standard]⟩
  · exact ⟨⟨1, by omega⟩, by simp [standard]⟩

omit [Fintype ι] in
theorem standard_sizes (ι : Type) (r : ℕ) :
    sizesOf (standard ι r) = fun _ => extreme r true := by
  funext i b
  have h0 : sizesOf (standard ι r) i false = 1 := by
    have he : univ.filter (fun j => standard ι r i j = false) = {0} := by
      ext j
      simp [standard]
    exact (congrArg card he).trans (card_singleton _)
  have hs := (valid_of_surjective (standard_surj (ι := ι) r) rfl i).2.2
  cases b
  · exact h0
  change sizesOf (standard ι r) i true = r+1
  omega

end Expansion

end Subcube
