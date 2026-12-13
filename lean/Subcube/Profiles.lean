import Subcube.Step

/-! # Weight profiles and the induction invariant for the construction -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

section
variable [Fintype ι]

def ones (a : Cell ι) := univ.filter fun i => a i = some true

def weight (a : Cell ι) : ℕ := #(ones a)

/-- The ordinary weight vector, extended by zero above the dimension. -/
def profile (P : Finset (Cell ι)) (m : ℕ) : ℕ := #(P.filter (fun a => weight a = m))

theorem weight_le (a : Cell ι) : weight a ≤ Fintype.card ι := (card_le_univ _)

theorem profile_insert {a : Cell ι} {P : Finset (Cell ι)} (ha : a ∉ P) (m : ℕ) :
    profile (insert a P) m = profile P m + if weight a = m then 1 else 0 := by
  unfold profile
  rw [filter_insert]
  split
  · exact card_insert_of_notMem (fun he => ha (mem_filter.mp he).1)
  · simp

end

def vectorA (n m : ℕ) : ℕ :=
  match m with
  | 0 => 1
  | 1 => n - 1
  | 2 => n - 1
  | _ => 0

def vectorB (n m : ℕ) : ℕ :=
  match m with
  | 0 => 1
  | 1 => n
  | 2 => n - 3
  | 3 => 1
  | _ => 0

namespace Extension

variable {n : ℕ} {P : Finset (Cell (Fin n))} {p A B : Cell (Fin n)}

theorem weight_head (t : Option Bool) (a : Cell (Fin n)) :
    weight (head t a) = (if t = some true then 1 else 0) + weight a := by
  simp only [weight, ones, card_filter, Fin.sum_univ_succ, head_zero, head_succ]
  rfl

theorem carry_weight (p a : Cell (Fin n)) : weight (carry p a) = weight a := by
  rw [carry, weight_head, mark]
  split <;> simp

theorem true_not_mem (P : Finset (Cell (Fin n))) (p A : Cell (Fin n)) :
    head (some true) A ∉ P.image (carry p) := by
  rintro he
  obtain ⟨a, _, ha⟩ := mem_image.mp he
  have eq := (head_inj.mp ha).1
  unfold mark at eq
  split at eq <;> contradiction

theorem step_count (P : Finset (Cell (Fin n))) (p : Cell (Fin n)) (hne : A ≠ B) :
    #(step P p A B) = #P + 2 := by
  have hn : head (some true) A ∉ insert (head (some true) B) (P.image (carry p)) := by
    rw [mem_insert]
    exact not_or.mpr ⟨fun e => hne (head_inj.mp e).2, true_not_mem _ _ _⟩
  rw [step, card_insert_of_notMem hn, card_insert_of_notMem (true_not_mem P p B),
    card_image_of_injective _ (carry_inj p)]

theorem step_profile (P : Finset (Cell (Fin n))) (p : Cell (Fin n))
    (ha : weight A = 1) (hb : weight B = 0) (m : ℕ) :
    profile (step P p A B) m = profile P m + (if 1 = m then 1 else 0) +
      (if 2 = m then 1 else 0) := by
  have hne : A ≠ B := by grind
  have hn : head (some true) A ∉ insert (head (some true) B) (P.image (carry p)) := by
    rw [mem_insert]
    exact not_or.mpr ⟨fun e => hne (head_inj.mp e).2, true_not_mem _ _ _⟩
  have he : profile (P.image (carry p)) m = profile P m := by
    simp only [profile, filter_image, carry_weight, card_image_of_injective _ (carry_inj p)]
  rw [step, profile_insert hn, profile_insert (true_not_mem P p B), he, weight_head,
    weight_head, ha, hb]
  simp

private theorem free_layer (h : IsPartition P) :
    IsPartition (P.image (head none)) := by
  intro x
  obtain ⟨b, y, rfl⟩ := split_word x
  obtain ⟨a, ⟨ha, hf⟩, hu⟩ := h y
  refine ⟨head none a, ⟨mem_image_of_mem _ ha, fits_bit.mpr ⟨.inl rfl, hf⟩⟩, ?_⟩
  rintro c ⟨hc, hx⟩
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
  rw [hu _ ⟨hd, (fits_bit.mp hx).2⟩]

private theorem span_next (hs : ∀ d, Contains d A → Contains d B → d = free) :
    ∀ d, Contains d (head none A) → Contains d (head none B) → d = free := by
  intro d ha hb
  obtain ⟨t, a, rfl⟩ := split_cell d
  have ht : t = none := by
    cases t with
    | none => rfl
    | some b =>
      have he := ha.at_bit (i := 0) (t := b) rfl
      simp at he
  subst t
  have rest (c) (hc : Contains (head none a) (head none c)) : Contains a c := by
    intro x hx
    exact (fits_bit.mp (hc (bit false x) (fits_bit.mpr ⟨.inl rfl, hx⟩))).2
  rw [hs a (rest A ha) (rest B hb), head_free]

/-- The triple on the right is carried along, with its new coordinate free. -/
structure Frame (P : Finset (Cell (Fin n))) (p A B : Cell (Fin n)) : Prop where
  part : IsPartition P
  tight : Tight P
  simple : Simple P
  side : IsPartition {p,A,B}
  common : p ∈ P
  exclA : A ∉ P
  exclB : B ∉ P
  span : ∀ d, Contains d A → Contains d B → d = free
  wtA : weight A = 1
  wtB : weight B = 0

theorem Frame.next (h : Frame P p A B) :
    Frame (step P p A B) (head none p) (head none A) (head none B) := by
  refine ⟨partition h.part h.side h.common h.exclA h.exclB, Extension.tight h.tight _ _ _,
    Extension.simple h.part h.simple h.side h.common h.exclA h.exclB h.span,
    ?_, ?_, ?_, ?_, span_next h.span, ?_, ?_⟩
  · simpa using free_layer h.side
  · simpa [carry, mark] using
      (show carry p p ∈ step P p A B from
        mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ h.common)))
  · intro hm
    exact h.exclA ((cut h.common h.exclA h.exclB (b := false)).mp ⟨hm, .inl rfl⟩).1
  · intro hm
    exact h.exclB ((cut h.common h.exclA h.exclB (b := false)).mp ⟨hm, .inl rfl⟩).1
  · simp [weight_head, h.wtA]
  · simp [weight_head, h.wtB]

end Extension

end Subcube
