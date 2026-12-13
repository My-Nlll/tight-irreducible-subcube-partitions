import Subcube.Faces
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin

/-! # Extending the two extremal families by one coordinate

Glue two partitions along their one common cell. The second partition
has exactly three cells, and the two unshared cells span the whole cube.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

namespace Extension

variable {n : ℕ}

def head (b : Option Bool) (a : Cell (Fin n)) : Cell (Fin (n+1)) := Fin.cons b a

def bit (b : Bool) (x : Word (Fin n)) : Word (Fin (n+1)) := Fin.cons b x

@[simp] theorem head_zero (b : Option Bool) (a : Cell (Fin n)) : head b a 0 = b := rfl

@[simp] theorem head_succ (b : Option Bool) (a : Cell (Fin n)) (i : Fin n) :
    head b a i.succ = a i := by simp [head]

@[simp] theorem head_inj {b c : Option Bool} {a d : Cell (Fin n)} :
    head b a = head c d ↔ b = c ∧ a = d := Fin.cons_inj

theorem head_free : head none (free : Cell (Fin n)) = free := by
  funext i
  cases i using Fin.cases <;> simp [free]

theorem split_word (x : Word (Fin (n+1))) : ∃ b y, x = bit b y :=
  ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩

theorem split_cell (c : Cell (Fin (n+1))) : ∃ t a, c = head t a :=
  ⟨c 0, Fin.tail c, (Fin.cons_self_tail c).symm⟩

@[simp] theorem fits_bit {a : Cell (Fin n)} {x : Word (Fin n)}
    {t : Option Bool} {b : Bool} :
    Fits (head t a) (bit b x) ↔ (t = none ∨ t = some b) ∧ Fits a x := by
  rw [Fits, Fin.forall_fin_succ]
  cases t <;> simp [Fits, bit]
  grind

variable (P : Finset (Cell (Fin n))) (p A B : Cell (Fin n))

def mark (p : Cell (Fin n)) (b : Bool) (a : Cell (Fin n)) : Option Bool :=
  if a = p then none else some b

def carry (p a : Cell (Fin n)) := head (mark p false a) a

def step := insert (head (some true) A) (insert (head (some true) B) (P.image (carry p)))

def slice (b : Bool) : Finset (Cell (Fin n)) := if b then {p,A,B} else P

theorem carry_inj : Function.Injective (carry p) :=
  fun _ _ he => (head_inj.mp he).2

variable {P p A B}

theorem cut (hp : p ∈ P) (ha : A ∉ P) (hb : B ∉ P) {a : Cell (Fin n)}
    {t : Option Bool} {b : Bool} :
    head t a ∈ step P p A B ∧ (t = none ∨ t = some b) ↔
    a ∈ slice P p A B b ∧ t = mark p b a := by
  have he : head t a ∈ P.image (carry p) ↔ a ∈ P ∧ t = mark p false a := by
    simp only [mem_image, carry, head_inj]
    grind
  simp only [step, mem_insert, head_inj, he]
  cases b <;> simp [slice, mark] <;> grind

theorem partition (h : IsPartition P) (h' : IsPartition {p,A,B})
    (hp : p ∈ P) (ha : A ∉ P) (hb : B ∉ P) : IsPartition (step P p A B) := by
  intro x
  obtain ⟨b, y, rfl⟩ := split_word x
  have hs : IsPartition (slice P p A B b) := by cases b; exact h; exact h'
  obtain ⟨a, ⟨hm, hf⟩, hu⟩ := hs y
  obtain ⟨hmem, hbit⟩ := (cut hp ha hb (a := a) (b := b)).mpr ⟨hm, rfl⟩
  refine ⟨_, ⟨hmem, fits_bit.mpr ⟨hbit, hf⟩⟩, ?_⟩
  rintro c ⟨hc, hx⟩
  obtain ⟨t, d, rfl⟩ := split_cell c
  obtain ⟨ht, hd⟩ := fits_bit.mp hx
  obtain ⟨hm', ht'⟩ := (cut hp ha hb).mp ⟨hc, ht⟩
  rw [ht', hu d ⟨hm', hd⟩]

theorem tight (ht : Tight P) (p A B : Cell (Fin n)) : Tight (step P p A B) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨_, mem_insert_self _ _, by simp⟩
  | succ j =>
    obtain ⟨a, ha, he⟩ := ht j
    refine ⟨carry p a, mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ ha)), ?_⟩
    simpa [carry] using he

theorem whole_slice (hp : p ∈ P) (ha : A ∉ P) (hb : B ∉ P)
    {d : Cell (Fin n)} {t : Option Bool} {b : Bool}
    (hd : Whole (step P p A B) (head t d)) (ht : t = none ∨ t = some b) :
    Whole (slice P p A B b) d := by
  rintro a hm ⟨x, hx, hx'⟩ y hy
  obtain ⟨hmem, hbit⟩ := (cut hp ha hb (a := a) (b := b)).mpr ⟨hm, rfl⟩
  have hc := hd _ hmem ⟨bit b x, fits_bit.mpr ⟨ht, hx⟩, fits_bit.mpr ⟨hbit, hx'⟩⟩
  exact (fits_bit.mp (hc (bit b y) (fits_bit.mpr ⟨hbit, hy⟩))).2

theorem avoid_shared (hp : p ∈ P) {d : Cell (Fin n)} {b : Bool}
    (hd : Whole (step P p A B) (head (some b) d)) : ¬Meets d p := by
  rintro ⟨x, hx, hx'⟩
  have hm : head none p ∈ step P p A B := by
    have he : carry p p = head none p := by simp [carry, mark]
    exact mem_insert_of_mem (mem_insert_of_mem (he ▸ mem_image_of_mem (carry p) hp))
  have hc := hd _ hm ⟨bit b x, fits_bit.mpr ⟨.inr rfl, hx⟩, fits_bit.mpr ⟨.inl rfl, hx'⟩⟩
  have ht := (fits_bit.mp (hc (bit (!b) x) (fits_bit.mpr ⟨.inl rfl, hx'⟩))).1
  cases b <;> simp at ht

theorem meets_free (p : Cell (Fin n)) : Meets free p := by
  obtain ⟨x, hx⟩ := has_point p
  exact ⟨x, fits_free _, hx⟩

private theorem side (h' : IsPartition {p,A,B})
    (span : ∀ d, Contains d A → Contains d B → d = free)
    {d : Cell (Fin n)} (hd : Whole {p,A,B} d) (hn : ¬Meets d p) :
    d = A ∨ d = B := by
  have hc (x) (hx : Fits d x) : Fits A x ∨ Fits B x := by
    obtain ⟨a, ⟨ha, he⟩, _⟩ := h' x
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact (hn ⟨x, hx, he⟩).elim
    · exact Or.inl he
    · exact Or.inr he
  by_cases hA : Meets d A
  · have ca := hd _ (by simp : A ∈ ({p,A,B} : Finset _)) hA
    left
    refine ca.antisymm (fun x hx => (hc x hx).resolve_right fun hb => ?_)
    have he := span d ca (hd B (by simp) ⟨x, hx, hb⟩)
    exact hn (he.symm ▸ meets_free p)
  right
  apply singleton_face (show B ∈ ({p,A,B} : Finset _) by simp) _ hd
  exact fun x hx => (hc x hx).resolve_left fun ha => hA ⟨x, hx, ha⟩

theorem simple (h : IsPartition P) (hs : Simple P) (h' : IsPartition {p,A,B})
    (hp : p ∈ P) (ha : A ∉ P) (hb : B ∉ P)
    (span : ∀ d, Contains d A → Contains d B → d = free) :
    Simple (step P p A B) := by
  intro c hd
  obtain ⟨t, d, rfl⟩ := split_cell c
  cases t with
  | none =>
    have hd₀ : Whole P d := whole_slice hp ha hb hd (b := false) (.inl rfl)
    have hd₁ : Whole {p,A,B} d := whole_slice hp ha hb hd (b := true) (.inl rfl)
    rcases hs d hd₀ with rfl|hm
    · exact Or.inl head_free
    right
    have he : d = p := by
      by_contra hn
      have hf : ¬ Meets d p := fun ⟨_, hy, hy'⟩ => hn (h.uniq hm hp hy hy')
      rcases side h' span hd₁ hf with rfl|rfl <;> contradiction
    exact ((cut hp ha hb (b := false)).mpr ⟨hm, by simp [mark, he]⟩).1
  | some b =>
    right
    have hn := avoid_shared hp hd
    have hw := whole_slice hp ha hb hd (b := b) (.inr rfl)
    have hne : d ≠ p := by
      intro e
      subst d
      obtain ⟨x, hx⟩ := has_point p
      exact hn ⟨x, hx, hx⟩
    have hm : d ∈ slice P p A B b := by
      cases b
      · exact (hs _ hw).resolve_left (fun e => hn (e.symm ▸ meets_free p))
      · rcases side h' span hw hn with rfl|rfl <;> simp [slice]
    exact ((cut hp ha hb (b := b)).mpr ⟨hm, by simp [mark, hne]⟩).1

end Extension

end Subcube
