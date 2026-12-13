import Subcube.Light
import Mathlib.Order.Interval.Finset.Nat

/-! # Exactly two minimal weight vectors

All profiles are extended by zero. Majorization compares the upper tails
starting at every index, including zero, without a fixed-total convention.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

def tailSum (n : ℕ) (w : ℕ → ℕ) (m : ℕ) := ∑ i ∈ Icc m n, w i

def Majorizes (n : ℕ) (w v : ℕ → ℕ) : Prop :=
  ∀ m, tailSum n v m ≤ tailSum n w m

def Realizable (n : ℕ) (w : ℕ → ℕ) : Prop :=
  ∃ P : Finset (Cell (Fin n)), Admissible P ∧ profile P = w

def MinimalVector (n : ℕ) (w : ℕ → ℕ) : Prop :=
  Realizable n w ∧ ∀ v, Realizable n v → Majorizes n w v → v = w

variable {n : ℕ} {u v w : ℕ → ℕ}

theorem Majorizes.trans (h : Majorizes n u v) (g : Majorizes n v w) : Majorizes n u w :=
  fun m => (g m).trans (h m)

theorem tail_profile (P : Finset (Cell (Fin n))) (m : ℕ) :
    tailSum n (profile P) m = #(P.filter fun a => m ≤ weight a) := by
  simp only [tailSum, profile, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have hle : weight a ≤ n := by simpa using weight_le a
  simp [mem_Icc, hle]

theorem tail_split (hw : Realizable n w) (m : ℕ) :
    tailSum n w m = w m + tailSum n w (m+1) := by
  obtain ⟨P, _, rfl⟩ := hw
  rw [tail_profile, tail_profile]
  simp only [profile, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  split_ifs <;> omega

theorem Majorizes.antisymm (hw : Realizable n w) (hv : Realizable n v)
    (h : Majorizes n w v) (g : Majorizes n v w) : w = v := by
  have he (m) := le_antisymm (g m) (h m)
  funext m
  have h₁ := tail_split hw m
  have h₂ := tail_split hv m
  rw [he m, he (m+1)] at h₁
  omega

theorem realizable_A (hn : 3 ≤ n) : Realizable n (vectorA n) := by
  obtain ⟨P, hp, _, hv⟩ := constructions false hn
  exact ⟨P, hp, hv⟩

theorem realizable_B (hn : 3 ≤ n) : Realizable n (vectorB n) := by
  obtain ⟨P, hp, _, hv⟩ := constructions true hn
  exact ⟨P, hp, hv⟩

private theorem tail_nil (n : ℕ) (w : ℕ → ℕ) (m : ℕ) (hz : ∀ i, m ≤ i → w i = 0) :
    tailSum n w m = 0 := sum_eq_zero fun i hi => hz i (mem_Icc.mp hi).1

theorem tails_A (hn : 3 ≤ n) :
    tailSum n (vectorA n) 0 = 2*n-1 ∧ tailSum n (vectorA n) 1 = 2*n-2 ∧
    tailSum n (vectorA n) 2 = n-1 ∧ ∀ m, 3 ≤ m → tailSum n (vectorA n) m = 0 := by
  have z (m) (hm : 3 ≤ m) : tailSum n (vectorA n) m = 0 := by
    apply tail_nil
    intro i hi
    match i with
    | 0 | 1 | 2 => omega
    | _+3 => rfl
  have h₀ := tail_split (realizable_A hn) 0
  have h₁ := tail_split (realizable_A hn) 1
  have h₂ := tail_split (realizable_A hn) 2
  have h₃ := z 3 le_rfl
  change tailSum n (vectorA n) 0 = 1 + tailSum n (vectorA n) 1 at h₀
  change tailSum n (vectorA n) 1 = (n-1) + tailSum n (vectorA n) 2 at h₁
  change tailSum n (vectorA n) 2 = (n-1) + tailSum n (vectorA n) 3 at h₂
  exact ⟨by omega, by omega, by omega, z⟩

theorem tails_B (hn : 3 ≤ n) :
    tailSum n (vectorB n) 0 = 2*n-1 ∧ tailSum n (vectorB n) 1 = 2*n-2 ∧
    tailSum n (vectorB n) 2 = n-2 ∧ tailSum n (vectorB n) 3 = 1 ∧
    ∀ m, 4 ≤ m → tailSum n (vectorB n) m = 0 := by
  have z (m) (hm : 4 ≤ m) : tailSum n (vectorB n) m = 0 := by
    apply tail_nil
    intro i hi
    match i with
    | 0 | 1 | 2 | 3 => omega
    | _+4 => rfl
  have h₀ := tail_split (realizable_B hn) 0
  have h₁ := tail_split (realizable_B hn) 1
  have h₂ := tail_split (realizable_B hn) 2
  have h₃ := tail_split (realizable_B hn) 3
  have h₄ := z 4 le_rfl
  change tailSum n (vectorB n) 0 = 1 + tailSum n (vectorB n) 1 at h₀
  change tailSum n (vectorB n) 1 = n + tailSum n (vectorB n) 2 at h₁
  change tailSum n (vectorB n) 2 = (n-3) + tailSum n (vectorB n) 3 at h₂
  change tailSum n (vectorB n) 3 = 1 + tailSum n (vectorB n) 4 at h₃
  exact ⟨by omega, by omega, by omega, by omega, z⟩

theorem weight_dichotomy (hn : 3 ≤ n) (hw : Realizable n w) :
    Majorizes n w (vectorA n) ∨ Majorizes n w (vectorB n) := by
  obtain ⟨P, ⟨h, ht, irr⟩, rfl⟩ := hw
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have h0 : 2*n-1 ≤ tailSum n (profile P) 0 := by
    simpa [tail_profile] using filmus_lower hn P h ht irr
  have hp : Realizable n (profile P) := ⟨P, ⟨h, ht, irr⟩, rfl⟩
  have h1 := tail_split hp 0
  have h2 := tail_split hp 1
  norm_num at h1 h2
  have hz := h.profile_zero
  have ho := h.profile_one.1
  rw [Fintype.card_fin] at ho
  by_cases enough : n-1 ≤ tailSum n (profile P) 2
  · left
    obtain ⟨a0, a1, a2, a3⟩ := tails_A hn
    intro m
    match m with
    | 0 | 1 | 2 => omega
    | m+3 => rw [a3 _ (by omega)]; exact Nat.zero_le _
  right
  have he : profile P 1 = Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨a, ha, hea⟩ := h.heavy_cell irr he
  have h3 : 1 ≤ tailSum n (profile P) 3 := by
    rw [tail_profile]
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hea⟩⟩
  obtain ⟨b0, b1, b2, b3, b4⟩ := tails_B hn
  intro m
  match m with
  | 0 | 1 | 2 | 3 => omega
  | m+4 => rw [b4 _ (by omega)]; exact Nat.zero_le _

theorem incomparable (hn : 3 ≤ n) :
    ¬ Majorizes n (vectorA n) (vectorB n) ∧ ¬ Majorizes n (vectorB n) (vectorA n) := by
  obtain ⟨_, _, ha, ha'⟩ := tails_A hn
  obtain ⟨_, _, hb, hb', _⟩ := tails_B hn
  constructor
  · intro h
    have := h 3
    rw [ha' 3 le_rfl, hb'] at this
    omega
  · intro h
    have := h 2
    omega

/-- Filmus et al., Conjecture 28 (Conjecture 2 in arXiv v4).
Both listed vectors occur, and minimality is an equivalence. -/
theorem minimal_weight_vectors {n : ℕ} (hn : 3 ≤ n) (w : ℕ → ℕ) :
    MinimalVector n w ↔ w = vectorA n ∨ w = vectorB n := by
  constructor
  · rintro ⟨hw, hm⟩
    rcases weight_dichotomy hn hw with ha|hb
    · exact Or.inl (hm _ (realizable_A hn) ha).symm
    · exact Or.inr (hm _ (realizable_B hn) hb).symm
  rintro (rfl|rfl)
  · refine ⟨realizable_A hn, fun v hv h => ?_⟩
    rcases weight_dichotomy hn hv with ha|hb
    · exact Majorizes.antisymm hv (realizable_A hn) ha h
    · exact ((incomparable hn).1 (h.trans hb)).elim
  · refine ⟨realizable_B hn, fun v hv h => ?_⟩
    rcases weight_dichotomy hn hv with ha|hb
    · exact ((incomparable hn).2 (h.trans ha)).elim
    · exact Majorizes.antisymm hv (realizable_B hn) hb h
end Subcube
