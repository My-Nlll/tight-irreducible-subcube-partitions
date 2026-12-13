import Subcube.Sparse

/-! # Independent representatives

A finite proof of the form of Rado's theorem needed here. We keep an
already chosen sparse set B throughout the induction. The rank condition
is stated using sparse spanning sets, so no abstract rank function is needed.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

namespace Selection

variable (ok : Triple ι → Prop)

/-- I spans every available option with a mark in X. -/
def Covers (I : Finset (Triple ι)) (X : Finset ι) : Prop :=
  ∀ e, e.1 ∈ X → ok e → Spans I e

def Enough (B : Finset (Triple ι)) (M : Finset ι) : Prop :=
  ∀ X ⊆ M, ∀ I, Sparse I → B ⊆ I → Covers ok I X → #B + #X ≤ #I

structure Reps (B : Finset (Triple ι)) (M : Finset ι) (J : Finset (Triple ι)) : Prop where
  sparse : Sparse J
  sub : B ⊆ J
  size : #J = #B + #M
  chosen : ∀ e ∈ J, e ∉ B → e.1 ∈ M ∧ ok e
  represented : ∀ i ∈ M, ∃ e ∈ J, e.1 = i ∧ ok e

variable {ok} {B I J K : Finset (Triple ι)} {M X : Finset ι}

theorem Reps.join (h : Reps ok B X J) (h' : Reps ok J (M \ X) K) (hs : X ⊆ M) :
    Reps ok B M K := by
  refine ⟨h'.sparse, h.sub.trans h'.sub, ?_, ?_, ?_⟩
  · rw [h'.size, h.size, card_sdiff_of_subset hs]
    have := card_le_card hs
    omega
  · intro e he hn
    by_cases hj : e ∈ J
    · obtain ⟨hx, ho⟩ := h.chosen e hj hn
      exact ⟨hs hx, ho⟩
    obtain ⟨hm, ho⟩ := h'.chosen e he hj
    exact ⟨(mem_sdiff.mp hm).1, ho⟩
  intro i hi
  by_cases hx : i ∈ X
  · obtain ⟨e, he, ht, ho⟩ := h.represented i hx
    exact ⟨_, h'.sub he, ht, ho⟩
  exact h'.represented i (mem_sdiff.mpr ⟨hi, hx⟩)

theorem smaller_complement (hs : X ⊆ M) (hn : X.Nonempty) : M \ X ⊂ M := by
  obtain ⟨i, hi⟩ := hn
  exact ⟨sdiff_subset, fun hc => (mem_sdiff.mp (hc (hs hi))).2 hi⟩

variable [Fintype ι]

theorem Reps.spans (valid : ∀ e, ok e → #(vertices e) = 3)
    (h : Reps ok B X J) (hi : Sparse I) (hb : B ⊆ I)
    (hc : Covers ok I X) (heq : #I = #B + #X) : Covers ok J X := by
  intro e hx ho
  by_contra hn
  have he : e ∉ J := fun hm => hn (h.sparse.spans_mem hm)
  have hs := h.sparse.extend (valid _ ho) hn
  have hle := hi.count_spanned hs (by
    intro a ha
    rcases mem_insert.mp ha with rfl|hj
    · exact hc a hx ho
    by_cases hm : a ∈ B
    · exact hi.spans_mem (hb hm)
    obtain ⟨ht, hv⟩ := h.chosen a hj hm
    exact hc a ht hv)
  rw [card_insert_of_notMem he, h.size, heq] at hle
  omega

omit [Fintype ι] in
theorem contract (hx : X ⊆ M) (h : Enough ok B M)
    (r : Reps ok B X J) (hc : Covers ok J X) : Enough ok J (M \ X) := by
  intro Y hy D hd hj hdY
  have hs : X ∪ Y ⊆ M := union_subset hx (hy.trans sdiff_subset)
  have hdis : Disjoint X Y := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hy hb)).2 ha
  have hle := h _ hs D hd (r.sub.trans hj) (by
    intro e he ho
    rcases mem_union.mp he with he'|he'
    · exact (hc e he' ho).mono hd hj
    exact hdY e he' ho)
  rw [card_union_of_disjoint hdis, ← Nat.add_assoc, ← r.size] at hle
  exact hle

theorem select (valid : ∀ e, ok e → #(vertices e) = 3)
    (hb : Sparse B) (h : Enough ok B M) : ∃ J, Reps ok B M J := by
  induction M using Finset.strongInductionOn generalizing B with
  | _ M ih =>
    rcases M.eq_empty_or_nonempty with rfl|⟨i, hi⟩
    · exact ⟨B, hb, subset_refl _, by simp, by simp, by simp⟩
    by_cases ht : ∃ X, X ⊂ M ∧ X.Nonempty ∧
        ∃ I, Sparse I ∧ B ⊆ I ∧ Covers ok I X ∧ #I = #B + #X
    · obtain ⟨X, hs, hn, D, hd, hdB, hc, he⟩ := ht
      obtain ⟨J, r⟩ := ih X hs hb (fun Y hy => h Y (hy.trans hs.1))
      have hcJ := r.spans valid hd hdB hc he
      obtain ⟨K, r'⟩ := ih (M \ X) (smaller_complement hs.1 hn) r.sparse
        (contract hs.1 h r hcJ)
      exact ⟨K, r.join r' hs.1⟩
    have hs : ({i} : Finset ι) ⊆ M := singleton_subset_iff.mpr hi
    have hn : ¬ Covers ok B {i} := by
      intro hc
      have hle := h _ hs B hb (subset_refl _) hc
      simp at hle
    unfold Covers at hn
    push Not at hn
    obtain ⟨e, he, ho, he'⟩ := hn
    have heq := mem_singleton.mp he
    have hne : e ∉ B := fun heB => he' (hb.spans_mem heB)
    have hJ := hb.extend (valid _ ho) he'
    have r : Reps ok B {i} (insert e B) := by
      refine ⟨hJ, subset_insert _ _, by simp [hne], ?_, ?_⟩
      · intro a ha ha'
        have he'' := (mem_insert.mp ha).resolve_right ha'
        exact he''.symm ▸ (show e.1 ∈ ({i} : Finset ι) ∧ ok e from ⟨he, ho⟩)
      intro j hj
      rw [mem_singleton.mp hj]
      exact ⟨e, mem_insert_self _ _, heq, ho⟩
    have hres : Enough ok (insert e B) (M \ {i}) := by
      intro X hx D hd hj hc
      rcases X.eq_empty_or_nonempty with rfl|hnx
      · simpa using card_le_card hj
      have hsub : X ⊂ M := ⟨hx.trans sdiff_subset, fun hm =>
        (mem_sdiff.mp (hx (hm hi))).2 (mem_singleton_self _)⟩
      have hBD := r.sub.trans hj
      have hle := h X hsub.1 D hd hBD hc
      have hdne : #D ≠ #B + #X :=
        fun heD => ht ⟨X, hsub, hnx, D, hd, hBD, hc, heD⟩
      rw [card_insert_of_notMem hne]
      omega
    obtain ⟨K, r'⟩ := ih _ (smaller_complement hs (singleton_nonempty _)) hJ hres
    exact ⟨K, r.join r' hs⟩

end Selection

end Subcube
