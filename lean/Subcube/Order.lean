import Subcube.Basic

/-! # Putting each vertex between two of its successors

A finite order construction with two boundary sets. We split at a
vertex pointing left and recurse on the two sides. Addition of the
two rank functions joins the orders.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

namespace Ordering

variable (d : ι → ι → Prop)

def TwoExits (M : Finset ι) : Prop :=
  ∀ X ⊆ M, X.Nonempty → ∀ a, ∃ i ∈ X, ∃ j, d i j ∧ j ∉ X ∧ j ≠ a

/-- Both sides are reachable from every nonempty part of the interior. -/
structure Window (M L : Finset ι) : Prop where
  disj : Disjoint M L
  two : TwoExits d M
  right : ∀ X ⊆ M, X.Nonempty → ∃ i ∈ X, ∃ j, d i j ∧ j ∉ X ∧ j ∉ L
  left : ∀ X ⊆ M, X.Nonempty → ∃ i ∈ X, ∃ j, d i j ∧ j ∉ X ∧ j ∈ M ∪ L

structure Ranks (M L : Finset ι) (f : ι → ℕ) (t : ℕ) : Prop where
  pos : 0 < t
  bound : ∀ i, f i ≤ t
  left : ∀ i ∈ L, f i = 0
  right : ∀ i, i ∉ M → i ∉ L → f i = t
  lower : ∀ i ∈ M, ∃ j, d i j ∧ f j < f i
  upper : ∀ i ∈ M, ∃ j, d i j ∧ f i < f j

variable {d} {M L A B : Finset ι} {v : ι} {f g : ι → ℕ} {s t : ℕ}

theorem Ranks.positive (h : Ranks d M L f s) {i : ι} (hi : i ∉ L) : 0 < f i := by
  by_cases hM : i ∈ M
  · obtain ⟨j, _, hj⟩ := h.lower _ hM
    omega
  rw [h.right _ hM hi]
  exact h.pos

theorem join (h : Window d M L) (hv : v ∈ M) (ha : A ⊆ M)
    (hn : v ∉ A) (hb : B = M \ insert v A)
    (hl : ∃ i ∈ L, d v i) (hr : ∃ i, d v i ∧ i ∉ insert v A ∧ i ∉ L)
    (p : Ranks d A L f s) (q : Ranks d B (insert v A ∪ L) g t) :
    Ranks d M L (fun i => f i + g i) (s + t) := by
  have hd (i) (hi : i ∈ M) : i ∉ L := disjoint_left.mp h.disj hi
  have hf (i) (hi : i ∈ B) : f i = s := by
    obtain ⟨him, hi'⟩ := mem_sdiff.mp (hb ▸ hi : i ∈ M \ insert v A)
    exact p.right i (fun e => hi' (mem_insert_of_mem e)) (hd i him)
  have hg (i) (hi : i ∈ A) : g i = 0 :=
    q.left i (mem_union_left _ (mem_insert_of_mem hi))
  have hvf := p.right v hn (hd v hv)
  have hvg := q.left v (mem_union_left _ (mem_insert_self _ _))
  have splitM (i) (hi : i ∈ M) : i = v ∨ i ∈ A ∨ i ∈ B := by
    rw [hb]
    simp only [mem_sdiff, mem_insert]
    tauto
  refine ⟨by have := p.pos; omega, fun i => Nat.add_le_add (p.bound i) (q.bound i), ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [p.left i hi, q.left i (mem_union_right _ hi), zero_add]
  · intro i hi hi'
    have hiA : i ∉ A := fun e => hi (ha e)
    have hiB : i ∉ B := by rw [hb]; exact fun e => hi (mem_sdiff.mp e).1
    have hiL : i ∉ insert v A ∪ L := by simp [hi', hiA, (show i ≠ v by grind)]
    rw [p.right _ hiA hi', q.right _ hiB hiL]
  · intro i hi
    rcases splitM i hi with rfl|hiA|hiB
    · obtain ⟨j, hj, he⟩ := hl
      refine ⟨j, he, ?_⟩
      rw [p.left _ hj, q.left _ (mem_union_right _ hj), hvf, hvg]
      simpa using p.pos
    · obtain ⟨j, hj, hlt⟩ := p.lower i hiA
      have hj' : j ∈ insert v A ∪ L := by
        by_contra hn'
        have hjA : j ∉ A := fun e => hn' (mem_union_left _ (mem_insert_of_mem e))
        have hjL : j ∉ L := fun e => hn' (mem_union_right _ e)
        rw [p.right _ hjA hjL] at hlt
        exact (p.bound _).not_gt hlt
      exact ⟨j, hj, by rw [q.left _ hj', hg i hiA]; omega⟩
    obtain ⟨j, hj, hlt⟩ := q.lower i hiB
    exact ⟨j, hj, by rw [hf i hiB]; have := p.bound j; omega⟩
  · intro i hi
    rcases splitM i hi with rfl|hiA|hiB
    · obtain ⟨j, he, hj, hj'⟩ := hr
      have hjA : j ∉ A := fun e => hj (mem_insert_of_mem e)
      have hgj := q.positive (show j ∉ insert i A ∪ L by rw [mem_union]; tauto)
      exact ⟨j, he, by rw [hvf, hvg, p.right _ hjA hj']; omega⟩
    · obtain ⟨j, hj, hlt⟩ := p.upper i hiA
      exact ⟨j, hj, by rw [hg i hiA]; omega⟩
    obtain ⟨j, hj, hlt⟩ := q.upper i hiB
    have hj' : j ∉ insert v A ∪ L := by
      intro e
      rw [q.left _ e] at hlt
      omega
    have hjA : j ∉ A := fun e => hj' (mem_union_left _ (mem_insert_of_mem e))
    have hjL : j ∉ L := fun e => hj' (mem_union_right _ e)
    exact ⟨j, hj, by rw [hf i hiB, p.right _ hjA hjL]; omega⟩

theorem Window.order (h : Window d M L) : ∃ f t, Ranks d M L f t := by
  induction M using Finset.strongInductionOn generalizing L with
  | _ M ih =>
    rcases M.eq_empty_or_nonempty with rfl|hne
    · refine ⟨fun i => if i ∈ L then 0 else 1, 1, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        split <;> decide
      · intro i hi
        exact if_pos hi
      · exact fun _ _ hn => if_neg hn
      · simp
      · simp
    obtain ⟨v, hv, l, hl, hlm, hl'⟩ := h.left M (subset_refl _) hne
    have hvl : ∃ i ∈ L, d v i := ⟨l, (mem_union.mp hl').resolve_left hlm, hl⟩
    let closed (A : Finset ι) := ∀ i ∈ A, ∀ j, d i j → j ∈ insert v A ∪ L
    let pool := (M.erase v).powerset.filter closed
    have hpool : ∅ ∈ pool := by simp [pool, closed]
    obtain ⟨A, hA, hmax⟩ := exists_max_image pool card ⟨_, hpool⟩
    obtain ⟨hs, hc⟩ := mem_filter.mp hA
    have has := mem_powerset.mp hs
    have ha : A ⊆ M := has.trans (erase_subset _ _)
    have hn : v ∉ A := fun e => notMem_erase _ _ (has e)
    have ha' : A ⊂ M := ⟨ha, fun e => hn (e hv)⟩
    have hu : insert v A ⊆ M := insert_subset_iff.mpr ⟨hv, ha⟩
    have hvr : ∃ j, d v j ∧ j ∉ insert v A ∧ j ∉ L := by
      obtain ⟨i, hi, j, he, hj, hj'⟩ := h.right _ hu (insert_nonempty _ _)
      rcases mem_insert.mp hi with rfl|hi'
      · exact ⟨j, he, hj, hj'⟩
      exact ((mem_union.mp (hc i hi' j he)).elim hj hj').elim
    have wa : Window d A L := by
      refine ⟨Disjoint.mono_left ha h.disj, fun X hx => h.two X (hx.trans ha),
        fun X hx => h.right X (hx.trans ha), ?_⟩
      intro X hx hX
      obtain ⟨i, hi, j, he, hj, hjv⟩ := h.two X (hx.trans ha) hX v
      have hh := hc i (hx hi) j he
      refine ⟨i, hi, j, he, hj, ?_⟩
      simpa only [mem_union, mem_insert, hjv, false_or] using hh
    let B := M \ insert v A
    have hb : B ⊆ M := sdiff_subset
    have hb' : B ⊂ M := ⟨hb, fun e => (mem_sdiff.mp (e hv)).2 (mem_insert_self _ _)⟩
    have wb : Window d B (insert v A ∪ L) := by
      refine ⟨?_, fun X hx => h.two X (hx.trans hb), ?_, ?_⟩
      · apply disjoint_left.mpr
        intro i hi he
        exact (mem_union.mp he).elim (mem_sdiff.mp hi).2 (disjoint_left.mp h.disj (hb hi))
      · intro X hx hX
        by_contra hno
        have hsub : A ∪ X ⊆ M.erase v := by
          apply union_subset has
          intro i hi
          obtain ⟨him, hn'⟩ := mem_sdiff.mp (hx hi)
          exact mem_erase.mpr ⟨fun e => hn' (mem_insert.mpr (Or.inl e)), him⟩
        have hclosed : closed (A ∪ X) := by
          intro i hi j he
          have hinc : insert v A ∪ L ⊆ insert v (A ∪ X) ∪ L :=
            union_subset_union (insert_subset_insert v subset_union_left) (subset_refl _)
          rcases mem_union.mp hi with hi'|hi'
          · exact hinc (hc i hi' j he)
          by_cases hj : j ∈ X
          · exact mem_union_left _ (mem_insert_of_mem (mem_union_right _ hj))
          exact hinc (by_contra fun hn' => hno ⟨i, hi', j, he, hj, hn'⟩)
        have hle := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hsub, hclosed⟩)
        have heq : A = A ∪ X := eq_of_subset_of_card_le subset_union_left hle
        obtain ⟨i, hi⟩ := hX
        have hia : i ∈ A := heq.symm ▸ (mem_union_right A hi : i ∈ A ∪ X)
        exact (mem_sdiff.mp (hx hi)).2 (mem_insert_of_mem hia)
      intro X hx hX
      obtain ⟨i, hi, j, he, hj, hj'⟩ := h.left X (hx.trans hb) hX
      refine ⟨i, hi, j, he, hj, ?_⟩
      simp only [B, mem_union, mem_sdiff] at *
      tauto
    obtain ⟨f, s, hf⟩ := ih A ha' wa
    obtain ⟨g, t, hg⟩ := ih B hb' wb
    exact ⟨_, _, join h hv ha hn rfl hvl hvr hf hg⟩

theorem from_roots {r s : ι} (hr : r ∉ M)
    (hm : ∀ i, i ∈ M ∨ i = r ∨ i = s) (h : TwoExits d M) :
    ∃ f : ι → ℕ, ∀ i ∈ M, (∃ j, d i j ∧ f j < f i) ∧ (∃ k, d i k ∧ f i < f k) := by
  have hw : Window d M {r} := by
    refine ⟨by simp [hr], h, ?_, ?_⟩
    · intro X hx hX
      obtain ⟨i, hi, j, he, hj, hn⟩ := h X hx hX r
      exact ⟨i, hi, j, he, hj, by simpa using hn⟩
    intro X hx hX
    obtain ⟨i, hi, j, he, hj, hn⟩ := h X hx hX s
    refine ⟨i, hi, j, he, hj, ?_⟩
    rcases hm j with hj'|hj'|hj'
    · exact mem_union_left _ hj'
    · exact mem_union_right _ (mem_singleton.mpr hj')
    exact (hn hj').elim
  obtain ⟨f, t, hf⟩ := hw.order
  exact ⟨f, fun i hi => ⟨hf.lower i hi, hf.upper i hi⟩⟩

end Ordering

end Subcube
