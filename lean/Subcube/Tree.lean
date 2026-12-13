import Subcube.Split

/-! # Equality in the nonsingular bound

A binary tree uses distinct coordinates at all its branch points and in
the three-dimensional five-cell partitions at its leaves. The recursive
definition enforces this by disjointness at each fork.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable [Fintype ι] {P : Finset (Cell ι)} {c : Cell ι}

inductive FiveTree : Cell ι → Finset (Cell ι) → Prop where
  | leaf {c : Cell ι} {P : Finset (Cell ι)} (h : AtomicFive c P) : FiveTree c P
  | fork {c : Cell ι} {P : Finset (Cell ι)} {i : ι} (hu : Universal c P i)
      (hd : Disjoint (sideVars c P i false) (sideVars c P i true))
      (sub : ∀ b, FiveTree (half c i b) (signCells P i b)) : FiveTree c P

theorem FiveTree.numbers (ht : FiveTree c P) (h : Tiles c P) :
    1 < #P ∧ Nonsingular c P ∧ 5 * (#(active c P) + 1) = 4 * #P := by
  induction ht with
  | leaf ha =>
    obtain ⟨hir, hc, hp⟩ := ha
    have hu := (h.large_atom hir (by omega)).2.2
    exact ⟨by omega, h.nonsingular hu, by omega⟩
  | @fork c P i hu hd _ ih =>
    have hb (b) := ih b (hu.sides h b)
    refine ⟨?_, hu.parent_nonsingular h (fun b => (hb b).2.1) (fun b => (hb b).1), ?_⟩
    · exact (hb false).1.trans_le (card_le_card sign_sub)
    have h₀ := (hb false).2.2
    have h₁ := (hb true).2.2
    have h₂ := hu.sign_card
    have h₃ := hu.side_count h
    rw [disjoint_iff_inter_eq_empty.mp hd, card_empty] at h₃
    unfold sideVars at h₃
    omega

theorem Tiles.tree_of_equality (h : Tiles c P) (hp : 1 < #P) (hs : Nonsingular c P)
    (he : 5 * (#(active c P) + 1) = 4 * #P) : FiveTree c P := by
  induction ht : #P using Nat.strong_induction_on generalizing c P with
  | h t ih =>
    obtain ⟨_, _, hbound⟩ := h.estimates hp
    have he' := hbound.equality (by rw [hs.empty, card_empty, add_zero]; exact he)
    rcases he' with ⟨i, hi⟩|⟨ha, _⟩
    · obtain ⟨hd, hchild⟩ := hi.split_equality h hs he
      apply FiveTree.fork hi hd
      intro b
      obtain ⟨hn, hl, hns, heq⟩ := hchild b
      exact ih _ (hl.trans_eq ht) (hi.sides h b) hn hns heq rfl
    exact .leaf ha

theorem Tiles.extremal_iff (h : Tiles c P) :
    FiveTree c P ↔ Nonsingular c P ∧ 5 * (#(active c P) + 1) = 4 * #P := by
  refine ⟨fun ht => (ht.numbers h).2, fun ⟨hs, he⟩ => h.tree_of_equality (by omega) hs he⟩

/-- A recursive equality characterization for the full cube. -/
theorem nonsingular_extremal_iff (h : IsPartition P) (ht : Tight P) :
    FiveTree free P ↔
      (∀ i : ι, ∀ b, 2 ≤ #(P.filter fun a => a i = some b)) ∧
      5 * (Fintype.card ι + 1) = 4 * #P := by
  rw [h.tiles.extremal_iff]
  simp [Nonsingular, active_free ht, signCells]

end Subcube
