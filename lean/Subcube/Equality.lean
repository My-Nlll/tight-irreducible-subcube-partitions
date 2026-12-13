import Subcube.Atoms

/-! # Sharpness of the uniform-usage bound at every nonsingular extremizer -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable [Fintype ι] {P : Finset (Cell ι)} {c : Cell ι} {i j : ι}

def offPowers (c : Cell ι) (P : Finset (Cell ι)) :=
  (active c P).filter fun i =>
    ¬ ∃ k : ℕ, volume (event P i) * 2^k = 2^Fintype.card ι

theorem off_sub : offPowers c P ⊆ active c P := filter_subset _ _

theorem Universal.side_event (hu : Universal c P i) (b : Bool)
    (hj : j ∈ sideVars c P i b) (hn : j ∉ sideVars c P i (!b)) :
    event P j = event (signCells P i b) j := by
  obtain ⟨hne, hc, _⟩ := mem_side.mp hj
  funext x
  apply propext
  constructor
  · rintro ⟨a, ha, he, hx⟩
    rcases hu.signs (b := b) ha with hm|hm
    · exact ⟨a, hm, he, hx⟩
    exact (hn (mem_side.mpr ⟨hne, hc, a, hm, he⟩)).elim
  exact fun ⟨a, ha, he, hx⟩ => ⟨a, sign_sub ha, he, hx⟩

theorem Universal.off_card (hu : Universal c P i) (h : Tiles c P)
    (hd : Disjoint (sideVars c P i false) (sideVars c P i true)) :
    #(offPowers c P) =
      #(offPowers (half c i false) (signCells P i false)) +
      #(offPowers (half c i true) (signCells P i true)) := by
  have hd' : Disjoint (offPowers (half c i false) (signCells P i false))
      (offPowers (half c i true) (signCells P i true)) := hd.mono off_sub off_sub
  rw [← card_union_of_disjoint hd']
  apply congrArg card
  ext j
  rw [mem_union]
  have hs (b) (hj : j ∈ sideVars c P i b) :
      j ∈ offPowers c P ↔ j ∈ offPowers (half c i b) (signCells P i b) := by
    have hn : j ∉ sideVars c P i (!b) := by
      cases b
      · exact disjoint_left.mp hd hj
      · exact disjoint_right.mp hd hj
    simp only [offPowers, mem_filter, side_sub hj, true_and, hu.side_event b hj hn]
    exact (and_iff_right hj).symm
  constructor
  · intro hj
    have ha := off_sub hj
    rw [hu.side_union h, mem_insert, mem_union] at ha
    rcases ha with rfl|hl|hr
    · have he := (mem_filter.mp hj).2
      rw [h.universal_event hu] at he
      exact (he ((rect_fits c).volume_eq (has_point c))).elim
    · exact Or.inl ((hs false hl).mp hj)
    · exact Or.inr ((hs true hr).mp hj)
  rintro (hl|hr)
  · exact (hs false (off_sub hl)).mpr hl
  · exact (hs true (off_sub hr)).mpr hr

theorem FiveTree.off_eq (ht : FiveTree c P) (h : Tiles c P) :
    #(offPowers c P) + 3 * (#(active c P) + 1) = 3 * #P := by
  induction ht with
  | @leaf c P ha =>
    have he : offPowers c P = active c P :=
      eq_of_subset_of_card_le off_sub
        (card_le_card (fun i hi => mem_filter.mpr ⟨hi, ha.not_dyadic h hi⟩))
    rw [he, ha.2.1, ha.2.2]
  | @fork c P i hu hd _ ih =>
    have h₀ := ih false (hu.sides h false)
    have h₁ := ih true (hu.sides h true)
    have h₂ := hu.sign_card
    have h₃ := hu.side_count h
    rw [disjoint_iff_inter_eq_empty.mp hd, card_empty] at h₃
    unfold sideVars at h₃
    rw [hu.off_card h hd]
    omega

theorem exceptional_eq (h : IsPartition P) (ht : Tight P) (hT : FiveTree free P) :
    #(exceptional h) = 3 * (#P - Fintype.card ι - 1) := by
  have he (i : ι) : event P i = h.Uses i := by
    funext x
    apply propext
    refine ⟨?_, fun hx => ⟨_, h.mem x, hx, h.fits x⟩⟩
    rintro ⟨a, ha, hi, hx⟩
    unfold IsPartition.Uses
    rwa [h.box_eq ha hx]
  have hs := hT.off_eq h.tiles
  simp only [offPowers, active_free ht, card_univ, he] at hs
  unfold exceptional
  omega

end Subcube
