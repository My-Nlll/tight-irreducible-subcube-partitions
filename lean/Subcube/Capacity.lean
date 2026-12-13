import Subcube.Gluing
import Subcube.Representatives

/-! # The rank condition for the allowed triples -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

namespace IsPartition

variable {P : Finset (Cell ι)} (h : IsPartition P)

/-- The two successors occur in one minimal forbidden assignment. -/
def Allowed (i j k : ι) : Prop :=
  j ≠ k ∧ ∃ a F, Obstruction (h.Uses i) a F ∧ j ∈ F ∧ k ∈ F

def OptionAt (e : Triple ι) : Prop := h.Allowed e.1 e.2.1 e.2.2

variable {h} {i j k : ι}

theorem Allowed.swap (ho : h.Allowed i j k) : h.Allowed i k j := by
  obtain ⟨hne, a, F, hf, hj, hk⟩ := ho
  exact ⟨hne.symm, a, F, hf, hk, hj⟩

theorem Allowed.ne (ho : h.Allowed i j k) : i ≠ j := by
  obtain ⟨_, a, F, hf, hj, _⟩ := ho
  exact fun e => h.avoids hf (e.symm ▸ hj)

theorem Allowed.dependent (ho : h.Allowed i j k) : Depends (h.Uses i) j := by
  obtain ⟨_, a, F, hf, hj, _⟩ := ho
  exact hf.depends hj

theorem valid (h : IsPartition P) (e : Triple ι) (he : h.OptionAt e) :
    #(vertices e) = 3 :=
  triple_size (Allowed.ne he) (Allowed.ne (Allowed.swap he)) he.1

def owners (h : IsPartition P) (X U : Finset ι) : Finset ι :=
  X.filter fun i => i ∈ U ∧ ∃ j ∈ U, ∃ k ∈ U, h.Allowed i j k

variable {X U : Finset ι} {B : Finset (Triple ι)}

theorem mem_owners : i ∈ h.owners X U ↔
    i ∈ X ∧ i ∈ U ∧ ∃ j ∈ U, ∃ k ∈ U, h.Allowed i j k := mem_filter

variable [Fintype ι]

theorem has_option (h : IsPartition P) [Nontrivial ι] (ht : Tight P)
    (irr : Irreducible P) (i : ι) : ∃ j k, h.Allowed i j k := by
  obtain ⟨a, F, hf, hF⟩ := obstruction_of_nonrect
    (h.uses_not_rect ht irr i) (h.used ht i)
  obtain ⟨j, hj, k, hk, hn⟩ := one_lt_card.mp hF
  exact ⟨j, k, hn, a, F, hf, hj, hk⟩

private theorem option_block (hc : Selection.Covers h.OptionAt B X)
    (hi : i ∈ X) (ha : h.Allowed i j k) :
    ∃ V ∈ blocks B, i ∈ V ∧ j ∈ V ∧ k ∈ V := by
  obtain ⟨V, hv, hsub⟩ := (hc (i,j,k) hi ha).block
  exact ⟨V, hv, vertices_sub.mp hsub⟩

private theorem block_factors (hb : Sparse B) (hc : Selection.Covers h.OptionAt B X)
    (hu : U ∈ blocks B) (hi : i ∈ h.owners X U) : Factors U (h.Uses i) := by
  obtain ⟨hix, hiu, _⟩ := mem_owners.mp hi
  apply factors_of_no_cross
  intro a F hf j hj hju k hk
  by_cases he : j = k
  · exact he ▸ hju
  have ho : h.Allowed i j k := ⟨he, a, F, hf, hj, hk⟩
  obtain ⟨V, hv, hiv, hjv, hkv⟩ := option_block hc hix ho
  rw [hb.block_pair hu hv ho.ne hiu hju hiv hjv]
  exact hkv

private theorem shared_rect (ht : Tight P) (hb : Sparse B)
    (hc : Selection.Covers h.OptionAt B X) (hu : U ∈ blocks B)
    {l : ι} (hi : i ∈ h.owners X U) (hl : l ∈ h.owners X U) (hne : i ≠ l)
    (he : Proj U (h.Uses i) = Proj U (h.Uses l)) :
    Rect (Proj U (h.Uses i)) := by
  obtain ⟨hix, hiu, _⟩ := mem_owners.mp hi
  obtain ⟨hlx, hlu, _⟩ := mem_owners.mp hl
  obtain ⟨x, hx⟩ := h.used ht i
  by_contra hn
  obtain ⟨a, F, hf, hF⟩ := obstruction_of_nonrect hn ⟨_, proj_of U hx⟩
  obtain ⟨j, hj, k, hk, hjk⟩ := one_lt_card.mp hF
  have hf' : Obstruction (Proj U (h.Uses l)) a F := he ▸ hf
  obtain ⟨V, hv, hiv, hjv, hkv⟩ :=
    option_block hc hix (show h.Allowed i j k from ⟨hjk, a, F, hf.lift, hj, hk⟩)
  obtain ⟨W, hw, hlw, hjw, hkw⟩ :=
    option_block hc hlx (show h.Allowed l j k from ⟨hjk, a, F, hf'.lift, hj, hk⟩)
  have ev := hb.block_pair hv hw hjk hjv hkv hjw hkw
  subst W
  have eu := hb.block_pair hu hv hne hiu hlu hiv hlw
  exact hf.outside hj (eu.symm ▸ hjv)

private theorem maximal_projection (h : IsPartition P) (U : Finset ι)
    {T : Finset ι} (ht : T.Nonempty) :
    ∃ i ∈ T, ∀ l ∈ T, (∀ x, Proj U (h.Uses i) x → Proj U (h.Uses l) x) →
      Proj U (h.Uses l) = Proj U (h.Uses i) := by
  let s (i : ι) := univ.filter (Proj U (h.Uses i))
  obtain ⟨i, hi, hm⟩ := exists_max_image T (fun j => #(s j)) ht
  refine ⟨i, hi, fun l hl hle => ?_⟩
  have hs : s i ⊆ s l :=
    fun x hx => mem_filter.mpr ⟨mem_univ _, hle x (mem_filter.mp hx).2⟩
  have he := eq_of_subset_of_card_le hs (hm l hl)
  funext x
  apply propext
  have he' : x ∈ s l ↔ x ∈ s i := by rw [he]
  simpa [s] using he'

/-- Each maximal block can be charged by at most its capacity many marks,
even if a mark has options in several different blocks. -/
theorem capacity (ht : Tight P) (irr : Irreducible P)
    {r s : ι} (hrs : r ≠ s) (hr : r ∉ X) (hs : s ∉ X)
    (hb : Sparse B) (hc : Selection.Covers h.OptionAt B X) (hu : U ∈ blocks B) :
    #(h.owners X U) + 2 ≤ #U := by
  let T := h.owners X U
  have hTU : T ⊆ U := fun _ hi => (mem_owners.mp hi).2.1
  have hTX : T ⊆ X := filter_subset _ _
  have hsize := (mem_blocks.mp hu).1.1
  by_contra! hlt
  let A := U \ T
  have ha : #A ≤ 1 := by
    dsimp [A]
    rw [card_sdiff_of_subset hTU]
    change #U < #T + 2 at hlt
    omega
  have hau : A ⊆ U := sdiff_subset
  have hw : ∃ w, w ∉ U := by
    by_contra! hall
    have hr' : r ∈ A := mem_sdiff.mpr ⟨hall r, fun e => hr (hTX e)⟩
    have hs' : s ∈ A := mem_sdiff.mpr ⟨hall s, fun e => hs (hTX e)⟩
    exact hrs (card_le_one.mp ha _ hr' _ hs')
  obtain ⟨w, hw⟩ := hw
  have hne : T.Nonempty := card_pos.mp (by change #U < #T + 2 at hlt; omega)
  obtain ⟨i, hi, hmax⟩ := h.maximal_projection U hne
  let C := Proj U (h.Uses i)
  let S := T.filter fun j => Proj U (h.Uses j) = C
  have hiS : i ∈ S := mem_filter.mpr ⟨hi, rfl⟩
  have hST : S ⊆ T := filter_subset _ _
  have hp : ∀ l ∈ S, Proj U (h.Uses l) = C := fun _ hl => (mem_filter.mp hl).2
  have hf : ∀ l ∈ S, Factors U (h.Uses l) :=
    fun _ hl => block_factors hb hc hu (hST hl)
  have hd (l) (hl : l ∈ S) (j) (hj : j ∈ T) (hdep : Depends (h.Uses l) j) : j ∈ S := by
    refine mem_filter.mpr ⟨hj, hmax j hj (fun x hx => ?_)⟩
    apply h.proj_imp (hf l hl) (hTU hj) hdep
    rw [hp l hl]
    exact hx
  have hl : ∃ l ∈ S, i ≠ l := by
    obtain ⟨_, _, j, hj, k, hk, ho⟩ := mem_owners.mp hi
    by_cases hj' : j ∈ T
    · exact ⟨j, hd i hiS j hj' ho.dependent, ho.ne⟩
    by_cases hk' : k ∈ T
    · exact ⟨k, hd i hiS k hk' ho.swap.dependent, ho.swap.ne⟩
    exact (ho.1 (card_le_one.mp ha j (mem_sdiff.mpr ⟨hj, hj'⟩)
      k (mem_sdiff.mpr ⟨hk, hk'⟩))).elim
  obtain ⟨l, hlS, hil⟩ := hl
  have hrect : Rect C := shared_rect ht hb hc hu hi (hST hlS) hil (hp l hlS).symm
  apply h.no_gluing ht irr hw ⟨_, hiS⟩ (hST.trans hTU) hau ha hrect hp hf
  intro v hv j hj hd'
  by_cases hj' : j ∈ T
  · exact Or.inl (hd v hv j hj' hd')
  exact Or.inr (mem_sdiff.mpr ⟨hj, hj'⟩)

theorem options_enough (h : IsPartition P) [Nontrivial ι]
    (ht : Tight P) (irr : Irreducible P)
    {r s : ι} {M : Finset ι} (hrs : r ≠ s) (hr : r ∉ M) (hs : s ∉ M) :
    Selection.Enough h.OptionAt ∅ M := by
  intro X hx B hb _ hc
  rw [card_empty, zero_add]
  apply hb.count (h.owners X)
  · intro i hi
    obtain ⟨j, k, ho⟩ := h.has_option ht irr i
    obtain ⟨U, hu, hiu, hju, hku⟩ := option_block hc hi ho
    exact ⟨U, hu, mem_owners.mpr ⟨hi, hiu, j, hju, k, hku, ho⟩⟩
  exact fun _ hu => capacity ht irr hrs (fun e => hr (hx e)) (fun e => hs (hx e)) hb hc hu

end IsPartition

end Subcube
