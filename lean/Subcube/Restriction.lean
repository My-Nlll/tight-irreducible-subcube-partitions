import Subcube.Tiles
import Subcube.Lower

/-! # Restriction to the locally active coordinates -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable {P : Finset (Cell ι)} {c a : Cell ι} {i : ι}

def eraseBit (a : Cell ι) (i : ι) : Cell ι := fun j => if j = i then none else a j

theorem IsPartition.no_critical [Fintype ι] [Nontrivial ι] (h : IsPartition P)
    (ht : Tight P) (irr : Irreducible P) (ha : a ∈ critical P i) : False := by
  obtain ⟨hm, hn, hu⟩ := mem_critical.mp ha
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hn
  let d := eraseBit a i
  have hd : d i = none := by simp [d, eraseBit]
  have he (x : Word ι) (hx : x i = v) : h.Uses i x ↔ Fits d x := by
    constructor
    · intro hx'
      have eq : h.box x = a :=
        hu _ (h.mem _) (by rw [(h.fits x).value hx', hv, hx])
      intro j b hj
      by_cases hji : j = i
      · rw [hji, hd] at hj
        contradiction
      apply h.fits x j b
      rw [eq]
      simpa [d, eraseBit, hji] using hj
    intro hx'
    have hf : Fits a x := by
      intro j b hj
      by_cases hji : j = i
      · grind
      exact hx' j b (by simpa [d, eraseBit, hji] using hj)
    unfold Uses
    rw [h.box_eq hm hf]
    exact hn
  have hset : h.Uses i = Fits d := by
    funext x
    apply propext
    by_cases hx : x i = v
    · exact he x hx
    have hf : flip i x i = v := by
      rw [flip_self]
      cases ex : x i <;> cases v <;> grind
    rw [← h.uses_flip i x, he _ hf]
    exact ⟨fun hy => by simpa using hy.flip_of_free hd, fun hy => hy.flip_of_free hd⟩
  exact h.uses_not_rect ht irr i (hset.symm ▸ rect_fits d)

def restrictTo {α : Type} (S : Finset ι) (x : ι → α) : ↥S → α := fun i => x i.val

def fill {α : Type} (S : Finset ι) (base : ι → α) (x : ↥S → α) : ι → α :=
  fun i => if hi : i ∈ S then x ⟨i, hi⟩ else base i

@[simp] theorem restrict_fill {α : Type} {S : Finset ι} (base : ι → α) (x : ↥S → α) :
    restrictTo S (fill S base x) = x := by
  funext i
  simp [restrictTo, fill]

theorem fits_fill {S : Finset ι} (hs : ∀ i ∈ S, c i = none) (a : Cell ↥S) (x : Word ι) :
    Fits (fill S c a) x ↔ Fits c x ∧ Fits a (restrictTo S x) := by
  constructor
  · intro hx
    constructor
    · intro i b hi
      have hn : i ∉ S := fun e => by rw [hs _ e] at hi; contradiction
      exact hx _ _ (by simp [fill, hn, hi])
    intro i b hi
    exact hx i.val b (by simp [fill, hi])
  rintro ⟨hc, ha⟩ i b hi
  by_cases h : i ∈ S
  · exact ha ⟨i, h⟩ b (by simpa [fill, h] using hi)
  exact hc i b (by simpa [fill, h] using hi)

variable [Fintype ι]

/-- Forget ambient coordinates that do not vary among these cells. -/
def localized (c : Cell ι) (P : Finset (Cell ι)) : Finset (Cell ↥(active c P)) :=
  P.image (restrictTo (active c P))

namespace Tiles
variable (h : Tiles c P)
include h

theorem fill_local (ha : a ∈ P) :
    fill (active c P) c (restrictTo (active c P) a) = a := by
  funext i
  by_cases hi : i ∈ active c P
  · simp [fill, restrictTo, hi]
  simp [fill, hi, h.outside ha hi]

theorem local_inj : Set.InjOn (restrictTo (active c P)) (↑P : Set (Cell ι)) := by
  intro a ha b hb e
  exact (h.fill_local ha).symm.trans ((congrArg (fill (active c P) c) e).trans (h.fill_local hb))

theorem local_card : #(localized c P) = #P := card_image_of_injOn h.local_inj

theorem local_fits (ha : a ∈ P) (x : Word ι) :
    Fits a x ↔ Fits c x ∧ Fits (restrictTo (active c P) a) (restrictTo (active c P) x) := by
  have he := fits_fill (c := c) (S := active c P) (fun _ hi => (mem_active.mp hi).1)
    (restrictTo (active c P) a) x
  rwa [h.fill_local ha] at he

theorem local_part : IsPartition (localized c P) := by
  intro y
  obtain ⟨z, hz⟩ := has_point c
  let x := fill (active c P) z y
  have hx : Fits c x := by
    intro i b hi
    have hn : i ∉ active c P := fun e => by rw [(mem_active.mp e).1] at hi; contradiction
    simp [x, fill, hn, hz i b hi]
  have ex : restrictTo (active c P) x = y := restrict_fill _ _
  obtain ⟨a, ha, hf⟩ := (h.fits_iff x).mp hx
  have hr := ((h.local_fits ha x).mp hf).2
  rw [ex] at hr
  refine ⟨_, ⟨mem_image_of_mem _ ha, hr⟩, ?_⟩
  rintro b ⟨hb, hy⟩
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hb
  have hf' := (h.local_fits hd x).mpr ⟨hx, ex.symm ▸ hy⟩
  exact congrArg _ (h.uniq hd ha hf' hf)

omit h in
theorem local_tight : Tight (localized c P) := by
  intro i
  obtain ⟨_, a, ha, hn⟩ := mem_active.mp i.property
  exact ⟨_, mem_image_of_mem _ ha, hn⟩

theorem local_irr (irr : Irreducible P) : Irreducible (localized c P) := by
  intro R hs h2 hlt d he
  obtain ⟨Q, hq, rfl⟩ := subset_image_iff.mp hs
  have heq := card_image_of_injOn (h.local_inj.mono (show (↑Q : Set (Cell ι)) ⊆ ↑P from hq))
  rw [heq] at h2 hlt
  rw [h.local_card] at hlt
  apply irr Q hq h2 hlt (fill (active c P) c d)
  ext x
  change (∃ a ∈ Q, Fits a x) ↔ Fits (fill (active c P) c d) x
  rw [fits_fill (fun _ hi => (mem_active.mp hi).1)]
  have hd := Set.ext_iff.mp he (restrictTo (active c P) x)
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨hc, hf⟩ := (h.local_fits (hq ha) x).mp hx
    exact ⟨hc, hd.mp ⟨_, mem_image_of_mem _ ha, hf⟩⟩
  rintro ⟨hc, hx⟩
  obtain ⟨a, ha, hf⟩ := hd.mpr hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
  exact ⟨_, hb, (h.local_fits (hq hb) x).mpr ⟨hc, hf⟩⟩

theorem large_atom (irr : Irreducible P) (hs : 2 ≤ #(active c P)) :
    3 ≤ #(active c P) ∧ 2 * #(active c P) - 1 ≤ #P ∧ singular c P = ∅ := by
  let S := active c P
  have hS : 2 ≤ Fintype.card ↥S := by rw [Fintype.card_coe]; exact hs
  letI : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp hS
  obtain ⟨i⟩ := (inferInstance : Nonempty ↥S)
  obtain ⟨j, k, ho⟩ := h.local_part.has_option local_tight (h.local_irr irr) i
  have h3 : 3 ≤ Fintype.card ↥S := by
    rw [← triple_size ho.ne ho.swap.ne ho.1]
    exact card_le_univ _
  have hl := lower_bound h3 h.local_part local_tight (h.local_irr irr)
  rw [h.local_card, Fintype.card_coe] at hl
  rw [Fintype.card_coe] at h3
  refine ⟨h3, hl, eq_empty_of_forall_notMem fun a ha => ?_⟩
  obtain ⟨l, hl, ha'⟩ := mem_singular.mp ha
  obtain ⟨hm, hn, hu⟩ := mem_critical.mp ha'
  apply h.local_part.no_critical local_tight (h.local_irr irr)
    (a := restrictTo S a) (i := ⟨l, hl⟩)
  refine mem_critical.mpr ⟨mem_image_of_mem _ hm, hn, ?_⟩
  intro b hb he
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hb
  exact congrArg _ (hu d hd he)

end Tiles

end Subcube
