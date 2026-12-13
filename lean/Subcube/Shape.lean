import Subcube.Atoms

/-! # The shape of a three-dimensional leaf, up to coordinate symmetries -/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

variable [Fintype ι] {P : Finset (Cell ι)} {c a b : Cell ι} {i j k : ι}

theorem Tiles.conflict (h : Tiles c P) (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) :
    ∃ l ∈ active c P, a l ≠ none ∧ b l ≠ none ∧ a l ≠ b l := by
  by_contra! hn
  obtain ⟨x, hx⟩ := has_point a
  apply hne
  apply h.uniq ha hb _ (fits_complete b x)
  intro l v hl
  cases e : b l with
  | none => simp [complete, e, hx l v hl]
  | some u =>
    have he : a l = b l := by
      by_cases hact : l ∈ active c P
      · exact hn _ hact (by simp [hl]) (by simp [e])
      rw [h.outside ha hact, h.outside hb hact]
    simp [complete, e]
    grind

abbrev Trace := Option Bool × Option Bool × Option Bool

def trace3 (i j k : ι) (a : Cell ι) : Trace := (a i, a j, a k)

def modelFive (u v w : Bool) : Finset Trace :=
  {(none, some v, some (!w)), (some (!u), none, some w), (some u, some (!v), none),
    (some u, some v, some w), (some (!u), some (!v), some (!w))}

theorem modelFive_card (u v w : Bool) : #(modelFive u v w) = 5 := by simp [modelFive]

namespace AtomicFive

variable (ha : AtomicFive c P) (h : Tiles c P)
include ha h

private theorem opposite (hs : active c P = {i,j,k}) (hne : i ≠ j)
    (hg : a ∈ gaps P i) (hg' : b ∈ gaps P j) :
    ∃ t, a k = some (!t) ∧ b k = some t := by
  have hi : i ∈ active c P := by simp [hs]
  obtain ⟨ha', ha₀⟩ := mem_filter.mp hg
  obtain ⟨hb', hb₀⟩ := mem_filter.mp hg'
  have hab : a ≠ b := by
    have hj : j ∈ localSupport c a := by
      rw [(ha.edge h hi hg).1]
      simp [hs, hne.symm]
    have := (mem_support.mp hj).2
    grind
  obtain ⟨l, hl, hl₁, hl₂, he⟩ := h.conflict ha' hb' hab
  rw [hs] at hl
  simp only [mem_insert, mem_singleton] at hl
  have elk : l = k := by grind
  subst l
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hl₂
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hl₁
  refine ⟨t, ?_, ht⟩
  cases t <;> cases u <;> grind

/-- In suitable local coordinates the five cells are the two opposite
points and the three edges of the standard cyclic example. -/
theorem normal_form :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ active c P = {i,j,k} ∧
      ∃ u v w, P.image (trace3 i j k) = modelFive u v w := by
  obtain ⟨i, j, k, hij, hik, hjk, hs⟩ := card_eq_three.mp ha.2.1
  have hi : i ∈ active c P := by simp [hs]
  have hj : j ∈ active c P := by simp [hs]
  have hk : k ∈ active c P := by simp [hs]
  obtain ⟨a, ea⟩ := card_eq_one.mp (ha.counts h hi).1
  obtain ⟨b, eb⟩ := card_eq_one.mp (ha.counts h hj).1
  obtain ⟨d, ed⟩ := card_eq_one.mp (ha.counts h hk).1
  have ga : a ∈ gaps P i := ea.symm ▸ mem_singleton_self _
  have gb : b ∈ gaps P j := eb.symm ▸ mem_singleton_self _
  have gd : d ∈ gaps P k := ed.symm ▸ mem_singleton_self _
  obtain ⟨w, ak, bk⟩ := ha.opposite h hs hij ga gb
  have hs' : active c P = {j,k,i} := by rw [hs]; ext; simp; tauto
  have hs'' : active c P = {k,i,j} := by rw [hs]; ext; simp; tauto
  obtain ⟨u, bi, di⟩ := ha.opposite h hs' hjk gb gd
  obtain ⟨v, dj, aj⟩ := ha.opposite h hs'' hik.symm gd ga
  obtain ⟨ma, ai⟩ := mem_filter.mp ga
  obtain ⟨mb, bj⟩ := mem_filter.mp gb
  obtain ⟨md, dk⟩ := mem_filter.mp gd
  let T := P.image (trace3 i j k)
  have point (r s t : Bool) (he : (r = u ∧ s = v ∧ t = w) ∨
      (r = !u ∧ s = !v ∧ t = !w)) : (some r, some s, some t) ∈ T := by
    let x := complete c (fun l => if l = i then r else if l = j then s else t)
    have xi : x i = r := by simp [x, complete, (mem_active.mp hi).1]
    have xj : x j = s := by simp [x, complete, (mem_active.mp hj).1, hij.symm]
    have xk : x k = t := by simp [x, complete, (mem_active.mp hk).1, hik.symm, hjk.symm]
    obtain ⟨f, mf, hf⟩ := (h.fits_iff x).mp (fits_complete _ _)
    have ni : f i ≠ none := by
      intro hn
      have e : f ∈ gaps P i := mem_filter.mpr ⟨mf, hn⟩
      rw [ea, mem_singleton] at e
      rw [e] at hf
      have hj' := hf j _ aj
      have hk' := hf k _ ak
      grind
    have nj : f j ≠ none := by
      intro hn
      have e : f ∈ gaps P j := mem_filter.mpr ⟨mf, hn⟩
      rw [eb, mem_singleton] at e
      rw [e] at hf
      have hi' := hf i _ bi
      have hk' := hf k _ bk
      grind
    have nk : f k ≠ none := by
      intro hn
      have e : f ∈ gaps P k := mem_filter.mpr ⟨mf, hn⟩
      rw [ed, mem_singleton] at e
      rw [e] at hf
      have hi' := hf i _ di
      have hj' := hf j _ dj
      grind
    exact mem_image.mpr ⟨f, mf, by
      simp [trace3, hf.value ni, hf.value nj, hf.value nk, xi, xj, xk]⟩
  refine ⟨i, j, k, hij, hik, hjk, hs, u, v, w, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simp only [modelFive, insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_image.mpr ⟨a, ma, by simp [trace3, ai, aj, ak]⟩,
      mem_image.mpr ⟨b, mb, by simp [trace3, bi, bj, bk]⟩,
      mem_image.mpr ⟨d, md, by simp [trace3, di, dj, dk]⟩,
      point u v w (by simp), point (!u) (!v) (!w) (by simp)⟩
  rw [modelFive_card, ← ha.2.2]
  exact card_image_le

end AtomicFive

end Subcube
