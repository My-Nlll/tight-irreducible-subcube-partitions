import Subcube.Moments
import Subcube.Capacity

/-! # Certificates for non-vanishing

For a forbidden assignment, specialize the biases to force every bit
of its support except j and k. Each of the two individual agreements is
possible among cells using i, but simultaneous agreement is impossible.
This gives a nonzero determinant by a two-by-two calculation.
-/

open Finset
open scoped Classical

noncomputable section
namespace Subcube

variable {ι : Type}

private def pin (a : Word ι) (L : Finset ι) : Bias ι :=
  fun i => if i ∈ L then spin (a i) else 0

private theorem spin_sq (b : Bool) : spin b * spin b = 1 := by
  cases b <;> norm_num [spin]

private theorem opp (a b : Bool) (he : a ≠ b) : 1 + spin a * spin b = 0 := by
  cases a <;> cases b <;> first | contradiction | norm_num [spin]

private theorem sign_nonneg (a b : Bool) : 0 ≤ 1 + spin a * spin b := by
  cases a <;> cases b <;> norm_num [spin]

variable [Fintype ι]

private theorem pin_nonneg (a x : Word ι) (L : Finset ι) : 0 ≤ wt (pin a L) x := by
  apply prod_nonneg
  intro j _
  unfold pin
  split
  · apply sign_nonneg
  · simp

private theorem pin_pos {a x : Word ι} {L : Finset ι} (he : ∀ j ∈ L, x j = a j) :
    0 < wt (pin a L) x := by
  apply prod_pos
  intro j _
  unfold pin
  split
  · rename_i hj
    rw [he j hj, spin_sq]
    norm_num
  · simp

private theorem pin_match {a x : Word ι} {L : Finset ι} (hw : wt (pin a L) x ≠ 0)
    (j : ι) (hj : j ∈ L) : x j = a j := by
  by_contra hn
  apply hw
  apply prod_eq_zero (mem_univ j)
  simpa only [pin, if_pos hj] using opp _ _ hn

theorem mass_ne_zero : mean (0 : Bias ι) 1 ≠ 0 := by
  apply ne_of_gt
  apply sum_pos'
  · intro x _
    simp [wt]
  · exact ⟨fun _ => false, mem_univ _, by simp [wt]⟩

namespace IsPartition
variable {P : Finset (Cell ι)} (h : IsPartition P)

theorem variance_ne_zero (ht : Tight P) (i : ι) : h.variance 0 i ≠ 0 := by
  obtain ⟨x, hx⟩ := h.used ht i
  apply ne_of_gt
  apply sum_pos'
  · intro y _
    simp only [wt, Pi.zero_apply, mul_zero, add_zero, prod_const_one, one_mul, Pi.mul_apply]
    exact mul_self_nonneg _
  · exact ⟨x, mem_univ _, by simp [wt, X, hx, Z, spin_sq]⟩

private theorem single_pos {a : Word ι} {L : Finset ι} {i j : ι}
    (hi : i ∉ L) (hj : j ∉ L) (hr : Realizes (h.Uses i) a (insert j L)) :
    0 < h.variance (pin a L) i + spin (a j) * h.third (pin a L) i j := by
  let p := pin a L
  have hpi : p i = 0 := if_neg hi
  have hpj : p j = 0 := if_neg hj
  let q := h.X p i
  let r := h.X p j
  have he : h.variance p i + spin (a j) * h.third p i j =
      ∑ x, wt p x * (q x * q x) * (1 + spin (a j) * r x) := by
    unfold variance third mean
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    dsimp only [q, r, Pi.mul_apply]
    ring
  rw [he]
  apply sum_pos'
  · intro y _
    apply mul_nonneg (mul_nonneg (pin_nonneg _ _ _) (mul_self_nonneg _))
    by_cases hy : h.Uses j y
    · simpa [r, X, hy, Z, hpj] using sign_nonneg (a j) (y j)
    simp [r, X, hy]
  obtain ⟨x, hx, ha⟩ := hr
  have hw : 0 < wt p x := pin_pos (fun k hk => ha k (mem_insert_of_mem hk))
  have hq : q x * q x = 1 := by simp [q, X, hx, Z, hpi, spin_sq]
  have hj' := ha j (mem_insert_self _ _)
  refine ⟨x, mem_univ _, mul_pos (mul_pos hw (by rw [hq]; norm_num)) ?_⟩
  by_cases hy : h.Uses j x
  · simp [r, X, hy, Z, hpj, hj', spin_sq]
  simp [r, X, hy]

omit [Fintype ι] in
private theorem agree_complete {a x : Word ι} {j : ι}
    (he : h.Uses j x → a j = x j) : complete (h.box x) a j = a j := by
  by_cases hu : h.Uses j x
  · simp [complete, (h.fits x).value hu, he hu]
  simp [complete, not_not.mp hu]

omit [Fintype ι] in
private theorem agree_side {a x : Word ι} {j : ι} {p : Bias ι}
    (hp : p j = 0) (he : 1 + spin (a j) * h.X p j x ≠ 0) :
    complete (h.box x) a j = a j := by
  apply h.agree_complete
  intro hx
  by_contra hn
  exact he (by simpa [X, hx, Z, hp] using opp _ _ hn)

private theorem joint_zero {a : Word ι} {F : Finset ι} {i j k : ι}
    (hf : Obstruction (h.Uses i) a F) (x : Word ι) :
    let p := pin a (F \ {j,k})
    wt p x * (h.X p i x * h.X p i x) *
      (1 + spin (a j) * h.X p j x) * (1 + spin (a k) * h.X p k x) = 0 := by
  intro p
  by_cases hw : wt p x = 0
  · simp [hw]
  by_cases hi : h.Uses i x
  swap
  · simp [X, hi]
  by_cases hj : 1 + spin (a j) * h.X p j x = 0
  · simp [hj]
  by_cases hk : 1 + spin (a k) * h.X p k x = 0
  · simp [hk]
  exfalso
  apply hf.forbidden
  let y := complete (h.box x) a
  have ey : h.box y = h.box x := h.same (fits_complete _ _)
  refine ⟨y, h.uses_sat i _ _ ey.symm hi, fun l hl => ?_⟩
  by_cases hlj : l = j
  · subst l
    exact h.agree_side (by simp [p, pin]) hj
  by_cases hlk : l = k
  · subst l
    exact h.agree_side (by simp [p, pin]) hk
  have hl' : l ∈ F \ {j,k} := by simp [hl, hlj, hlk]
  exact h.agree_complete (fun _ => (pin_match hw l hl').symm)

private theorem joint_relation {a : Word ι} {F : Finset ι} {i : ι}
    (hf : Obstruction (h.Uses i) a F) (j k : ι) :
    let p := pin a (F \ {j,k})
    h.variance p i + spin (a j) * h.third p i j + spin (a k) * h.third p i k +
      spin (a j) * spin (a k) * h.fourth p i j k = 0 := by
  intro p
  unfold variance third fourth mean
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_eq_zero
  intro x _
  dsimp only [Pi.mul_apply]
  calc
    _ = wt p x * (h.X p i x * h.X p i x) *
        (1 + spin (a j) * h.X p j x) * (1 + spin (a k) * h.X p k x) := by ring
    _ = 0 := h.joint_zero hf x

theorem delta_witness {i j k : ι} (ho : h.Allowed i j k) :
    ∃ p, h.delta p i j k ≠ 0 := by
  obtain ⟨hjk, a, F, hf, hj, hk⟩ := ho
  let L := F \ {j,k}
  let p := pin a L
  have hi : i ∉ L := fun m => h.avoids hf (mem_sdiff.mp m).1
  have hj' : j ∉ L := by simp [L]
  have hk' : k ∉ L := by simp [L]
  have ej : insert j L = F.erase k := by
    ext l
    simp only [L, mem_insert, mem_sdiff, mem_singleton, mem_erase]
    grind
  have ek : insert k L = F.erase j := by
    ext l
    simp only [L, mem_insert, mem_sdiff, mem_singleton, mem_erase]
    grind
  have pj := h.single_pos (i := i) (a := a) hi hj' (by rw [ej]; exact hf.minimal k hk)
  have pk := h.single_pos (i := i) (a := a) hi hk' (by rw [ek]; exact hf.minimal j hj)
  have rel : h.variance p i + spin (a j) * h.third p i j + spin (a k) * h.third p i k +
      spin (a j) * spin (a k) * h.fourth p i j k = 0 := h.joint_relation hf j k
  refine ⟨p, fun hn => (mul_pos pj pk).ne' ?_⟩
  calc
    _ = h.variance p i * (h.variance p i + spin (a j) * h.third p i j +
        spin (a k) * h.third p i k + spin (a j) * spin (a k) * h.fourth p i j k) -
        spin (a j) * spin (a k) * h.delta p i j k := by
          unfold delta
          dsimp [p]
          ring
    _ = 0 := by rw [rel, hn]; ring

end IsPartition

end Subcube
