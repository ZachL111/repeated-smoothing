import Init

/- Part of P11 Lemma 4. This file is independent of mathlib. -/
open Std Lean.Grind

namespace P11

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem rectangle_step {h s t d a z e : R}
    (hs : 0 ≤ s) (ht : s ≤ t) (hd : 0 ≤ d)
    (ha : s * d ≤ a) (hz : 0 ≤ z) (he : 0 ≤ e)
    (hmesh : h ≤ e * z) (hbad : h ≤ t * d) :
    h ≤ a + z * (t - s) + e * d := by
  have hts : 0 ≤ t - s := by grind
  by_cases hdz : d ≤ z
  · have h1 := OrderedRing.mul_le_mul_of_nonneg_right hdz hts
    have h2 := OrderedRing.mul_nonneg he hd
    grind
  · have hzd : z ≤ d := by grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hzd he
    have h2 := OrderedRing.mul_nonneg hs hd
    have h3 := OrderedRing.mul_nonneg hz hts
    grind

theorem both_fail {h d s a x y l r w k : R}
    (hh : 0 < h) (hs : 0 < s)
    (hk : 0 ≤ k) (hk1 : k ≤ 1) (ha : k ≤ a)
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (convex : 2 * w ≤ l + r)
    (inverse : s * (2 * k * w) = 1)
    (budget : (x+y)*h ≤ d) (hx : ¬x ≤ a*l) (hy : ¬y ≤ r) :
    h ≤ s * d := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right ha hl
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hk1 hr
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left convex hk
  have h4 : 2*k*w ≤ x+y := by grind
  have h5 := OrderedRing.mul_le_mul_of_nonneg_right h4 (Std.le_of_lt hh)
  have h6 : 2*k*w*h ≤ d := Std.le_trans h5 budget
  have h7 := OrderedRing.mul_le_mul_of_nonneg_left h6 (Std.le_of_lt hs)
  rw [← Semiring.mul_assoc, inverse, Semiring.one_mul] at h7
  exact h7

attribute [local instance] Semiring.natCast

/-- Estimate for a finite sequence. The primitive is needed only at two
    consecutive mesh points, so no differentiability hypothesis is used. -/
theorem rectangle_prefix {n : Nat} {h z e : R} {H s A : Nat → R}
    (hz : 0 ≤ z) (he : 0 ≤ e) (hmesh : h ≤ e * z)
    (hstep : ∀ i, i < n →
       0 ≤ s i ∧ s i ≤ s (i+1) ∧ 0 ≤ H (i+1) - H i ∧
       s i * (H (i+1) - H i) ≤ A (i+1) - A i ∧
       h ≤ s (i+1) * (H (i+1) - H i)) :
    (n : R) * h ≤ A n - A 0 + z * (s n - s 0) + e * (H n - H 0) := by
  induction n with
  | zero =>
    rw [Semiring.natCast_zero]
    grind
  | succ n ih =>
    have prev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    obtain ⟨hs, ht, hd, ha, hb⟩ := hstep n (Nat.lt_succ_self n)
    have one := rectangle_step hs ht hd ha hz he hmesh hb
    rw [Semiring.natCast_succ]
    grind

/-- A joint selector for the moment and the left or right output.
    Index i in this file corresponds to the positive moment p = i + 1. -/
theorem moment_choice {n : Nat} {h z e k : R}
    {H s A a x y l r w : Nat → R}
    (hh : 0 < h) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (hz : 0 ≤ z) (he : 0 ≤ e) (hmesh : h ≤ e * z)
    (hcost : A n - A 0 + z * (s n - s 0) + e * (H n - H 0) < (n : R) * h)
    (hg : ∀ i, i < n →
       0 < s i ∧ 0 < s (i+1) ∧
       k ≤ a i ∧ 0 ≤ l i ∧ 0 ≤ r i ∧
       2 * w i ≤ l i + r i ∧ s (i+1) * (2*k*w i) = 1 ∧
       (x i+y i)*h ≤ H (i+1) - H i)
    (hder : ∀ i, i < n → 0 < H (i+1) - H i →
       s i ≤ s (i+1) ∧ s i * (H (i+1) - H i) ≤ A (i+1) - A i) :
    ∃ i, i < n ∧ (x i ≤ a i * l i ∨ y i ≤ r i) := by
  apply Classical.byContradiction
  intro ha
  have hstep (i : Nat) (hi : i < n) :
       0 ≤ s i ∧ s i ≤ s (i+1) ∧ 0 ≤ H (i+1) - H i ∧
       s i * (H (i+1) - H i) ≤ A (i+1) - A i ∧
       h ≤ s (i+1) * (H (i+1) - H i) := by
    obtain ⟨hsi, hs, hc, hl, hr, cv, inv, bud⟩ := hg i hi
    have hx : ¬ x i ≤ a i * l i := fun h => ha ⟨i, hi, .inl h⟩
    have hy : ¬ y i ≤ r i := fun h => ha ⟨i, hi, .inr h⟩
    have hbad := both_fail hh hs hk hk1 hc hl hr cv inv bud hx hy
    have hd : 0 < H (i+1) - H i := by
      apply Classical.byContradiction
      intro hno
      have hn : H (i+1) - H i ≤ 0 := by grind
      have neg := OrderedRing.mul_le_mul_of_nonneg_left hn (Std.le_of_lt hs)
      rw [Semiring.mul_zero] at neg
      exact (Std.not_le_of_gt hh) (Std.le_trans hbad neg)
    obtain ⟨hm, hdif⟩ := hder i hi hd
    exact ⟨Std.le_of_lt hsi, hm, Std.le_of_lt hd, hdif, hbad⟩
  exact (Std.not_le_of_gt hcost) (rectangle_prefix hz he hmesh hstep)

end P11

#print axioms P11.rectangle_step
#print axioms P11.both_fail
#print axioms P11.rectangle_prefix
#print axioms P11.moment_choice
