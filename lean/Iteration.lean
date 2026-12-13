import Init

/- Final iteration in Section 6. No analysis or Bohr set theory is imported.
   The local increment and terminal counting inequality are hypotheses. -/
open Std Lean.Grind

namespace P11
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast

/-- Starting with a budget L, an increment costing g units of that
    budget may add at most U g to the rank and V to the log radius loss.
    If the next increment does not exist, a terminal bound is available.
    This checks the aggregate bound without assuming termination.
    The type S can include the entire set and its ambient host. -/
theorem density_iteration {S : Type}
    (remaining rank loss : S → R) (start : S)
    (L c U V D H A N : R) (n : Nat)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hh : 0 ≤ H)
    (hlen : L < (n : R) * c)
    (init : remaining start ≤ L ∧ rank start ≤ D ∧ loss start ≤ 0)
    (valid : ∀ s, 0 ≤ remaining s ∧ 0 ≤ rank s ∧ 0 ≤ loss s)
    (step : ∀ s, rank s ≤ D + U * L →
      N ≤ A + 2 * rank s * (H + loss s) ∨
      ∃ t, remaining t + c ≤ remaining s ∧
        rank t ≤ rank s + U * (remaining s - remaining t) ∧
        loss t ≤ loss s + V) :
    ∃ s, rank s ≤ D + U * L ∧ loss s ≤ (n : R) * V ∧
      N ≤ A + 2 * rank s * (H + loss s) ∧
      N ≤ A + 2 * (D + U * L) * (H + (n : R) * V) := by
  obtain ⟨hinit, hrank, hloss⟩ := init
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hinit hu
  have hlim {s : S} (hs : rank s + U * remaining s ≤ D + U * L) :
      rank s ≤ D + U * L := by
    have hmul := OrderedRing.mul_nonneg hu (valid s).1
    clear step; grind only
  have vmax (j : Nat) : 0 ≤ (j : R) * V := by
    induction j with
    | zero => rw [Semiring.natCast_zero]; clear step; grind only
    | succ j ih => rw [Semiring.natCast_succ]; clear step; grind only
  have keep (j : Nat) (s : S) (htime : remaining s < (j : R) * c)
      (hr : rank s + U * remaining s ≤ D + U * L) :
      ∃ z, rank z ≤ D + U * L ∧ loss z ≤ loss s + (j : R) * V ∧
        N ≤ A + 2 * rank z * (H + loss z) := by
    induction j generalizing s with
    | zero =>
      rw [Semiring.natCast_zero] at htime
      have hnonneg := (valid s).1
      clear step; grind only
    | succ j ih =>
      have hs := hlim hr
      rcases step s hs with h | ⟨t, ht, rt, lt⟩
      · refine ⟨s, hs, ?_, h⟩
        have h4 := vmax (j+1)
        clear step; grind only
      · rw [Semiring.natCast_succ] at htime ⊢
        have h1 : remaining t < (j : R) * c := by clear step; grind only
        have h2 : rank t + U * remaining t ≤ D + U * L := by clear step; grind only
        obtain ⟨z, rz, lz, hz⟩ := ih t h1 h2
        refine ⟨z, rz, ?_, hz⟩
        clear step; grind only
  have hr : rank start + U * remaining start ≤ D + U * L := by clear step; grind only
  have htime : remaining start < (n : R) * c := by clear step; grind only
  obtain ⟨z, rz, lz, hz⟩ := keep n start htime hr
  have ll : loss z ≤ (n : R) * V := by clear step; grind only
  refine ⟨z, rz, ll, hz, ?_⟩
  obtain ⟨_, hzr, hzl⟩ := valid z
  have hd : 0 ≤ 2 * (D + U * L) := by clear step; grind only
  have h1 : 2 * rank z ≤ 2 * (D + U * L) := by clear step; grind only
  have h2 : 0 ≤ H + loss z := by clear step; grind only
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right h1 h2
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left ll hd
  clear step; grind only

end P11

#print axioms P11.density_iteration
