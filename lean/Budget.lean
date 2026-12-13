import Init
open Std Lean.Grind
namespace P11
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Logarithmic normalization after replacing β by β/D².
    A is the moment deficit, U is log H, c is log 4,
    and vXraw still uses the original β. -/
theorem switch_budget {a v b U c w p A Δ vXraw vY : R}
    (hw : 2*c ≤ w) (hp : 0 ≤ p)
    (shell : v-w ≤ 2*b-U)
    (cross : 2*(b-Δ-c) ≤ vXraw+vY) :
    let d := U-b
    let aX := U-2*d
    let vX := vXraw-2*d
    let t := a-v
    let tX := aX-vX
    let tY := a-vY
    let mX := c+A+p*(a-b)
    let mY := c+A+p*(U-b)
    v-w ≤ aX ∧
    2*aX-2*Δ-2*c ≤ vX+vY ∧
    tX+tY ≤ t+2*Δ+2*w ∧
    mX+mY ≤ 2*(c+A)+p*(t+w) := by
  have hcost := OrderedRing.mul_le_mul_of_nonneg_left shell hp
  dsimp
  grind

/-- The first geometric descent chooses an actual gap and energy. -/
theorem coarse_gap {v t w δ ct aX tX tY a : R}
    (h : tX+tY ≤ t+2*δ+2*w)
    (hδ : 2*δ ≤ ct) (hw : w ≤ ct)
    (hv : aX ≥ v-w) (ha : a=t+v) (hc : 0 ≤ ct) :
    (tY ≤ t-ct ∧ v ≤ a-tY) ∨
    (tX ≤ 4*ct ∧ v-5*ct ≤ aX-tX) := by
  grind

/-- The weak-shell transition in §5.2. D here is log D, dv = dᵢ b.
    The scale uses β/D, as distinct from β/D² above. -/
theorem weak_gap {dv b w D v vX vY z loss retained : R}
    (hcross : 2*dv - loss ≤ vX+vY+D)
    (hD : D ≤ b-v+w)
    (hv : 0 ≤ v) (hw : w+loss ≤ z*b) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (hc : vX ≤ b) (hY : vY ≤ z*b)
    (hretain : (1-z)*vX ≤ retained) :
    2*dv-b-z*b ≤ vX+vY ∧
    2*dv-b-2*z*b ≤ vX ∧
    2*dv-b-4*z*b ≤ retained := by
  have hdec := OrderedRing.mul_le_mul_of_nonneg_left hc hz
  have hsign := OrderedRing.mul_nonneg hz hb
  grind

end P11
#print axioms P11.switch_budget
#print axioms P11.coarse_gap
#print axioms P11.weak_gap
