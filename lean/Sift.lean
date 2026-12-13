import Init

/- P11, Lemma 3. All measures may be restricted to positive supports. -/
open Std Lean.Grind
namespace P11
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The expectation properties needed for the selection step. -/
structure Average (α R : Type) [CommRing R] [LE R] where
  ev : (α → R) → R
  constant : ∀ c, ev (fun _ => c) = c
  add : ∀ f g, ev (fun a => f a + g a) = ev f + ev g
  scale : ∀ c f, ev (fun a => c * f a) = c * ev f
  mono : ∀ {f g}, (∀ a, f a ≤ g a) → ev f ≤ ev g

theorem reciprocal_tangent {x y : R} (hy : 0 ≤ y) (hxy : x*y = 1) :
    8 ≤ 16*x+y := by
  have hs := OrderedRing.mul_nonneg hy (OrderedRing.sq_nonneg (a := 4*x-1))
  have heq : y*(4*x-1)^2 = 16*x*(x*y) - 8*(x*y) + y := by
    rw [Semiring.pow_two]
    grind
  rw [heq, hxy] at hs
  grind

theorem average_tangent {α : Type} (P : Average α R)
    (x y : α → R) (hy : ∀ a, 0 ≤ y a) (hxy : ∀ a, x a * y a = 1) :
    8 ≤ 16*P.ev x+P.ev y := by
  have he := P.mono (f := fun _ => 8) (g := fun a => 16*x a+y a)
    (fun a => reciprocal_tangent (hy a) (hxy a))
  rw [P.constant, P.add (fun a => 16*x a) y, P.scale 16 x] at he
  exact he

/-- The two reciprocal mass tests and the pair test are simultaneous.
    The expected values are normalized by their respective upper bounds. -/
theorem select_sift {T : Type} {A : T → Type}
    (P : Average T R) (Q : ∀ t : T, Average (A t) R)
    (u v : T → R) (x y : ∀ t : T, A t → R)
    (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t)
    (hy : ∀ t a, 0 ≤ y t a) (hxy : ∀ t a, x t a * y t a = 1)
    (eu : P.ev u ≤ 1) (ev : P.ev v ≤ 1)
    (ey : P.ev (fun t => (Q t).ev (y t)) ≤ 1) :
    ∃ t, u t ≤ 4 ∧ v t ≤ 4 ∧ 1 ≤ 4*(Q t).ev (x t) := by
  apply Classical.byContradiction
  intro hno
  have hp (t : T) : 4 ≤ u t + v t + (Q t).ev (y t) := by
    have h0 := (Q t).mono (f := fun _ => 0) (g := y t) (hy t)
    rw [(Q t).constant] at h0
    have ht := average_tangent (Q t) (x t) (y t) (hy t) (hxy t)
    have hn : ¬(u t ≤ 4 ∧ v t ≤ 4 ∧ 1 ≤ 4*(Q t).ev (x t)) :=
      fun h => hno ⟨t,h⟩
    have h1 := hu t
    have h2 := hv t
    grind
  have h3 := P.mono (f := fun _ => 4)
    (g := fun t => u t + v t + (Q t).ev (y t)) hp
  rw [P.constant, P.add (fun t => u t + v t) (fun t => (Q t).ev (y t)), P.add u v] at h3
  grind

end P11
#print axioms P11.select_sift
