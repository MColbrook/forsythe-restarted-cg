module

public import ProofProject.SixNodeRootNormal
public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section


/-!
# Specialized collision divisibility

This file proves only the polynomial division used in the six-node endpoint
argument.  There is no general local-ring or symbolic-power infrastructure.

The three polynomial variables, from outermost to innermost, are

* the squared endpoint variable `d` (evenness in a signed amplitude has
  already descended to this variable),
* the primary root normal `z`, and
* the secondary root normal `s`.

Passive parameters live in the coefficient ring `A`.
-/

namespace ProofProject

noncomputable section

/-- Polynomials in `(d,z,s)`, with coefficients in `A`. -/
abbrev SixNodeCollisionPolynomial (A : Type*) [CommRing A] :=
  Polynomial (Polynomial (Polynomial A))

/-- The squared endpoint variable `d`. -/
def sixNodeCollisionEndpointVar
    {A : Type*} [CommRing A] : SixNodeCollisionPolynomial A :=
  Polynomial.X

/-- The root normal whose return is being divided. -/
def sixNodeCollisionPrimaryVar
    {A : Type*} [CommRing A] : SixNodeCollisionPolynomial A :=
  Polynomial.C Polynomial.X

/-- The other root normal. -/
def sixNodeCollisionSecondaryVar
    {A : Type*} [CommRing A] : SixNodeCollisionPolynomial A :=
  Polynomial.C (Polynomial.C Polynomial.X)

/-- Restriction to the fixed face `d=z=0`, retaining the free secondary
normal `s`. -/
def sixNodeCollisionFace
    {A : Type*} [CommRing A]
    (F : SixNodeCollisionPolynomial A) : Polynomial A :=
  (F.eval 0).eval 0

/-- Restriction to the full normal origin `d=z=s=0`. -/
def sixNodeCollisionOrigin
    {A : Type*} [CommRing A]
    (F : SixNodeCollisionPolynomial A) : A :=
  ((F.eval 0).eval 0).eval 0

/-- Substitution of a signed endpoint amplitude `y` for which `d=y^2`.
An even cleared numerator has the required form precisely when it is in the
range of this map. -/
def sixNodeCollisionEvenSubstitute
    {A : Type*} [CommRing A]
    (F : SixNodeCollisionPolynomial A) : SixNodeCollisionPolynomial A :=
  F.comp (Polynomial.X ^ 2)

/-- The face restriction of the first-jet normal form leaves only
`s^2 * C|_{d=z=0}`. -/
theorem sixNodeCollisionFace_firstJet
    {A : Type*} [CommRing A]
    (L A₂ B₂ C₂ : SixNodeCollisionPolynomial A) :
    sixNodeCollisionFace
        (sixNodeCollisionPrimaryVar * L +
          sixNodeCollisionPrimaryVar ^ 2 * A₂ +
          sixNodeCollisionPrimaryVar * sixNodeCollisionSecondaryVar * B₂ +
          sixNodeCollisionSecondaryVar ^ 2 * C₂) =
      Polynomial.X ^ 2 * sixNodeCollisionFace C₂ := by
  simp [sixNodeCollisionFace, sixNodeCollisionPrimaryVar,
    sixNodeCollisionSecondaryVar]

/-- Exact specialized promotion used for one root-normal return.

The first-jet hypothesis is the concrete form of
`F - z*L ∈ (z,s)^2`.  The fixed-face hypothesis says that the return
vanishes when the endpoint and primary normal vanish, while the secondary
normal remains free.  The conclusion promotes the last coefficient to
`(z,d)`, giving exactly

`F = z * R + d * s^2 * q`.

The value of `R` at the full normal origin is preserved from `L`; in the
restart application this is the unit value `1`. -/
theorem sixNode_collisionPromotion_primary
    {A : Type*} [CommRing A] [IsDomain A]
    (F L A₂ B₂ C₂ : SixNodeCollisionPolynomial A)
    (hjet : F =
      sixNodeCollisionPrimaryVar * L +
        sixNodeCollisionPrimaryVar ^ 2 * A₂ +
        sixNodeCollisionPrimaryVar * sixNodeCollisionSecondaryVar * B₂ +
        sixNodeCollisionSecondaryVar ^ 2 * C₂)
    (hface : sixNodeCollisionFace F = 0) :
    ∃ R q : SixNodeCollisionPolynomial A,
      F = sixNodeCollisionPrimaryVar * R +
        sixNodeCollisionEndpointVar * sixNodeCollisionSecondaryVar ^ 2 * q ∧
      sixNodeCollisionOrigin R = sixNodeCollisionOrigin L := by
  have hfaceProduct :
      Polynomial.X ^ 2 * sixNodeCollisionFace C₂ = 0 := by
    rw [← sixNodeCollisionFace_firstJet L A₂ B₂ C₂, ← hjet,
      hface]
  have hXsq : (Polynomial.X ^ 2 : Polynomial A) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hCface : sixNodeCollisionFace C₂ = 0 :=
    (mul_eq_zero.mp hfaceProduct).resolve_left hXsq
  let c₀ : Polynomial (Polynomial A) := C₂.coeff 0
  have hc₀const : c₀.coeff 0 = 0 := by
    simpa only [c₀, sixNodeCollisionFace,
      Polynomial.coeff_zero_eq_eval_zero] using hCface
  have hc₀decomp :
      (Polynomial.X : Polynomial (Polynomial A)) * c₀.divX = c₀ := by
    have h := Polynomial.X_mul_divX_add c₀
    rw [hc₀const, Polynomial.C_0, add_zero] at h
    exact h
  have hCdecomp : C₂ =
      sixNodeCollisionEndpointVar * C₂.divX +
        sixNodeCollisionPrimaryVar * Polynomial.C c₀.divX := by
    calc
      C₂ = Polynomial.X * C₂.divX + Polynomial.C (C₂.coeff 0) :=
        (Polynomial.X_mul_divX_add C₂).symm
      _ = Polynomial.X * C₂.divX + Polynomial.C
          ((Polynomial.X : Polynomial (Polynomial A)) * c₀.divX) := by
        rw [hc₀decomp]
      _ = sixNodeCollisionEndpointVar * C₂.divX +
          sixNodeCollisionPrimaryVar * Polynomial.C c₀.divX := by
        simp [sixNodeCollisionEndpointVar, sixNodeCollisionPrimaryVar, map_mul]
  let R : SixNodeCollisionPolynomial A :=
    L + sixNodeCollisionPrimaryVar * A₂ +
      sixNodeCollisionSecondaryVar * B₂ +
      sixNodeCollisionSecondaryVar ^ 2 * Polynomial.C c₀.divX
  let q : SixNodeCollisionPolynomial A := C₂.divX
  refine ⟨R, q, ?_, ?_⟩
  · rw [hjet, hCdecomp]
    dsimp [R, q]
    ring
  · dsimp [R]
    simp [sixNodeCollisionOrigin, sixNodeCollisionPrimaryVar,
      sixNodeCollisionSecondaryVar]

/-- The reflected root-normal statement is the same exact polynomial theorem
after encoding the reflected normal as the primary variable and the original
normal as the secondary variable. -/
theorem sixNode_collisionPromotion_reflected
    {A : Type*} [CommRing A] [IsDomain A]
    (F L A₂ B₂ C₂ : SixNodeCollisionPolynomial A)
    (hjet : F =
      sixNodeCollisionPrimaryVar * L +
        sixNodeCollisionPrimaryVar ^ 2 * A₂ +
        sixNodeCollisionPrimaryVar * sixNodeCollisionSecondaryVar * B₂ +
        sixNodeCollisionSecondaryVar ^ 2 * C₂)
    (hface : sixNodeCollisionFace F = 0) :
    ∃ R q : SixNodeCollisionPolynomial A,
      F = sixNodeCollisionPrimaryVar * R +
        sixNodeCollisionEndpointVar * sixNodeCollisionSecondaryVar ^ 2 * q ∧
      sixNodeCollisionOrigin R = sixNodeCollisionOrigin L :=
  sixNode_collisionPromotion_primary F L A₂ B₂ C₂ hjet hface

end

end ProofProject
