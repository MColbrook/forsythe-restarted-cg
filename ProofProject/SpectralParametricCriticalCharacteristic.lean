module

public import ProofProject.SpectralGenericCharacteristicAlgebra
public import ProofProject.SpectralParametricCriticalZeroSlice

@[expose] public section


/-!
# The universal theta root and the reduced quadratic factor

This module isolates the three-dimensional characteristic calculation used
after the Hopf crossing. At every critical point, the two amplitude columns sum to
the universal theta eigenvector with eigenvalue `2`; consequently the
remaining quadratic has exactly the reduced trace and constant used by the
normalized Hopf functional.
-/

namespace ProofProject

noncomputable section

open Matrix Polynomial Set
open Filter

set_option maxHeartbeats 3000000

/-- A `3 x 3` matrix whose last two columns send `(1,1)` to `(0,2,2)`
has the universal eigenvalue `2`; its other two roots are controlled by
`trace(M)-2` and `det(M)/2`. -/
theorem finThree_charpoly_eq_universal_mul_reduced
    (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hzero : M 0 1 + M 0 2 = 0)
    (hone : M 1 1 + M 1 2 = 2)
    (htwo : M 2 1 + M 2 2 = 2) :
    M.charpoly =
      (X - C 2) *
        (X ^ 2 - C (M 0 0 + M 1 1 + M 2 2 - 2) * X +
          C (M.det / 2)) := by
  have hm02 : M 0 2 = -M 0 1 := by linarith
  have hm12 : M 1 2 = 2 - M 1 1 := by linarith
  have hm22 : M 2 2 = 2 - M 2 1 := by linarith
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro t ht
  change Polynomial.eval t M.charpoly =
    Polynomial.eval t
      ((X - C 2) *
        (X ^ 2 - C (M 0 0 + M 1 1 + M 2 2 - 2) * X +
          C (M.det / 2)))
  rw [Matrix.eval_charpoly, Matrix.det_fin_three,
    Matrix.det_fin_three M]
  simp only [Matrix.sub_apply, Matrix.scalar_apply]
  simp [hm02, hm12, hm22]
  ring

/-- Radial variation of the two critical amplitudes, leaving the recovery
coordinate fixed. -/
def spectralCriticalAmplitudeRadial
    (x : SpectralCriticalVariable) : SpectralCriticalVariable :=
  ![0, x 1, x 2]

/-- The universal theta eigenvector attached to the two rate-balance rows. -/
def spectralCriticalUniversalThetaVector :
    SpectralCriticalVariable :=
  ![0, 1, 1]

/-- At any differentiable zero of the normalized critical map, radial
amplitude scaling differentiates to `(0,2,2)`. -/
theorem spectralParametricCriticalPartial_radial_of_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (z : (ℝ × ℝ) × SpectralCriticalVariable)
    (hdiff : DifferentiableAt ℝ
      (spectralNormalizedCriticalMap carrier) z)
    (hzero : spectralNormalizedCriticalMap carrier z = 0) :
    spectralParametricCriticalPartial carrier z
        (spectralCriticalAmplitudeRadial z.2) =
      2 • spectralCriticalUniversalThetaVector := by
  let F := spectralNormalizedCriticalMap carrier
  let v := spectralCriticalAmplitudeRadial z.2
  let u := spectralCriticalUniversalThetaVector
  let w : SpectralCriticalVariable := ![0, 2, 2]
  let line : ℝ → ((ℝ × ℝ) × SpectralCriticalVariable) :=
    fun t ↦ (z.1, z.2 + t • v)
  have hlineState : HasDerivAt (fun t : ℝ ↦ z.2 + t • v) v 0 := by
    simpa using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add z.2
  have hline : HasDerivAt line ((0 : ℝ × ℝ), v) 0 := by
    simpa [line] using
      (hasDerivAt_const (x := (0 : ℝ)) (c := z.1)).prodMk hlineState
  have hcomp : HasDerivAt (F ∘ line)
      (fderiv ℝ F z ((0 : ℝ × ℝ), v)) 0 := by
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line])
  have hz0 := congrFun hzero (0 : Fin 3)
  have hz1 := congrFun hzero (1 : Fin 3)
  have hz2 := congrFun hzero (2 : Fin 3)
  have hnormal :
      ∑ g : Fin 2, spectralCriticalAmplitudes z.2 g *
        spectralParametricNormalizedNormalCoeff source
          (spectralCriticalQAE z.1 z.2) g = 0 := by
    simpa [F, spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue] using hz0
  have hrate0 :
      ∑ g : Fin 2, spectralCriticalAmplitudes z.2 g *
        carrier.rate (spectralCriticalQAE z.1 z.2) 0 g = 2 := by
    change (∑ g : Fin 2, spectralCriticalAmplitudes z.2 g *
      carrier.rate (spectralCriticalQAE z.1 z.2) 0 g) - 2 = 0 at hz1
    linarith
  have hrate1 :
      ∑ g : Fin 2, spectralCriticalAmplitudes z.2 g *
        carrier.rate (spectralCriticalQAE z.1 z.2) 1 g = 2 := by
    change (∑ g : Fin 2, spectralCriticalAmplitudes z.2 g *
      carrier.rate (spectralCriticalQAE z.1 z.2) 1 g) - 2 = 0 at hz2
    linarith
  have hnormal' :
      z.2 1 * spectralParametricNormalizedNormalCoeff source
          (spectralCriticalQAE z.1 z.2) 0 +
        z.2 2 * spectralParametricNormalizedNormalCoeff source
          (spectralCriticalQAE z.1 z.2) 1 = 0 := by
    simpa [spectralCriticalAmplitudes, Fin.sum_univ_two] using hnormal
  have hrate0' :
      z.2 1 * carrier.rate (spectralCriticalQAE z.1 z.2) 0 0 +
        z.2 2 * carrier.rate (spectralCriticalQAE z.1 z.2) 0 1 = 2 := by
    simpa [spectralCriticalAmplitudes, Fin.sum_univ_two] using hrate0
  have hrate1' :
      z.2 1 * carrier.rate (spectralCriticalQAE z.1 z.2) 1 0 +
        z.2 2 * carrier.rate (spectralCriticalQAE z.1 z.2) 1 1 = 2 := by
    simpa [spectralCriticalAmplitudes, Fin.sum_univ_two] using hrate1
  have hformula : F ∘ line = fun t : ℝ ↦ t • w := by
    funext t
    funext i
    fin_cases i
    · simp [Function.comp_apply, F, line,
        spectralNormalizedCriticalMap,
        spectralNormalizedCriticalMapValue,
        spectralCriticalQAE, spectralCriticalAmplitudes,
        v, spectralCriticalAmplitudeRadial, w, Fin.sum_univ_two]
      change
        (z.2 1 + t * z.2 1) *
            spectralParametricNormalizedNormalCoeff source
              (spectralCriticalQAE z.1 z.2) 0 +
          (z.2 2 + t * z.2 2) *
            spectralParametricNormalizedNormalCoeff source
              (spectralCriticalQAE z.1 z.2) 1 = 0
      linear_combination (1 + t) * hnormal'
    · simp [Function.comp_apply, F, line,
        spectralNormalizedCriticalMap,
        spectralNormalizedCriticalMapValue,
        spectralCriticalQAE, spectralCriticalAmplitudes,
        v, spectralCriticalAmplitudeRadial, w, Fin.sum_univ_two]
      change
        (z.2 1 + t * z.2 1) *
              carrier.rate (spectralCriticalQAE z.1 z.2) 0 0 +
            (z.2 2 + t * z.2 2) *
              carrier.rate (spectralCriticalQAE z.1 z.2) 0 1 - 2 =
          t * 2
      linear_combination (1 + t) * hrate0'
    · simp [Function.comp_apply, F, line,
        spectralNormalizedCriticalMap,
        spectralNormalizedCriticalMapValue,
        spectralCriticalQAE, spectralCriticalAmplitudes,
        v, spectralCriticalAmplitudeRadial, w, Fin.sum_univ_two]
      change
        (z.2 1 + t * z.2 1) *
              carrier.rate (spectralCriticalQAE z.1 z.2) 1 0 +
            (z.2 2 + t * z.2 2) *
              carrier.rate (spectralCriticalQAE z.1 z.2) 1 1 - 2 =
          t * 2
      linear_combination (1 + t) * hrate1'
  have hsimple : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
    have h := (hasDerivAt_id (x := (0 : ℝ))).smul_const w
    change HasDerivAt (fun t : ℝ ↦ t • w) (1 • w) 0 at h
    simpa using h
  rw [hformula] at hcomp
  have heq := hcomp.unique hsimple
  have hw : w = 2 • u := by
    funext i
    fin_cases i <;>
      simp [w, u, spectralCriticalUniversalThetaVector]
  rw [hw] at heq
  change (fderiv ℝ F z ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ)
        SpectralCriticalVariable) v = 2 • u
  simpa [F, v, u] using heq

/-- The theta matrix at a differentiable critical zero has the universal
theta eigenvector `(0,1,1)` with eigenvalue `2`. -/
theorem spectralParametricCriticalThetaMatrix_mulVec_universal_of_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (z : (ℝ × ℝ) × SpectralCriticalVariable)
    (hdiff : DifferentiableAt ℝ
      (spectralNormalizedCriticalMap carrier) z)
    (hzero : spectralNormalizedCriticalMap carrier z = 0) :
    (spectralParametricCriticalThetaMatrix carrier z).mulVec
        spectralCriticalUniversalThetaVector =
      2 • spectralCriticalUniversalThetaVector := by
  let L := spectralParametricCriticalPartial carrier z
  let Jc := spectralParametricScaledCriticalJacobian carrier z
  let v := spectralCriticalAmplitudeRadial z.2
  let u := spectralCriticalUniversalThetaVector
  have hv : v =
      z.2 1 • Pi.single (1 : Fin 3) 1 +
        z.2 2 • Pi.single (2 : Fin 3) 1 := by
    funext i
    fin_cases i <;>
      simp [v, spectralCriticalAmplitudeRadial]
  have hradial : L v = 2 • u := by
    simpa [L, v, u] using
      spectralParametricCriticalPartial_radial_of_zero
        carrier z hdiff hzero
  have hscaled : Jc.mulVec u = 2 • u := by
    funext i
    have hentry := congrFun hradial i
    rw [hv] at hentry
    simpa [Jc, L, u, spectralCriticalUniversalThetaVector,
      spectralParametricScaledCriticalJacobian,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm] using hentry
  funext i
  have hentry := congrFun hscaled i
  simpa [spectralParametricCriticalThetaMatrix, Jc, u,
    spectralCriticalUniversalThetaVector,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hentry

/-- At every differentiable critical zero, the theta characteristic polynomial
has the universal factor `X - 2`, and the complementary quadratic is exactly
the reduced trace/constant polynomial used by the parametric Hopf functional. -/
theorem spectralParametricCriticalThetaMatrix_charpoly_of_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (z : (ℝ × ℝ) × SpectralCriticalVariable)
    (hdiff : DifferentiableAt ℝ
      (spectralNormalizedCriticalMap carrier) z)
    (hzero : spectralNormalizedCriticalMap carrier z = 0) :
    (spectralParametricCriticalThetaMatrix carrier z).charpoly =
      (X - C 2) *
        (X ^ 2 -
          C (spectralParametricCriticalThetaReducedTrace carrier z) * X +
          C (spectralParametricCriticalThetaConstant carrier z)) := by
  let M := spectralParametricCriticalThetaMatrix carrier z
  have hmul : M.mulVec spectralCriticalUniversalThetaVector =
      2 • spectralCriticalUniversalThetaVector := by
    simpa [M] using
      spectralParametricCriticalThetaMatrix_mulVec_universal_of_zero
        carrier z hdiff hzero
  have hzeroColumn : M 0 1 + M 0 2 = 0 := by
    have hentry := congrFun hmul (0 : Fin 3)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      spectralCriticalUniversalThetaVector] using hentry
  have honeColumn : M 1 1 + M 1 2 = 2 := by
    have hentry := congrFun hmul (1 : Fin 3)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      spectralCriticalUniversalThetaVector] using hentry
  have htwoColumn : M 2 1 + M 2 2 = 2 := by
    have hentry := congrFun hmul (2 : Fin 3)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      spectralCriticalUniversalThetaVector] using hentry
  simpa [M, spectralParametricCriticalThetaReducedTrace,
    spectralParametricCriticalThetaConstant] using
      finThree_charpoly_eq_universal_mul_reduced
        M hzeroColumn honeColumn htwoColumn

/-- The exact universal/reduced factorization holds along the retained
zero-elevation critical curve as a germ parameter. -/
theorem spectralParametricCriticalThetaMatrix_canonical_zeroSlice_eventually_charpoly
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    ∀ᶠ q in nhds source.parameter,
      let z : (ℝ × ℝ) × SpectralCriticalVariable :=
        ((q, 0), spectralCriticalVariableCurve source q)
      (spectralParametricCriticalThetaMatrix carrier z).charpoly =
        (X - C 2) *
          (X ^ 2 -
            C (spectralParametricCriticalThetaReducedTrace carrier z) * X +
            C (spectralParametricCriticalThetaConstant carrier z)) := by
  let base : (ℝ × ℝ) × SpectralCriticalVariable :=
    ((source.parameter, 0), spectralCriticalVariableValue source)
  let graph : ℝ → ((ℝ × ℝ) × SpectralCriticalVariable) :=
    fun q ↦ ((q, 0), spectralCriticalVariableCurve source q)
  have hparameter : Tendsto (fun q : ℝ ↦ (q, (0 : ℝ)))
      (nhds source.parameter) (nhds (source.parameter, 0)) :=
    continuousAt_id.tendsto.prodMk_nhds continuousAt_const
  have hcritical : Tendsto (spectralCriticalVariableCurve source)
      (nhds source.parameter)
      (nhds (spectralCriticalVariableValue source)) := by
    have h :=
      (spectralCriticalVariableCurve_analyticAt source).continuousAt.tendsto
    simpa using h
  have hgraph : Tendsto graph (nhds source.parameter) (nhds base) := by
    simpa [graph, base] using hparameter.prodMk_nhds hcritical
  have hdiff := hgraph.eventually
    (spectralNormalizedCriticalMap_analyticAt carrier).eventually_analyticAt
  have hzero :=
    spectralNormalizedCriticalMap_canonical_zeroSlice_eventually_zero
      carrier
  filter_upwards [hdiff, hzero] with q hdiff hzero
  exact spectralParametricCriticalThetaMatrix_charpoly_of_zero
    carrier (graph q) hdiff.differentiableAt hzero

/-! ## Exact polynomial comparison with the retained source characteristic -/

/-- Composing a theta characteristic with `theta = lambda * (lambda - 1)`
turns its universal factor `theta - 2` into the two scalar factors
`(lambda + 1)(lambda - 2)`. -/
theorem thetaReduced_charpoly_comp_eq_scalarHopfExpectedCharpoly
    (r : ℕ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (thetaTrace thetaConstant : ℝ)
    (hM : M.charpoly =
      (X - C 2) *
        (X ^ 2 - C thetaTrace * X + C thetaConstant)) :
    (X - C 1) ^ (r - 3) *
        M.charpoly.comp (X * (X - C 1)) =
      scalarHopfExpectedCharpoly r thetaTrace thetaConstant := by
  let theta : ℝ[X] := X * (X - C 1)
  have hcomp : M.charpoly.comp theta =
      (theta - C 2) *
        (theta ^ 2 - C thetaTrace * theta + C thetaConstant) := by
    rw [hM]
    simp [theta]
  have huniversal : theta - C 2 = (X + C 1) * (X - C 2) := by
    simp [theta, C_1, C_ofNat]
    ring
  rw [show X * (X - C 1) = theta by rfl, hcomp, huniversal]
  unfold scalarHopfExpectedCharpoly
  ring

/-- The two reduced theta coefficients are uniquely determined by the full
scalar expected characteristic polynomial. -/
theorem scalarHopfExpectedCharpoly_coefficients_injective
    (r : ℕ) {thetaTrace thetaConstant thetaTrace' thetaConstant' : ℝ}
    (h : scalarHopfExpectedCharpoly r thetaTrace thetaConstant =
      scalarHopfExpectedCharpoly r thetaTrace' thetaConstant') :
    thetaTrace = thetaTrace' ∧ thetaConstant = thetaConstant' := by
  let common : ℝ[X] :=
    (X - C 1) ^ (r - 3) * (X + C 1) * (X - C 2)
  have hcommonMonic : common.Monic := by
    exact (((monic_X_sub_C (R := ℝ) 1).pow (r - 3)).mul
      (monic_X_add_C (R := ℝ) 1)).mul (monic_X_sub_C (R := ℝ) 2)
  have hquadratic :
      (X * (X - C 1)) ^ 2 -
          C thetaTrace * (X * (X - C 1)) + C thetaConstant =
        (X * (X - C 1)) ^ 2 -
          C thetaTrace' * (X * (X - C 1)) + C thetaConstant' := by
    apply mul_left_cancel₀ hcommonMonic.ne_zero
    simpa [scalarHopfExpectedCharpoly, common, mul_assoc] using h
  have hconstant := congrArg (fun p : ℝ[X] ↦ p.eval 0) hquadratic
  have hconstantEq : thetaConstant = thetaConstant' := by
    simpa using hconstant
  have htrace := congrArg (fun p : ℝ[X] ↦ p.eval 2) hquadratic
  constructor
  · rw [hconstantEq] at htrace
    norm_num at htrace
    exact htrace
  · exact hconstantEq

end

end ProofProject
