module

public import ProofProject.SpectralLeadingFullDerivative

@[expose] public section


/-!
# Characteristic polynomial of the linearized field

This module composes the exact generic block determinant reduction
with the actual full-state derivative bridge. It then identifies the two
reduced theta coefficients on the normalized zero-elevation slice
with the retained Hopf characteristic germ.
-/

namespace ProofProject

noncomputable section

open Filter Matrix Polynomial

set_option maxHeartbeats 5000000

/-- The explicit source leading block has the dimension-independent characteristic factorization. -/
theorem spectralLeadingBlockJacobian_charpoly
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) :
    (spectralLeadingBlockJacobian source q).charpoly =
      (X - C 1) ^ (r - 3) *
        (spectralLeadingThetaMatrix source q).charpoly.comp
          (X * (X - C 1)) := by
  have hr := source.restart_ge_four
  have hexponent : r - 1 - 2 = r - 3 := by omega
  have hgeneric := spectralGenericBlockJacobian_charpoly
    (spectralLeadingKappa source q)
    (spectralLeadingP source q)
    (spectralLeadingQ source q)
    (spectralLeadingWeightedNormal source q)
    (spectralLeadingWeightedTangent source q)
    (spectralLeadingEll source q)
    (spectralLeadingD source q)
    (by simpa using (show 2 ≤ r - 1 by omega))
  simpa [spectralLeadingBlockJacobian,
    spectralGenericExpectedCharpoly,
    spectralLeadingThetaMatrix, hexponent] using hgeneric

/-- The characteristic polynomial of the explicit block is
eventually the retained source characteristic polynomial in the translated
family parameter. -/
theorem spectralLeadingBlockJacobian_charpoly_eventuallyEq_retained
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun q ↦ (spectralLeadingBlockJacobian source q).charpoly) =ᶠ[
      nhds source.parameter]
      fun q ↦ scalarHopfExpectedCharpoly r
        (source.hopfCharacteristic.thetaTrace (q - source.parameter))
        (source.hopfCharacteristic.thetaConstant (q - source.parameter)) := by
  have hblock :=
    spectralBlockReindex_hopfLinearization_eventuallyEq_leading source
  have htranslate : Tendsto (fun q : ℝ ↦ q - source.parameter)
      (nhds source.parameter) (nhds 0) := by
    have hcontinuous : ContinuousAt
        (fun q : ℝ ↦ q - source.parameter) source.parameter :=
      continuousAt_id.sub continuousAt_const
    simpa using hcontinuous.tendsto
  have hretained := htranslate.eventually
    source.hopfCharacteristic.characteristic_eventuallyEq
  filter_upwards [hblock, hretained] with q hblock hretained
  calc
    (spectralLeadingBlockJacobian source q).charpoly =
        (spectralBlockReindexMatrix
          (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
          (source.hopfCharacteristic.linearization
            (q - source.parameter))).charpoly := by rw [hblock]
    _ = (source.hopfCharacteristic.linearization
          (q - source.parameter)).charpoly :=
      spectralBlockReindexMatrix_charpoly
        (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two) _
    _ = _ := hretained

/-- The two reduced coefficients read from the actual normalized critical
theta matrix on the zero-elevation slice are exactly the retained source
Hopf coefficients, as germs parameter. -/
theorem spectralParametricCriticalThetaReducedCoefficients_zeroSlice_eventuallyEq_retained
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    (fun q ↦
      (spectralParametricCriticalThetaReducedTrace carrier
          ((q, 0), spectralCriticalVariableCurve source q),
        spectralParametricCriticalThetaConstant carrier
          ((q, 0), spectralCriticalVariableCurve source q))) =ᶠ[
      nhds source.parameter]
      fun q ↦
        (source.hopfCharacteristic.thetaTrace (q - source.parameter),
          source.hopfCharacteristic.thetaConstant
            (q - source.parameter)) := by
  have htheta :=
    spectralParametricCriticalThetaMatrix_canonical_zeroSlice_eventuallyEq_leading
      carrier
  have hthetaChar :=
    spectralParametricCriticalThetaMatrix_canonical_zeroSlice_eventually_charpoly
      carrier
  have hfullChar :=
    spectralLeadingBlockJacobian_charpoly_eventuallyEq_retained source
  filter_upwards [htheta, hthetaChar, hfullChar] with q htheta hthetaChar hfullChar
  let z : (ℝ × ℝ) × SpectralCriticalVariable :=
    ((q, 0), spectralCriticalVariableCurve source q)
  have hthetaChar' :
      (spectralParametricCriticalThetaMatrix carrier z).charpoly =
        (X - C 2) *
          (X ^ 2 -
            C (spectralParametricCriticalThetaReducedTrace carrier z) * X +
            C (spectralParametricCriticalThetaConstant carrier z)) := by
    simpa [z] using hthetaChar
  have hthetaScalar :=
    thetaReduced_charpoly_comp_eq_scalarHopfExpectedCharpoly
      r (spectralParametricCriticalThetaMatrix carrier z)
      (spectralParametricCriticalThetaReducedTrace carrier z)
      (spectralParametricCriticalThetaConstant carrier z)
      hthetaChar'
  have hfullReduced :
      (spectralLeadingBlockJacobian source q).charpoly =
        scalarHopfExpectedCharpoly r
          (spectralParametricCriticalThetaReducedTrace carrier z)
          (spectralParametricCriticalThetaConstant carrier z) := by
    calc
      (spectralLeadingBlockJacobian source q).charpoly =
          (X - C 1) ^ (r - 3) *
            (spectralLeadingThetaMatrix source q).charpoly.comp
              (X * (X - C 1)) :=
        spectralLeadingBlockJacobian_charpoly source q
      _ = (X - C 1) ^ (r - 3) *
            (spectralParametricCriticalThetaMatrix carrier z).charpoly.comp
              (X * (X - C 1)) := by rw [show
                spectralParametricCriticalThetaMatrix carrier z =
                  spectralLeadingThetaMatrix source q by
                    simpa [z] using htheta]
      _ = scalarHopfExpectedCharpoly r
            (spectralParametricCriticalThetaReducedTrace carrier z)
            (spectralParametricCriticalThetaConstant carrier z) :=
        hthetaScalar
  have hcoeff := scalarHopfExpectedCharpoly_coefficients_injective r
    (hfullReduced.symm.trans hfullChar)
  simpa [z] using hcoeff

/-- Hence the actual normalized Hopf functional on the canonical
zero-elevation critical curve is the retained source Hopf functional. -/
theorem spectralParametricCriticalHopfFunctional_canonical_zeroSlice_eventuallyEq_retained
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    (fun q ↦ spectralParametricCriticalHopfFunctional carrier
      ((q, 0), spectralCriticalVariableCurve source q)) =ᶠ[
        nhds source.parameter]
      spectralHopfFunctionalInParameter source := by
  have hcoeff :=
    spectralParametricCriticalThetaReducedCoefficients_zeroSlice_eventuallyEq_retained
      carrier
  filter_upwards [hcoeff] with q hcoeff
  have htrace := congrArg Prod.fst hcoeff
  have hconstant := congrArg Prod.snd hcoeff
  simp only at htrace hconstant
  simp [spectralParametricCriticalHopfFunctional,
    spectralParametricCriticalThetaDiscriminant,
    spectralHopfFunctionalInParameter,
    scalarHopfFunctionalFromTheta, scalarHopfThetaDiscriminant,
    htrace, hconstant]

/-- Local uniqueness transfers the same Hopf-functional identification to
any analytic normalized critical branch produced by the critical IFT. -/
theorem spectralParametricCriticalHopfFunctional_branch_zeroSlice_eventuallyEq_retained
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    {critical : ℝ × ℝ → SpectralCriticalVariable}
    (hcriticalBase : critical (source.parameter, 0) =
      spectralCriticalVariableValue source)
    (hcriticalAnalytic : AnalyticAt ℝ critical (source.parameter, 0))
    (hcriticalZero : ∀ᶠ p in nhds (source.parameter, 0),
      spectralNormalizedCriticalMap carrier (p, critical p) = 0) :
    (fun q ↦ spectralParametricCriticalHopfFunctional carrier
      ((q, 0), critical (q, 0))) =ᶠ[nhds source.parameter]
      spectralHopfFunctionalInParameter source := by
  have hbranch := spectralParametricCriticalBranch_zeroSlice_eventuallyEq
    carrier hcriticalBase hcriticalAnalytic hcriticalZero
  have hcanonical :=
    spectralParametricCriticalHopfFunctional_canonical_zeroSlice_eventuallyEq_retained
      carrier
  filter_upwards [hbranch, hcanonical] with q hbranch hcanonical
  rw [hbranch]
  exact hcanonical

/-- The canonical normalized tangent carrier therefore supplies the full
critical/Hopf germ required by the dimension-independent persistence IFT. -/
theorem SpectralElevatableHopfConfiguration.exists_normalizedCriticalHopfGerm
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Nonempty (SpectralNormalizedCriticalHopfGerm source) := by
  let carrier := spectralParametricNormalizedTangentJetCarrier source
  rcases source.exists_parametricCriticalBranch with
    ⟨critical, hcriticalBase, hcriticalAnalytic, hcriticalZero⟩
  refine ⟨{
    criticalMap := spectralNormalizedCriticalMap carrier
    critical := critical
    critical_analyticAt := hcriticalAnalytic
    critical_zero := hcriticalZero
    hopfFunctional := spectralParametricCriticalHopfFunctional carrier
    hopf_along_analyticAt :=
      spectralParametricCriticalHopfFunctional_along_analyticAt
        carrier hcriticalAnalytic hcriticalBase
    hopf_zeroSlice :=
      spectralParametricCriticalHopfFunctional_branch_zeroSlice_eventuallyEq_retained
        carrier hcriticalBase hcriticalAnalytic hcriticalZero }⟩

end

end ProofProject
