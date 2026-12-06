module

public import ProofProject.SixNodeSignedEndpointMovingNormalPrimaryJet
public import ProofProject.SixNodeSignedEndpointMovingNormalRegularQuotients

@[expose] public section


/-!
# Primary first jets of the outer quotients

Differentiating the checked outer identities in a pure normal direction
does not differentiate the signed amplitude. Thus the primary derivative
of each root increment is its signed-amplitude square times the primary
derivative of the corresponding regular quotient.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

/-- Differentiation through a lower signed-amplitude square in the pure
lower-normal direction. -/
theorem eventually_fderiv_lower_outer_square_apply_primary
    {delta q : SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    (hq : ContDiffAt ℝ 1 q target₀)
    (hfactor : delta =ᶠ[nhds target₀]
      fun t ↦ t.1.1 ^ 2 * q t) :
    let d : SixNodeSignedEndpointParameterizedTarget :=
      ((0, 0), (0, ![1, 0]))
    ∀ᶠ t in nhds target₀,
      (fderiv ℝ delta t) d = t.1.1 ^ 2 * (fderiv ℝ q t) d := by
  dsimp only
  let d : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![1, 0]))
  let ampSq : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ t.1.1 ^ 2
  have hampDiff : Differentiable ℝ ampSq := by
    dsimp [ampSq]
    fun_prop
  have hampDir (t : SixNodeSignedEndpointParameterizedTarget) :
      (fderiv ℝ ampSq t) d = 0 := by
    have hcoord : HasFDerivAt
        (fun t : SixNodeSignedEndpointParameterizedTarget ↦ t.1.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.fst ℝ (ℝ × ℝ)
            SixNodeBoundaryPassiveNormalSpace))) t := by
      fun_prop
    have hsq := hcoord.mul hcoord
    rw [show ampSq =
        (fun t : SixNodeSignedEndpointParameterizedTarget ↦ t.1.1) *
          (fun t ↦ t.1.1) by
      funext x
      simp [ampSq, pow_two]]
    rw [hsq.fderiv]
    simp [d]
  have hderiv : fderiv ℝ delta =ᶠ[nhds target₀]
      fderiv ℝ (fun t ↦ t.1.1 ^ 2 * q t) := hfactor.fderiv
  have hqDiff : ∀ᶠ t in nhds target₀, DifferentiableAt ℝ q t :=
    (hq.eventually (by simp)).mono fun _ ht ↦
      ht.differentiableAt (by norm_num)
  filter_upwards [hderiv, hqDiff] with t ht hqt
  have happ := congrArg
    (fun L : SixNodeSignedEndpointParameterizedTarget →L[ℝ] ℝ ↦ L d) ht
  have hprod :
      fderiv ℝ (fun t ↦ ampSq t * q t) t =
        ampSq t • fderiv ℝ q t + q t • fderiv ℝ ampSq t := by
    exact fderiv_fun_mul (hampDiff t) hqt
  rw [show (fun t : SixNodeSignedEndpointParameterizedTarget ↦
      t.1.1 ^ 2 * q t) = (fun t ↦ ampSq t * q t) by rfl,
    hprod] at happ
  change (fderiv ℝ delta t) d =
    ampSq t * (fderiv ℝ q t) d + q t * (fderiv ℝ ampSq t) d at happ
  rw [hampDir, mul_zero, add_zero] at happ
  exact happ

/-- Reflected upper signed-amplitude square calculation. -/
theorem eventually_fderiv_upper_outer_square_apply_primary
    {delta q : SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    (hq : ContDiffAt ℝ 1 q target₀)
    (hfactor : delta =ᶠ[nhds target₀]
      fun t ↦ t.1.2 ^ 2 * q t) :
    let d : SixNodeSignedEndpointParameterizedTarget :=
      ((0, 0), (0, ![0, 1]))
    ∀ᶠ t in nhds target₀,
      (fderiv ℝ delta t) d = t.1.2 ^ 2 * (fderiv ℝ q t) d := by
  dsimp only
  let d : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![0, 1]))
  let ampSq : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ t.1.2 ^ 2
  have hampDiff : Differentiable ℝ ampSq := by
    dsimp [ampSq]
    fun_prop
  have hampDir (t : SixNodeSignedEndpointParameterizedTarget) :
      (fderiv ℝ ampSq t) d = 0 := by
    have hcoord : HasFDerivAt
        (fun t : SixNodeSignedEndpointParameterizedTarget ↦ t.1.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.fst ℝ (ℝ × ℝ)
            SixNodeBoundaryPassiveNormalSpace))) t := by
      fun_prop
    have hsq := hcoord.mul hcoord
    rw [show ampSq =
        (fun t : SixNodeSignedEndpointParameterizedTarget ↦ t.1.2) *
          (fun t ↦ t.1.2) by
      funext x
      simp [ampSq, pow_two]]
    rw [hsq.fderiv]
    simp [d]
  have hderiv : fderiv ℝ delta =ᶠ[nhds target₀]
      fderiv ℝ (fun t ↦ t.1.2 ^ 2 * q t) := hfactor.fderiv
  have hqDiff : ∀ᶠ t in nhds target₀, DifferentiableAt ℝ q t :=
    (hq.eventually (by simp)).mono fun _ ht ↦
      ht.differentiableAt (by norm_num)
  filter_upwards [hderiv, hqDiff] with t ht hqt
  have happ := congrArg
    (fun L : SixNodeSignedEndpointParameterizedTarget →L[ℝ] ℝ ↦ L d) ht
  have hprod :
      fderiv ℝ (fun t ↦ ampSq t * q t) t =
        ampSq t • fderiv ℝ q t + q t • fderiv ℝ ampSq t := by
    exact fderiv_fun_mul (hampDiff t) hqt
  rw [show (fun t : SixNodeSignedEndpointParameterizedTarget ↦
      t.1.2 ^ 2 * q t) = (fun t ↦ ampSq t * q t) by rfl,
    hprod] at happ
  change (fderiv ℝ delta t) d =
    ampSq t * (fderiv ℝ q t) d + q t * (fderiv ℝ ampSq t) d at happ
  rw [hampDir, mul_zero, add_zero] at happ
  exact happ

/-- The two regular outer quotients have exact primary derivatives
on the positive zero-normal sheet. This is the collision-side first-jet
identity before converting signed-amplitude squares to endpoint gaps. -/
theorem exists_sixNodeSignedEndpointMovingNormalOuterQuotients_primary_fderiv_exact_of_positive
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    let target₀ := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    let W := fun t ↦ sixNodeSignedEndpointTargetWeight
      base gamma beta pivot inv (movingInv t)
    let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
      lam base gamma beta pivot inv (movingInv t)
    let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
      lam base gamma beta pivot inv (movingInv t)
    let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
      lam base gamma beta pivot inv movingInv
    let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
      lam base gamma beta pivot inv movingInv
    let dRho : SixNodeSignedEndpointParameterizedTarget :=
      ((0, 0), (0, ![1, 0]))
    let dSigma : SixNodeSignedEndpointParameterizedTarget :=
      ((0, 0), (0, ![0, 1]))
    ∃ qRho qSigma : SixNodeSignedEndpointParameterizedTarget → ℝ,
      ContDiffAt ℝ 4 qRho target₀ ∧
      ContDiffAt ℝ 4 qSigma target₀ ∧
      (deltaRho =ᶠ[nhds target₀] fun t ↦ t.1.1 ^ 2 * qRho t) ∧
      (deltaSigma =ᶠ[nhds target₀] fun t ↦ t.1.2 ^ 2 * qSigma t) ∧
      ∀ᶠ t in nhds target₀, t.2.2 = 0 → (∀ i, 0 < W t i) →
        t.1.1 ≠ 0 → t.1.2 ≠ 0 →
        (fderiv ℝ qRho t) dRho =
            ((((-(2 : ℝ) / threeStepWeightEnergy lam (W t)) *
                (sixNodeNodalPolynomial lam).eval (lower t)) /
              (upper t - lower t)) / t.1.1 ^ 2) ∧
          (fderiv ℝ qSigma t) dSigma =
            ((((-(2 : ℝ) / threeStepWeightEnergy lam (W t)) *
                (sixNodeNodalPolynomial lam).eval (upper t)) /
              (lower t - upper t)) / t.1.2 ^ 2) := by
  dsimp only
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let W := fun t ↦ sixNodeSignedEndpointTargetWeight
    base gamma beta pivot inv (movingInv t)
  let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
    lam base gamma beta pivot inv (movingInv t)
  let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
    lam base gamma beta pivot inv (movingInv t)
  let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
    lam base gamma beta pivot inv movingInv
  let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
    lam base gamma beta pivot inv movingInv
  let dRho : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![1, 0]))
  let dSigma : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![0, 1]))
  obtain ⟨qRho, qSigma, hqRho, hqSigma, houterRho, houterSigma⟩ :=
    exists_sixNodeSignedEndpointMovingNormalRootIncrement_sq_factors_contDiffAt_four
      (pivot := pivot) hlam hgb hgp hbp horder hbaseGamma hbaseBeta
      hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have hfactorRho : deltaRho =ᶠ[nhds target₀]
      fun t ↦ t.1.1 ^ 2 * qRho t := by
    exact houterRho
  have hfactorSigma : deltaSigma =ᶠ[nhds target₀]
      fun t ↦ t.1.2 ^ 2 * qSigma t := by
    exact houterSigma
  have hderivRho := eventually_fderiv_lower_outer_square_apply_primary
    (delta := deltaRho) (q := qRho) (target₀ := target₀)
      (hqRho.of_le (by norm_num)) hfactorRho
  have hderivSigma := eventually_fderiv_upper_outer_square_apply_primary
    (delta := deltaSigma) (q := qSigma) (target₀ := target₀)
      (hqSigma.of_le (by norm_num)) hfactorSigma
  have hprimary :=
    eventually_sixNodeSignedEndpointMovingNormalRootIncrements_primary_fderiv_exact_of_positive
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  refine ⟨qRho, qSigma, hqRho, hqSigma, hfactorRho, hfactorSigma, ?_⟩
  filter_upwards [hderivRho, hderivSigma, hprimary] with
    t hsqRho hsqSigma hjet
  intro hnormal hwpos hx hy
  have hj := hjet hnormal hwpos
  constructor
  · have hx2 : t.1.1 ^ 2 ≠ 0 := pow_ne_zero 2 hx
    apply (eq_div_iff hx2).2
    have heq : t.1.1 ^ 2 * (fderiv ℝ qRho t) dRho =
        ((-(2 : ℝ) / threeStepWeightEnergy lam (W t)) *
          (sixNodeNodalPolynomial lam).eval (lower t)) /
            (upper t - lower t) := hsqRho.symm.trans hj.1
    simpa [mul_comm, mul_left_comm, mul_assoc] using heq
  · have hy2 : t.1.2 ^ 2 ≠ 0 := pow_ne_zero 2 hy
    apply (eq_div_iff hy2).2
    have heq : t.1.2 ^ 2 * (fderiv ℝ qSigma t) dSigma =
        ((-(2 : ℝ) / threeStepWeightEnergy lam (W t)) *
          (sixNodeNodalPolynomial lam).eval (upper t)) /
            (lower t - upper t) := hsqSigma.symm.trans hj.2
    simpa [mul_comm, mul_left_comm, mul_assoc] using heq

end

end ProofProject
