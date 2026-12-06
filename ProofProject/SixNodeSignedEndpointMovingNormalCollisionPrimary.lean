module

public import ProofProject.SixNodeSignedEndpointMovingNormalCollisionData
public import ProofProject.SixNodeSignedEndpointMovingNormalQuotientPrimaryJet

@[expose] public section


/-!
# Exact primary jets for the collision quotients chosen by the colon division

The outer quotients used by the collision-side Hadamard division are not
reselected here.  Differentiating their own outer-square identities and
combining with the actual returned-root first jet gives the exact formula on
the positive zero-normal sheet for those same quotients.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

/-- The collision data can be chosen together with the exact primary jets
of its own two outer quotients on the positive zero-normal sheet. -/
theorem exists_sixNodeSignedEndpointMovingNormalOuterCollisionData_primary_fderiv_exact_of_positive
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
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
    ∃ data : SixNodeSignedEndpointMovingNormalOuterCollisionData
        deltaRho deltaSigma target₀,
      ∀ᶠ t in nhds target₀, t.2.2 = 0 → (∀ i, 0 < W t i) →
        t.1.1 ≠ 0 → t.1.2 ≠ 0 →
        (fderiv ℝ data.qRho t) dRho =
            ((((-(2 : ℝ) / threeStepWeightEnergy lam (W t)) *
                (sixNodeNodalPolynomial lam).eval (lower t)) /
              (upper t - lower t)) / t.1.1 ^ 2) ∧
          (fderiv ℝ data.qSigma t) dSigma =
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
  obtain ⟨data⟩ :=
    nonempty_sixNodeSignedEndpointMovingNormalOuterCollisionData
      (pivot := pivot) hlam hgb hgp hbp horder hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have hderivRho := eventually_fderiv_lower_outer_square_apply_primary
    (delta := deltaRho) (q := data.qRho) (target₀ := target₀)
      (data.qRho_contDiffAt_four.of_le (by norm_num)) data.outerRho
  have hderivSigma := eventually_fderiv_upper_outer_square_apply_primary
    (delta := deltaSigma) (q := data.qSigma) (target₀ := target₀)
      (data.qSigma_contDiffAt_four.of_le (by norm_num)) data.outerSigma
  have hprimary :=
    eventually_sixNodeSignedEndpointMovingNormalRootIncrements_primary_fderiv_exact_of_positive
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  refine ⟨data, ?_⟩
  filter_upwards [hderivRho, hderivSigma, hprimary] with
    t hsqRho hsqSigma hjet
  intro hnormal hwpos hx hy
  have hj := hjet hnormal hwpos
  constructor
  · have hx2 : t.1.1 ^ 2 ≠ 0 := pow_ne_zero 2 hx
    apply (eq_div_iff hx2).2
    have heq : t.1.1 ^ 2 * (fderiv ℝ data.qRho t) dRho =
        ((-(2 : ℝ) / threeStepWeightEnergy lam (W t)) *
          (sixNodeNodalPolynomial lam).eval (lower t)) /
            (upper t - lower t) := hsqRho.symm.trans hj.1
    simpa [mul_comm, mul_left_comm, mul_assoc] using heq
  · have hy2 : t.1.2 ^ 2 ≠ 0 := pow_ne_zero 2 hy
    apply (eq_div_iff hy2).2
    have heq : t.1.2 ^ 2 * (fderiv ℝ data.qSigma t) dSigma =
        ((-(2 : ℝ) / threeStepWeightEnergy lam (W t)) *
          (sixNodeNodalPolynomial lam).eval (upper t)) /
            (lower t - upper t) := hsqSigma.symm.trans hj.2
    simpa [mul_comm, mul_left_comm, mul_assoc] using heq

end

end ProofProject
