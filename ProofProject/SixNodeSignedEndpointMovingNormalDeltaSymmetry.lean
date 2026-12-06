module

public import ProofProject.SixNodeSignedEndpointChartSymmetry

@[expose] public section


/-!
# Opposite-amplitude symmetry of the moving-normal root increments

The two inverse charts commute with signed-amplitude reflection, while the
raw root increments are even in the opposite amplitude.  Their composite
therefore has the exact reflected symmetry required by the collision
Hadamard division.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators

def sixNodeSignedEndpointMovingNormalLowerRootIncrement
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (inv : SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedSource gamma beta)
    (movingInv : SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedTarget)
    (t : SixNodeSignedEndpointParameterizedTarget) : ℝ :=
  sixNodeSignedEndpointLowerRootIncrement lam base gamma beta pivot
    ((inv (movingInv t)).2, (inv (movingInv t)).1)

def sixNodeSignedEndpointMovingNormalUpperRootIncrement
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (inv : SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedSource gamma beta)
    (movingInv : SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedTarget)
    (t : SixNodeSignedEndpointParameterizedTarget) : ℝ :=
  sixNodeSignedEndpointUpperRootIncrement lam base gamma beta pivot
    ((inv (movingInv t)).2, (inv (movingInv t)).1)

/-- The lower increment is even in the upper amplitude and, reflectively,
the upper increment is even in the lower amplitude. -/
theorem eventually_sixNodeSignedEndpointMovingNormalRootIncrements_neg_opposite
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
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
    let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
      lam base gamma beta pivot inv movingInv
    let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
      lam base gamma beta pivot inv movingInv
    ((fun t ↦ deltaRho (sixNodeSignedEndpointTargetNegUpper t)) =ᶠ[
        nhds target₀] deltaRho) ∧
    ((fun t ↦ deltaSigma (sixNodeSignedEndpointTargetNegLower t)) =ᶠ[
        nhds target₀] deltaSigma) := by
  dsimp only
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let source := fun t ↦ inv (movingInv t)
  let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
    lam base gamma beta pivot inv movingInv
  let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
    lam base gamma beta pivot inv movingInv
  obtain ⟨hsourceLower, hsourceUpper⟩ :=
    eventually_sixNodeSignedEndpointMovingNormalSource_neg_amplitudes
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  constructor
  · filter_upwards [hsourceUpper] with t ht
    have ht' : source (sixNodeSignedEndpointTargetNegUpper t) =
        sixNodeSignedEndpointSourceNegUpper (source t) := by
      exact ht
    change sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot
          ((source (sixNodeSignedEndpointTargetNegUpper t)).2,
            (source (sixNodeSignedEndpointTargetNegUpper t)).1) =
      sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot ((source t).2, (source t).1)
    rw [ht']
    exact sixNodeSignedEndpointLowerRootIncrement_neg_upper
      lam base gamma beta pivot (source t).2 (source t).1.1 (source t).1.2
  · filter_upwards [hsourceLower] with t ht
    have ht' : source (sixNodeSignedEndpointTargetNegLower t) =
        sixNodeSignedEndpointSourceNegLower (source t) := by
      exact ht
    change sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot
          ((source (sixNodeSignedEndpointTargetNegLower t)).2,
            (source (sixNodeSignedEndpointTargetNegLower t)).1) =
      sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot ((source t).2, (source t).1)
    rw [ht']
    exact sixNodeSignedEndpointUpperRootIncrement_neg_lower
      lam base gamma beta pivot (source t).2 (source t).1.1 (source t).1.2

end

end ProofProject
