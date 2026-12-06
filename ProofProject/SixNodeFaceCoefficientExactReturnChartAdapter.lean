module

public import ProofProject.SixNodeSignedExactReturnNormalizedSquare
public import ProofProject.SixNodeCompletionFaceCoefficientConcreteRecoveredSourceUpper
public import ProofProject.SixNodeCompletionFaceCoefficientConcreteRecoveredSourceLower

@[expose] public section


/-!
# Exact-return normalization in the concrete charts

The completion charts use the same signed two-face raw
coordinates as the local exact-return calculation, with the scalar
amplitudes interchanged on the reflected side. This module gives the
identifications. In particular, the denominator on the returned
term is the returned root gap on the same exact return graph; no next-block
or frozen gap enters either equality.
-/

namespace ProofProject

noncomputable section

set_option maxHeartbeats 4000000

open Filter

theorem analyticAt_sixNodeUpperFaceCoefficientUpperRawPoint
    {gamma beta : Fin 6} :
    AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientUpperRawPoint
        (gamma := gamma) (beta := beta)) 0 := by
  change AnalyticAt ℝ (fun x : SixNodeUpperFaceCoefficientConcreteChart gamma beta ↦
    ((x.1.1, x.2), x.1.2)) 0
  exact ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
    (analyticAt_snd.comp analyticAt_fst)

theorem analyticAt_sixNodeLowerFaceCoefficientLowerRawPoint
    {gamma beta : Fin 6} :
    AnalyticAt ℝ
      (sixNodeLowerFaceCoefficientLowerRawPoint
        (gamma := gamma) (beta := beta)) 0 := by
  change AnalyticAt ℝ (fun x : SixNodeLowerFaceCoefficientConcreteChart gamma beta ↦
    ((x.1.1, x.2), x.1.2)) 0
  exact ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
    (analyticAt_snd.comp analyticAt_fst)

/-- The concrete upper source is the upper-raw normalized
exact-return source after the coordinate interchange used by that chart. -/
theorem sixNodeUpperFaceCoefficientRawSourceDifference_eq_exactReturnNormalizedSource
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x =
      sixNodeSignedEndpointUpperRawExactReturnNormalizedSource
        lam base gamma beta pivot (sixNodeUpperFaceCoefficientUpperRawPoint x) := by
  simp only [sixNodeUpperFaceCoefficientRawSourceDifference,
    sixNodeUpperFaceCoefficientReturnedPhysicalQ, sixNodeUpperFaceCoefficientPhysicalQ,
    sixNodeUpperFaceCoefficientCurrentUpperRoot, sixNodeUpperFaceCoefficientCurrentLowerRoot,
    sixNodeSignedEndpointUpperRawExactReturnNormalizedSource,
    sixNodeSignedEndpointUpperRawCurrentGap,
    sixNodeSignedEndpointUpperRawReturnedGap,
    sixNodeSignedEndpointUpperRawCurrentRoot,
    sixNodeSignedEndpointUpperRawReturnedRoot,
    sixNodeSignedEndpointLowerRawReturnedRoot,
    sixNodeUpperFaceCoefficientUpperRawPoint,
    sixNodeUpperFaceCoefficientLowerRawPoint,
    sixNodeSignedEndpointTwoFaceReturnCoefficientSwap,
    sixNodeSignedEndpointUpperRawColonPack,
    sixNodeSignedEndpointLowerRawColonPack]
  simp
  ring

/-- Reflected lower source identification, again with the current
and returned denominators evaluated on their respective exact graphs. -/
theorem sixNodeLowerFaceCoefficientRawSourceDifference_eq_exactReturnNormalizedSource
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeLowerFaceCoefficientConcreteChart gamma beta) :
    sixNodeLowerFaceCoefficientRawSourceDifference lam base gamma beta pivot x =
      sixNodeSignedEndpointLowerRawExactReturnNormalizedSource
        lam base gamma beta pivot (sixNodeLowerFaceCoefficientLowerRawPoint x) := by
  simp only [sixNodeLowerFaceCoefficientRawSourceDifference,
    sixNodeLowerFaceCoefficientReturnedPhysicalQ, sixNodeLowerFaceCoefficientPhysicalQ,
    sixNodeLowerFaceCoefficientCurrentUpperRoot, sixNodeLowerFaceCoefficientCurrentLowerRoot,
    sixNodeSignedEndpointLowerRawExactReturnNormalizedSource,
    sixNodeSignedEndpointLowerRawCurrentGap,
    sixNodeSignedEndpointLowerRawReturnedGap,
    sixNodeSignedEndpointLowerRawCurrentRoot,
    sixNodeSignedEndpointUpperRawReturnedRoot,
    sixNodeSignedEndpointLowerRawReturnedRoot,
    sixNodeLowerFaceCoefficientUpperRawPoint,
    sixNodeLowerFaceCoefficientLowerRawPoint,
    sixNodeSignedEndpointTwoFaceReturnCoefficientSwap,
    sixNodeSignedEndpointUpperRawColonPack,
    sixNodeSignedEndpointLowerRawColonPack]
  simp
  ring

/-- Pull an upper-raw exact-return square into the concrete upper chart. The generators here are still the two moving normals; the
separate fixed-union incidence step is intentionally not hidden in this
transport lemma. -/
theorem AnalyticPairSquareMembershipAt.toUpperFaceCoefficientConcreteChart
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hmem : AnalyticPairSquareMembershipAt
      (sixNodeSignedEndpointUpperRawExactReturnNormalizedSource
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0) :
    AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientRawSourceDifference
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot ∘ sixNodeUpperFaceCoefficientUpperRawPoint)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot ∘ sixNodeUpperFaceCoefficientUpperRawPoint) 0 := by
  have h := hmem.comp_analyticAt
    (tau := sixNodeUpperFaceCoefficientUpperRawPoint
      (gamma := gamma) (beta := beta))
    analyticAt_sixNodeUpperFaceCoefficientUpperRawPoint rfl
  have hsource :
      sixNodeSignedEndpointUpperRawExactReturnNormalizedSource
          lam base gamma beta pivot ∘
          sixNodeUpperFaceCoefficientUpperRawPoint =
        sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot := by
    funext x
    exact
      (sixNodeUpperFaceCoefficientRawSourceDifference_eq_exactReturnNormalizedSource
        lam base gamma beta pivot x).symm
  rw [hsource] at h
  exact h

/-- Reflected pullback of the lower-raw exact-return square. -/
theorem AnalyticPairSquareMembershipAt.toLowerFaceCoefficientConcreteChart
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hmem : AnalyticPairSquareMembershipAt
      (sixNodeSignedEndpointLowerRawExactReturnNormalizedSource
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0) :
    AnalyticPairSquareMembershipAt
      (sixNodeLowerFaceCoefficientRawSourceDifference
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot ∘ sixNodeLowerFaceCoefficientLowerRawPoint)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot ∘ sixNodeLowerFaceCoefficientLowerRawPoint) 0 := by
  have h := hmem.comp_analyticAt
    (tau := sixNodeLowerFaceCoefficientLowerRawPoint
      (gamma := gamma) (beta := beta))
    analyticAt_sixNodeLowerFaceCoefficientLowerRawPoint rfl
  have hsource :
      sixNodeSignedEndpointLowerRawExactReturnNormalizedSource
          lam base gamma beta pivot ∘
          sixNodeLowerFaceCoefficientLowerRawPoint =
        sixNodeLowerFaceCoefficientRawSourceDifference
          lam base gamma beta pivot := by
    funext x
    exact
      (sixNodeLowerFaceCoefficientRawSourceDifference_eq_exactReturnNormalizedSource
        lam base gamma beta pivot x).symm
  rw [hsource] at h
  exact h

end

end ProofProject
