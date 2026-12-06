module

public import ProofProject.FiveNodeRecoveredBoundaryCoefficientSign
public import ProofProject.SixNodeUpperFaceCoefficientRawSourceFaceJets

@[expose] public section


/-!
# Endpoint sign transfer to the actual six-node source

The continuous lift inserts a zero upper weight and takes the square root
of the other endpoint weight.  It is used only to pull an already analytic
six-node coefficient back to five-node probability coordinates.  On the
positive side the lift reconstructs the input weight exactly.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem sixNodeUpperFaceCoefficient_recoveredCoefficient_neg_of_positive_face_approximation
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) (hgap : lam 2 < lam beta)
    {P Q : ℝ[X]} {H c0 : ℝ}
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hPQ : P ≠ Q) (hH : 0 < H) (hc0 : 0 < c0)
    (hfactorPolynomial : P * Q - C H =
      Lagrange.nodal Finset.univ (sixNodeFaceSpectrum beta lam) * (X - C (lam beta)))
    (weights : ℕ → Fin 5 → ℝ) (pivots : ℕ → ℝ)
    (hweights : Tendsto weights atTop (nhds (sixNodeFaceRestriction beta base)))
    (hpivots : Tendsto pivots atTop (nhds (lam gamma)))
    (hpositive : ∀ n i, 0 < weights n i)
    (hweightsSum : ∀ n, ∑ i : Fin 5, weights n i = 1)
    (hrecovery : ∀ n i, weights n i =
      fiveNodeNodalWeight (sixNodeFaceSpectrum beta lam) i *
        (sixNodeFaceSpectrum beta lam i - pivots n) *
          Q.eval (sixNodeFaceSpectrum beta lam i))
    (hpivotsIoo : ∀ n, pivots n ∈ Ioo (lam 1) (lam 2))
    (hcurvature : ∀ t ∈ Icc (lam 1) (lam 2),
      c0 * ((t - lam 1) * (lam 2 - t)) ≤
        fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial (sixNodeFaceSpectrum beta lam) (lam beta))
          H t (lam beta))
    {coeffA coeffMixed f₂ : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x =
        sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
            sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x ^ 2 * coeffA x +
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
            sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x *
            sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x * coeffMixed x +
          x.2 ^ 2 * sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x ^ 2 * f₂ x) :
    coeffA 0 < 0 := by
  let mu := sixNodeFaceSpectrum beta lam
  let wf := sixNodeFaceRestriction beta base
  let chart := fiveNodeProbabilityAffineChart wf
  have hsumFace : ∑ i : Fin 5, wf i = 1 := by
    rw [sum_fin_six_eq_face_of_eq_zero beta base hbaseBeta] at hsum
    exact hsum
  have hchartContinuous : Continuous chart := by
    change Continuous (fun u : FiveNodeProbabilityTangent ↦ wf + u.1)
    exact continuous_const.add
      (LinearMap.ker fiveNodeWeightSumLinear).subtypeL.continuous
  have hchartMass (u : FiveNodeProbabilityTangent) : ∑ i : Fin 5, chart u i = 1 := by
    change ∑ i : Fin 5, (wf i + u.1 i) = 1
    have hu : ∑ i : Fin 5, u.1 i = 0 := by
      simpa [fiveNodeWeightSumLinear] using u.property
    rw [Finset.sum_add_distrib, hsumFace, hu, add_zero]
  let inserted : FiveNodeProbabilityTangent → Fin 6 → ℝ := fun u ↦
    Fin.insertNth beta 0 (chart u)
  have hinserted : Continuous inserted := by
    apply continuous_pi
    intro i
    refine Fin.succAboveCases beta ?_ (fun j ↦ ?_) i
    · simpa only [inserted, Fin.insertNth_apply_same] using
        (continuous_const : Continuous (fun _ : FiveNodeProbabilityTangent ↦ (0 : ℝ)))
    · simpa only [inserted, Fin.insertNth_apply_succAbove, Function.comp_def] using
        (continuous_apply j).comp hchartContinuous
  have hinserted0 : inserted 0 = base := by
    change Fin.insertNth beta 0 (chart 0) = base
    rw [show chart 0 = wf by simp [chart], ← hbaseBeta]
    exact Fin.insertNth_self_removeNth beta base
  have hinsertedMass (u : FiveNodeProbabilityTangent) :
      ∑ i : Fin 6, inserted u i = 1 := by
    dsimp only [inserted]
    rw [Fin.sum_insertNth, hchartMass, zero_add]
  have hface (u : FiveNodeProbabilityTangent) :
      sixNodeFaceRestriction beta (inserted u) = chart u := by
    funext i
    simp [sixNodeFaceRestriction, inserted]
  let lift : FiveNodeProbabilityTangent → SixNodeUpperFaceCoefficientConcreteChart gamma beta :=
    fun u ↦ sixNodeSignedEndpointLowerRawAmbientSource base gamma beta pivot
      hbaseGamma hbaseBeta hgb hgp hbp hsum (inserted u)
  have hlift : Continuous lift :=
    (continuous_sixNodeSignedEndpointLowerRawAmbientSource base gamma beta pivot
      hbaseGamma hbaseBeta hgb hgp hbp hsum).comp hinserted
  have hlift0 : lift 0 = 0 := by
    dsimp only [lift]
    rw [hinserted0]
    exact sixNodeSignedEndpointLowerRawAmbientSource_self
      hbaseGamma hbaseBeta hgb hgp hbp hsum
  have hliftTendsto : Tendsto lift (nhds 0) (nhds 0) := by
    simpa only [hlift0] using hlift.continuousAt.tendsto (x := 0)
  have hliftY (u : FiveNodeProbabilityTangent) : (lift u).2 = 0 := by
    simp only [lift, sixNodeSignedEndpointLowerRawAmbientSource,
      sixNodeSignedEndpointAmbientSource, inserted, Fin.insertNth_apply_same,
      Real.sqrt_zero]
  have hliftWeight (u : FiveNodeProbabilityTangent) (hpos : ∀ i, 0 < chart u i) :
      sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot (lift u) = inserted u := by
    have hnonneg : ∀ i, 0 ≤ inserted u i := by
      intro i
      refine Fin.succAboveCases beta ?_ (fun j ↦ ?_) i
      · simp only [inserted, Fin.insertNth_apply_same, le_refl]
      · simpa only [inserted, Fin.insertNth_apply_succAbove] using (hpos j).le
    have hsourceEq := sixNodeSignedEndpointLowerRawAmbientSource_eq_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hsum (hinsertedMass u)
    have hreconstruct := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hsum (hinsertedMass u)
        (hnonneg gamma) (hnonneg beta)
    change sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
      (sixNodeSignedEndpointLowerRawAmbientSource base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hsum (inserted u)) = inserted u
    rw [hsourceEq]
    exact hreconstruct
  let coefficient := coeffA ∘ lift
  have hcoefficient : ContinuousAt coefficient 0 :=
    hcoeffA.continuousAt.comp_of_eq hlift.continuousAt hlift0
  have hcoefficientNear : ∀ᶠ u in nhds 0, ContinuousAt coefficient u := by
    filter_upwards [hliftTendsto.eventually hcoeffA.eventually_analyticAt] with u hu
    exact hu.continuousAt.comp hlift.continuousAt
  have hfaceTendsto : Tendsto (fun u ↦ (lift u).1) (nhds 0) (nhds 0) := by
    simpa only [Function.comp_def, hlift0, Prod.fst_zero] using
      (continuous_fst.comp hlift).continuousAt.tendsto (x := 0)
  have hfaceGerm := hfaceTendsto.eventually
    (eventually_sixNodeUpperFaceCoefficient_upperFace_physicalIdentities
      hlam hgb hbp hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
        hfixed horder)
  have hfactor : ∀ᶠ u in nhds 0,
      (∀ i, 0 < chart u i) →
        fiveNodeContinuedTransverseQ mu (lam beta)
              (threeStepWeightReturn mu (chart u)) -
            fiveNodeContinuedTransverseQ mu (lam beta) (chart u) =
          fiveNodeContinuedFactorNormalAtCurrentPivot mu (lam beta) (chart u) ^ 2 *
            ((fiveNodeCurrentRecoveryPivot mu (chart u) - lam 1) *
              (lam 2 - fiveNodeCurrentRecoveryPivot mu (chart u))) * coefficient u := by
    filter_upwards [hfaceGerm, hliftTendsto.eventually hdecomp] with u hfg hd
    intro hpos
    have hpoint : ((lift u).1, (0 : ℝ)) = lift u :=
      Prod.ext rfl (hliftY u).symm
    have hwf : sixNodeFaceRestriction beta
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot (lift u)) = chart u := by
      rw [hliftWeight u hpos, hface]
    dsimp only at hfg
    rw [hpoint, hwf] at hfg
    obtain ⟨hsource, hA, hroot⟩ := hfg hpos
    have hdistance : sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot (lift u) =
        (fiveNodeCurrentRecoveryPivot mu (chart u) - lam 1) *
          (lam 2 - fiveNodeCurrentRecoveryPivot mu (chart u)) := by
      unfold sixNodeUpperFaceCoefficientPivotD
      rw [hroot]
    rw [hsource, hA, hdistance, hliftY u] at hd
    simpa only [coefficient, Function.comp_apply, neg_sq, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, add_zero, mul_assoc, mul_left_comm, mul_comm] using hd
  have hnegative := fiveNodeContinuedTransverseQ_recoveredBoundaryCoefficient_neg
    (sixNodeFaceSpectrum_injective hlam beta) hsumFace hP hQ hPQ hH hc0
      hfactorPolynomial (ne_of_gt horder) weights pivots hweights hpivots
        hpositive hweightsSum hrecovery hpivotsIoo (Or.inr hgap)
          hcurvature coefficient hcoefficient hcoefficientNear hfactor
  simpa only [coefficient, Function.comp_apply, hlift0] using hnegative

end

end ProofProject
