module

public import ProofProject.SixNodeOneFaceCoefficientRecoveredDecomposition
public import ProofProject.FiveNodeCurrentNormalSquareCoefficient
public import ProofProject.SixNodeSignedSourceReturnedNormalEndpointCoefficient

@[expose] public section


/-!
# The actual square coefficient on a positive edge

The zero-amplitude face is lifted linearly from the five-node probability
hyperplane. Restriction of the exact six-node decomposition then identifies
its retained-normal coefficient with the five-node curvature.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 10000000

def fiveNodeProbabilityTangent.oneFaceRetained (alpha : Fin 6)
    (u : FiveNodeProbabilityTangent) : sixNodeOneFaceRetainedTangent alpha :=
  ⟨Fin.insertNth alpha 0 u.1, by
    constructor
    · rw [Fin.sum_insertNth, zero_add]
      simpa [fiveNodeWeightSumLinear] using u.property
    · simp⟩

@[simp]
theorem fiveNodeProbabilityTangent.oneFaceRetained_zero (alpha : Fin 6) :
    oneFaceRetained alpha 0 = 0 := by
  apply Subtype.ext
  funext i
  refine Fin.succAboveCases alpha ?_ (fun j ↦ ?_) i <;>
    simp [oneFaceRetained]

theorem fiveNodeProbabilityTangent.continuous_oneFaceRetained (alpha : Fin 6) :
    Continuous (oneFaceRetained alpha) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  refine Fin.succAboveCases alpha ?_ (fun j ↦ ?_) i
  · simp only [Fin.insertNth_apply_same]
    exact continuous_const
  · simp only [Fin.insertNth_apply_succAbove]
    exact (continuous_apply j).comp continuous_subtype_val

@[simp]
theorem sixNodeOneFaceFiveWeight_probabilityLift (base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (u : FiveNodeProbabilityTangent) :
    sixNodeOneFaceFiveWeight base alpha pivot
        (fiveNodeProbabilityTangent.oneFaceRetained alpha u) =
      fiveNodeProbabilityAffineChart (sixNodeFaceRestriction alpha base) u := by
  funext i
  simp [sixNodeOneFaceFiveWeight, sixNodeFaceRestriction, sixNodeOneFaceWeight,
    fiveNodeProbabilityTangent.oneFaceRetained, fiveNodeProbabilityAffineChart]

theorem sixNodeOneFaceCoefficient_recoveredCoefficient_eq_neg_curvature
    (upper : Bool) {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hw0 : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha base i)
    (hsum : ∑ i : Fin 5, sixNodeFaceRestriction alpha base i = 1)
    (heval0 : ∀ i : Fin 5, threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha base) (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hreturn0 : threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha base) = sixNodeFaceRestriction alpha base)
    (horder0 : fiveNodeFaceCoefficientPivotOrder upper (lam alpha)
      (fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha base)))
    {P Q : ℝ[X]} {H theta : ℝ}
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hPQ : P ≠ Q) (hH : 0 < H)
    (hfactorPolynomial : P * Q - C H =
      Lagrange.nodal Finset.univ (sixNodeFaceSpectrum alpha lam) * (X - C (lam alpha)))
    (hrecovery : ∀ i, sixNodeFaceRestriction alpha base i =
      fiveNodeNodalWeight (sixNodeFaceSpectrum alpha lam) i *
        (sixNodeFaceSpectrum alpha lam i - theta) * Q.eval (sixNodeFaceSpectrum alpha lam i))
    (hgap : lam alpha ≠ theta)
    {A M F : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hA : AnalyticAt ℝ A 0)
    (hdecomp : ∀ᶠ p in nhds 0,
      sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot p =
        sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot p ^ 2 * A p +
          p.2 ^ 2 * sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot p *
            sixNodeOneFaceCoefficientRetainedNormal (!upper) lam base alpha pivot p * M p +
          p.2 ^ 2 * sixNodeOneFaceCoefficientRetainedNormal (!upper) lam base alpha pivot p ^ 2 * F p) :
    A 0 = -(fiveNodeMissingRootCurvature P Q
      (fiveNodeCompletedNodalPolynomial (sixNodeFaceSpectrum alpha lam) (lam alpha))
        H theta (lam alpha) / |lam alpha - theta| ^ 3) := by
  let lift : FiveNodeProbabilityTangent → SixNodeOneFaceWeightChartSpace alpha :=
    fun u ↦ (fiveNodeProbabilityTangent.oneFaceRetained alpha u, 0)
  have hlift : Continuous lift :=
    (fiveNodeProbabilityTangent.continuous_oneFaceRetained alpha).prodMk continuous_const
  have hlift0 : lift 0 = 0 := by simp [lift]
  have ht : Tendsto lift (nhds 0) (nhds 0) := by
    simpa only [hlift0] using hlift.continuousAt.tendsto (x := 0)
  have hrt : Tendsto (fiveNodeProbabilityTangent.oneFaceRetained alpha) (nhds 0) (nhds 0) := by
    simpa only [fiveNodeProbabilityTangent.oneFaceRetained_zero] using
      (fiveNodeProbabilityTangent.continuous_oneFaceRetained alpha).continuousAt.tendsto (x := 0)
  have hface := hrt.eventually (eventually_sixNodeOneFaceCoefficient_faceEquations upper
    hlam hap hbaseAlpha hw0 heval0 hreturn0 horder0)
  have hfactor : ∀ᶠ u in nhds (0 : FiveNodeProbabilityTangent),
      fiveNodeContinuedTransverseQ (sixNodeFaceSpectrum alpha lam) (lam alpha)
          (threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
            (fiveNodeProbabilityAffineChart (sixNodeFaceRestriction alpha base) u)) -
        fiveNodeContinuedTransverseQ (sixNodeFaceSpectrum alpha lam) (lam alpha)
          (fiveNodeProbabilityAffineChart (sixNodeFaceRestriction alpha base) u) =
        fiveNodeContinuedFactorNormalAtCurrentPivot (sixNodeFaceSpectrum alpha lam) (lam alpha)
          (fiveNodeProbabilityAffineChart (sixNodeFaceRestriction alpha base) u) ^ 2 * A (lift u) := by
    filter_upwards [hface, ht.eventually hdecomp] with u hu hd
    simp only [sixNodeOneFaceFiveWeight_probabilityLift] at hu
    change sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot
        (fiveNodeProbabilityTangent.oneFaceRetained alpha u, 0) = _ at hd
    rw [hu.2.2.2.1, hu.2.2.2.2] at hd
    simpa only [show (lift u).2 = 0 from rfl,
      zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] using hd
  have hc := fiveNodeContinuedTransverseQ_currentSquareCoefficient_eq_neg_curvature
    (sixNodeFaceSpectrum_injective hlam alpha) (0 : FiveNodeProbabilityTangent)
      (by simpa using hw0) (by simpa using hsum) hP hQ hPQ hH hfactorPolynomial
        (by simpa using hrecovery) hgap (fun u ↦ A (lift u))
          (hA.continuousAt.comp_of_eq hlift.continuousAt hlift0) hfactor
  simpa only [hlift0] using hc

end

end ProofProject
