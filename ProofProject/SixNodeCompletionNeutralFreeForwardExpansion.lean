module

public import ProofProject.GeometricForwardExpansion
public import ProofProject.SixNodeCompletionCurrentReturnRootNormalForm

@[expose] public section


/-!
# Six-node neutral-free closure from fixed returned-normal expansion

This is the quotient-free sequence consumer for the geometric completion
regime.  It asks only for a fixed lower expansion factor on each positive
incoming-normal half-line.  In particular, it never chooses a returned-normal
multiplier at a point where the incoming normal vanishes.
-/

namespace ProofProject

noncomputable section

open Filter Set

namespace SixNodePseudoOrbitFactorSequenceData

/-- The current/return root normal form and fixed positive-half-line expansion
close both root coordinates under geometrically decaying cross-time normal
errors. -/
theorem
    roots_tendsto_of_uniformCurrentReturnRootNormalForm_and_forwardExpansion
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (uniform : UniformCurrentReturnRootNormalForm hord data)
    {C B theta m : ℝ}
    (hC : 0 ≤ C)
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hthetaM : theta < m)
    (hForwardRho : ∀ n, 0 ≤ data.lowerIncomingNormal n →
      m * data.lowerIncomingNormal n ≤ data.lowerReturnedNormal n)
    (hForwardSigma : ∀ n, 0 ≤ data.upperIncomingNormal n →
      m * data.upperIncomingNormal n ≤ data.upperReturnedNormal n)
    (hIncomingRho : ∀ n,
      |data.lowerIncomingNormalError n| ≤ C * theta ^ n)
    (hIncomingSigma : ∀ n,
      |data.upperIncomingNormalError n| ≤ C * theta ^ n)
    (hCoefficientRhoBound : ∀ n,
      |sixNodeLowerRootGapWeight lam (rho n) *
          uniform.normalForm.coefficientRho n| ≤ B)
    (hCoefficientSigmaBound : ∀ n,
      |sixNodeUpperRootGapWeight lam (sigma n) *
          uniform.normalForm.coefficientSigma n| ≤ B)
    (hweightedRho : Summable (fun n ↦
      sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2))
    (hweightedSigma : Summable (fun n ↦
      sixNodeUpperRootGapWeight lam (sigma n) *
        data.upperIncomingNormal n ^ 2))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hrootSigma : Summable
      (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      ∃ rhoStar sigmaStar : ℝ,
        rhoStar ∈ Icc (lam 1) (lam 2) ∧
        sigmaStar ∈ Icc (lam 3) (lam 4) ∧
        Tendsto rho atTop (nhds rhoStar) ∧
        Tendsto sigma atTop (nhds sigmaStar) := by
  let dRho : ℕ → ℝ := fun n ↦ sixNodeLowerRootGapWeight lam (rho n)
  let dSigma : ℕ → ℝ := fun n ↦ sixNodeUpperRootGapWeight lam (sigma n)
  let coefficientRho : ℕ → ℝ := fun n ↦
    dRho n * uniform.normalForm.coefficientRho n
  let coefficientSigma : ℕ → ℝ := fun n ↦
    dSigma n * uniform.normalForm.coefficientSigma n
  let crossRho : ℕ → ℝ := fun n ↦
    (dRho n * uniform.normalForm.crossCoeffRho n) *
      (dSigma n * data.upperIncomingNormal n ^ 2)
  let crossSigma : ℕ → ℝ := fun n ↦
    (dSigma n * uniform.normalForm.crossCoeffSigma n) *
      (dRho n * data.lowerIncomingNormal n ^ 2)
  let rootErrorRho : ℕ → ℝ := fun n ↦ rho (n + 1) - rhoReturn n
  let rootErrorSigma : ℕ → ℝ := fun n ↦ sigma (n + 1) - sigmaReturn n
  let errorRho : ℕ → ℝ := fun n ↦ crossRho n + rootErrorRho n
  let errorSigma : ℕ → ℝ := fun n ↦ crossSigma n + rootErrorSigma n
  have hrhoBelow : BddBelow (Set.range rho) := by
    refine ⟨lam 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (data.root0 n).2.1.1.le
  have hrhoAbove : BddAbove (Set.range rho) := by
    refine ⟨lam 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (data.root0 n).2.1.2.le
  have hsigmaBelow : BddBelow (Set.range sigma) := by
    refine ⟨lam 3, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (data.root0 n).2.2.1.le
  have hsigmaAbove : BddAbove (Set.range sigma) := by
    refine ⟨lam 4, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (data.root0 n).2.2.2.le
  obtain ⟨crossBound, hcrossBound, hcrossRhoBound, hcrossSigmaBound⟩ :=
    uniform.exists_gapWeightedCrossCoeff_bound
  have hcrossRhoSummable : Summable (fun n ↦ |crossRho n|) := by
    have hmajor : Summable (fun n ↦
        crossBound * (dSigma n * data.upperIncomingNormal n ^ 2)) := by
      simpa only [dSigma] using hweightedSigma.mul_left crossBound
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
      hmajor
    have hbudget : 0 ≤ dSigma n * data.upperIncomingNormal n ^ 2 :=
      mul_nonneg
        (sixNodeUpperRootGapWeight_pos (data.root0 n).2.2).le
        (sq_nonneg _)
    dsimp only [crossRho]
    rw [abs_mul, abs_of_nonneg hbudget]
    exact mul_le_mul_of_nonneg_right (hcrossRhoBound n) hbudget
  have hcrossSigmaSummable : Summable (fun n ↦ |crossSigma n|) := by
    have hmajor : Summable (fun n ↦
        crossBound * (dRho n * data.lowerIncomingNormal n ^ 2)) := by
      simpa only [dRho] using hweightedRho.mul_left crossBound
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
      hmajor
    have hbudget : 0 ≤ dRho n * data.lowerIncomingNormal n ^ 2 :=
      mul_nonneg
        (sixNodeLowerRootGapWeight_pos (data.root0 n).2.1).le
        (sq_nonneg _)
    dsimp only [crossSigma]
    rw [abs_mul, abs_of_nonneg hbudget]
    exact mul_le_mul_of_nonneg_right (hcrossSigmaBound n) hbudget
  have herrorRho : Summable (fun n ↦ |errorRho n|) := by
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
      (hcrossRhoSummable.add hrootRho)
    exact abs_add_le _ _
  have herrorSigma : Summable (fun n ↦ |errorSigma n|) := by
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
      (hcrossSigmaSummable.add hrootSigma)
    exact abs_add_le _ _
  have hstepRho (n : ℕ) :
      rho (n + 1) - rho n =
        coefficientRho n * data.lowerIncomingNormal n + errorRho n := by
    have hcurrent := uniform.normalForm.lower_currentToReturn n
    calc
      rho (n + 1) - rho n =
          (rhoReturn n - rho n) + (rho (n + 1) - rhoReturn n) := by ring
      _ = coefficientRho n * data.lowerIncomingNormal n + errorRho n := by
        rw [hcurrent]
        dsimp [coefficientRho, errorRho, crossRho, rootErrorRho,
          dRho, dSigma]
        ring
  have hstepSigma (n : ℕ) :
      sigma (n + 1) - sigma n =
        coefficientSigma n * data.upperIncomingNormal n + errorSigma n := by
    have hcurrent := uniform.normalForm.upper_currentToReturn n
    calc
      sigma (n + 1) - sigma n =
          (sigmaReturn n - sigma n) + (sigma (n + 1) - sigmaReturn n) := by ring
      _ = coefficientSigma n * data.upperIncomingNormal n + errorSigma n := by
        rw [hcurrent]
        dsimp [coefficientSigma, errorSigma, crossSigma, rootErrorSigma,
          dRho, dSigma]
        ring
  have hcoefficientRho (n : ℕ) : coefficientRho n ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos
      (sixNodeLowerRootGapWeight_pos (data.root0 n).2.1).le
      ((uniform.coefficientRho_le n).trans
        (neg_nonpos.mpr uniform.lowerRate_pos.le))
  have hcoefficientSigma (n : ℕ) : 0 ≤ coefficientSigma n := by
    exact mul_nonneg
      (sixNodeUpperRootGapWeight_pos (data.root0 n).2.2).le
      (uniform.upperRate_pos.le.trans (uniform.coefficientSigma_ge n))
  have hrecRho (n : ℕ) :
      data.lowerIncomingNormal (n + 1) =
        data.lowerReturnedNormal n + data.lowerIncomingNormalError n := by
    rw [lowerIncomingNormalError]
    ring
  have hrecSigma (n : ℕ) :
      data.upperIncomingNormal (n + 1) =
        data.upperReturnedNormal n + data.upperIncomingNormalError n := by
    rw [upperIncomingNormalError]
    ring
  obtain ⟨hrhoVariation, rhoStar, hrho⟩ :=
    finiteVariation_of_geometric_error_forwardExpansion
      (alpha := rho) (normal := data.lowerIncomingNormal)
      (returned := data.lowerReturnedNormal)
      (xi := data.lowerIncomingNormalError)
      (coefficient := coefficientRho) (error := errorRho)
      hC htheta0 htheta1 hthetaM hrhoBelow hrhoAbove
      hrecRho hForwardRho hIncomingRho herrorRho hstepRho
      (by simpa only [coefficientRho, dRho] using hCoefficientRhoBound)
      (Or.inr hcoefficientRho)
  obtain ⟨hsigmaVariation, sigmaStar, hsigma⟩ :=
    finiteVariation_of_geometric_error_forwardExpansion
      (alpha := sigma) (normal := data.upperIncomingNormal)
      (returned := data.upperReturnedNormal)
      (xi := data.upperIncomingNormalError)
      (coefficient := coefficientSigma) (error := errorSigma)
      hC htheta0 htheta1 hthetaM hsigmaBelow hsigmaAbove
      hrecSigma hForwardSigma hIncomingSigma herrorSigma hstepSigma
      (by simpa only [coefficientSigma, dSigma] using
        hCoefficientSigmaBound)
      (Or.inl hcoefficientSigma)
  have hrhoStar : rhoStar ∈ Icc (lam 1) (lam 2) :=
    isClosed_Icc.mem_of_tendsto hrho
      (Eventually.of_forall fun n ↦
        ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩)
  have hsigmaStar : sigmaStar ∈ Icc (lam 3) (lam 4) :=
    isClosed_Icc.mem_of_tendsto hsigma
      (Eventually.of_forall fun n ↦
        ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩)
  exact ⟨hrhoVariation, hsigmaVariation, rhoStar, sigmaStar,
    hrhoStar, hsigmaStar, hrho, hsigma⟩

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
