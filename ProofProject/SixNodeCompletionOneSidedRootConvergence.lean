module

public import ProofProject.SixNodeCompletionPseudoOrbitRecurrence

@[expose] public section


/-!
# Componentwise root convergence for a six-node completion pseudo-orbit

The lobe argument is intrinsically one-sided: absence of left-lobe forcing
selects the lower normal half-line, while absence of right-lobe forcing
selects the upper one.  These adapters therefore use only the barrier for
the root being proved convergent.  The quadratic cross term is paid for by
the available weighted square series of the opposite normal, and
the completion pseudo-orbit contributes only its matching labelled-root
error.
-/

namespace ProofProject

noncomputable section

open Filter Set

namespace SixNodePseudoOrbitFactorSequenceData

/-- If the exact two-block return of the lower labelled root is eventually
oriented in either direction, the summable retraction error is enough to
give finite total variation and convergence.  This endpoint
does not mention a Taylor normal form. -/
theorem lowerRoot_tendsto_of_eventually_oriented_exactReturn
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (horiented :
      (∀ᶠ n in atTop, rhoReturn n ≤ rho n) ∨
        (∀ᶠ n in atTop, rho n ≤ rhoReturn n))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|)) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      ∃ rhoStar : ℝ, rhoStar ∈ Icc (lam 1) (lam 2) ∧
        Tendsto rho atTop (nhds rhoStar) := by
  let main : ℕ → ℝ := fun n ↦ rhoReturn n - rho n
  let error : ℕ → ℝ := fun n ↦ rho (n + 1) - rhoReturn n
  have hrhoClosed (n : ℕ) : rho n ∈ Icc (lam 1) (lam 2) :=
    ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  have hbelow : BddBelow (Set.range rho) := by
    refine ⟨lam 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hrhoClosed n).1
  have habove : BddAbove (Set.range rho) := by
    refine ⟨lam 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hrhoClosed n).2
  have herror : Summable (fun n ↦ |error n|) := by
    simpa [error] using hrootRho
  have hstep (n : ℕ) :
      rho (n + 1) - rho n = main n + error n := by
    dsimp [main, error]
    ring
  have hmain : (∀ᶠ n in atTop, 0 ≤ main n) ∨
      (∀ᶠ n in atTop, main n ≤ 0) := by
    rcases horiented with hdown | hup
    · right
      filter_upwards [hdown] with n hn
      simpa [main] using sub_nonpos.mpr hn
    · left
      filter_upwards [hup] with n hn
      simpa [main] using sub_nonneg.mpr hn
  have hvariation :=
    summable_abs_increment_of_bounded_summable_error_eventually_oriented
      hbelow habove herror hstep hmain
  have hdist : Summable (fun n ↦ dist (rho n) (rho (n + 1))) := by
    simpa [Real.dist_eq, abs_sub_comm] using hvariation
  obtain ⟨rhoStar, hrho⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)
  exact ⟨hvariation, rhoStar,
    isClosed_Icc.mem_of_tendsto hrho (Eventually.of_forall hrhoClosed), hrho⟩

/-- Upper-root version of
`lowerRoot_tendsto_of_eventually_oriented_exactReturn`. -/
theorem upperRoot_tendsto_of_eventually_oriented_exactReturn
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (horiented :
      (∀ᶠ n in atTop, sigmaReturn n ≤ sigma n) ∨
        (∀ᶠ n in atTop, sigma n ≤ sigmaReturn n))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      ∃ sigmaStar : ℝ, sigmaStar ∈ Icc (lam 3) (lam 4) ∧
        Tendsto sigma atTop (nhds sigmaStar) := by
  let main : ℕ → ℝ := fun n ↦ sigmaReturn n - sigma n
  let error : ℕ → ℝ := fun n ↦ sigma (n + 1) - sigmaReturn n
  have hsigmaClosed (n : ℕ) : sigma n ∈ Icc (lam 3) (lam 4) :=
    ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  have hbelow : BddBelow (Set.range sigma) := by
    refine ⟨lam 3, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hsigmaClosed n).1
  have habove : BddAbove (Set.range sigma) := by
    refine ⟨lam 4, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hsigmaClosed n).2
  have herror : Summable (fun n ↦ |error n|) := by
    simpa [error] using hrootSigma
  have hstep (n : ℕ) :
      sigma (n + 1) - sigma n = main n + error n := by
    dsimp [main, error]
    ring
  have hmain : (∀ᶠ n in atTop, 0 ≤ main n) ∨
      (∀ᶠ n in atTop, main n ≤ 0) := by
    rcases horiented with hdown | hup
    · right
      filter_upwards [hdown] with n hn
      simpa [main] using sub_nonpos.mpr hn
    · left
      filter_upwards [hup] with n hn
      simpa [main] using sub_nonneg.mpr hn
  have hvariation :=
    summable_abs_increment_of_bounded_summable_error_eventually_oriented
      hbelow habove herror hstep hmain
  have hdist : Summable (fun n ↦ dist (sigma n) (sigma (n + 1))) := by
    simpa [Real.dist_eq, abs_sub_comm] using hvariation
  obtain ⟨sigmaStar, hsigma⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)
  exact ⟨hvariation, sigmaStar,
    isClosed_Icc.mem_of_tendsto hsigma
      (Eventually.of_forall hsigmaClosed), hsigma⟩

/-- A still smaller exact-algebra consumer: if the incoming and intermediate
lower normals eventually have one common sign, the two signed one-block
increments orient the exact return itself.  No divided remainder, chord
budget, or coefficient bound is needed. -/
theorem lowerRoot_tendsto_of_signedIncrements_and_eventually_commonSign
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {intermediate : IntermediateRootData data}
    (increments : SignedCurrentReturnRootIncrements data intermediate)
    (hcommon :
      ((∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal n) ∧
        (∀ᶠ n in atTop,
          0 ≤ (data.block n).normal1.eval
            (intermediate.rhoIntermediate n))) ∨
      ((∀ᶠ n in atTop, data.lowerIncomingNormal n ≤ 0) ∧
        (∀ᶠ n in atTop,
          (data.block n).normal1.eval
            (intermediate.rhoIntermediate n) ≤ 0)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|)) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      ∃ rhoStar : ℝ, rhoStar ∈ Icc (lam 1) (lam 2) ∧
        Tendsto rho atTop (nhds rhoStar) := by
  apply data.lowerRoot_tendsto_of_eventually_oriented_exactReturn
      (hrootRho := hrootRho)
  rcases hcommon with hpos | hneg
  · left
    filter_upwards [hpos.1, hpos.2] with n hz0 hz1
    have h0 : increments.coefficientRho0 n *
        data.lowerIncomingNormal n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (increments.coefficientRho0_neg n).le hz0
    have h1 : increments.coefficientRho1 n *
        (data.block n).normal1.eval
          (intermediate.rhoIntermediate n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (increments.coefficientRho1_neg n).le hz1
    have hinc : rhoReturn n - rho n =
        increments.coefficientRho0 n * data.lowerIncomingNormal n +
          increments.coefficientRho1 n * (data.block n).normal1.eval
            (intermediate.rhoIntermediate n) := by
      simpa [lowerIncomingNormal] using increments.lower_currentToReturn n
    linarith
  · right
    filter_upwards [hneg.1, hneg.2] with n hz0 hz1
    have h0 : 0 ≤ increments.coefficientRho0 n *
        data.lowerIncomingNormal n :=
      mul_nonneg_of_nonpos_of_nonpos
        (increments.coefficientRho0_neg n).le hz0
    have h1 : 0 ≤ increments.coefficientRho1 n *
        (data.block n).normal1.eval
          (intermediate.rhoIntermediate n) :=
      mul_nonneg_of_nonpos_of_nonpos
        (increments.coefficientRho1_neg n).le hz1
    have hinc : rhoReturn n - rho n =
        increments.coefficientRho0 n * data.lowerIncomingNormal n +
          increments.coefficientRho1 n * (data.block n).normal1.eval
            (intermediate.rhoIntermediate n) := by
      simpa [lowerIncomingNormal] using increments.lower_currentToReturn n
    linarith

/-- Upper-root analogue of
`lowerRoot_tendsto_of_signedIncrements_and_eventually_commonSign`. -/
theorem upperRoot_tendsto_of_signedIncrements_and_eventually_commonSign
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {intermediate : IntermediateRootData data}
    (increments : SignedCurrentReturnRootIncrements data intermediate)
    (hcommon :
      ((∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal n) ∧
        (∀ᶠ n in atTop,
          0 ≤ (data.block n).normal1.eval
            (intermediate.sigmaIntermediate n))) ∨
      ((∀ᶠ n in atTop, data.upperIncomingNormal n ≤ 0) ∧
        (∀ᶠ n in atTop,
          (data.block n).normal1.eval
            (intermediate.sigmaIntermediate n) ≤ 0)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      ∃ sigmaStar : ℝ, sigmaStar ∈ Icc (lam 3) (lam 4) ∧
        Tendsto sigma atTop (nhds sigmaStar) := by
  apply data.upperRoot_tendsto_of_eventually_oriented_exactReturn
      (hrootSigma := hrootSigma)
  rcases hcommon with hpos | hneg
  · right
    filter_upwards [hpos.1, hpos.2] with n hz0 hz1
    have h0 : 0 ≤ increments.coefficientSigma0 n *
        data.upperIncomingNormal n :=
      mul_nonneg (increments.coefficientSigma0_pos n).le hz0
    have h1 : 0 ≤ increments.coefficientSigma1 n *
        (data.block n).normal1.eval
          (intermediate.sigmaIntermediate n) :=
      mul_nonneg (increments.coefficientSigma1_pos n).le hz1
    have hinc : sigmaReturn n - sigma n =
        increments.coefficientSigma0 n * data.upperIncomingNormal n +
          increments.coefficientSigma1 n * (data.block n).normal1.eval
            (intermediate.sigmaIntermediate n) := by
      simpa [upperIncomingNormal] using increments.upper_currentToReturn n
    linarith
  · left
    filter_upwards [hneg.1, hneg.2] with n hz0 hz1
    have h0 : increments.coefficientSigma0 n *
        data.upperIncomingNormal n ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (increments.coefficientSigma0_pos n).le hz0
    have h1 : increments.coefficientSigma1 n *
        (data.block n).normal1.eval
          (intermediate.sigmaIntermediate n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (increments.coefficientSigma1_pos n).le hz1
    have hinc : sigmaReturn n - sigma n =
        increments.coefficientSigma0 n * data.upperIncomingNormal n +
          increments.coefficientSigma1 n * (data.block n).normal1.eval
            (intermediate.sigmaIntermediate n) := by
      simpa [upperIncomingNormal] using increments.upper_currentToReturn n
    linarith

/-- Eventual one-sidedness of the lower incoming normal is the exact
sequence-level input needed for lower-root convergence.  How that
one-sidedness is obtained (a returned-normal barrier, external-mode signs,
or a stronger invariant-region theorem) is left upstream. -/
theorem lowerRoot_tendsto_of_currentReturnRootNormalForm_and_eventually_oneSided
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (normalForm : CurrentReturnRootNormalForm data)
    (honeSided :
      (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal n) ∨
        (∀ᶠ n in atTop, data.lowerIncomingNormal n ≤ 0))
    (hweightedSigma : Summable (fun n ↦
      sixNodeUpperRootGapWeight lam (sigma n) *
        data.upperIncomingNormal n ^ 2))
    {N : ℕ} {C : ℝ}
    (hCoefficientRho : ∀ n, N ≤ n → normalForm.coefficientRho n ≤ 0)
    (hCrossCoeffRho : ∀ n,
      |sixNodeLowerRootGapWeight lam (rho n) *
        normalForm.crossCoeffRho n| ≤ C)
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|)) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      ∃ rhoStar : ℝ, rhoStar ∈ Icc (lam 1) (lam 2) ∧
        Tendsto rho atTop (nhds rhoStar) := by
  let dRho : ℕ → ℝ := fun n ↦ sixNodeLowerRootGapWeight lam (rho n)
  let dSigma : ℕ → ℝ := fun n ↦ sixNodeUpperRootGapWeight lam (sigma n)
  let main : ℕ → ℝ := fun n ↦
    dRho n * normalForm.coefficientRho n * data.lowerIncomingNormal n
  let cross : ℕ → ℝ := fun n ↦
    dRho n * dSigma n * data.upperIncomingNormal n ^ 2 *
      normalForm.crossCoeffRho n
  let error : ℕ → ℝ := fun n ↦ data.lowerRootCoordinateError n
  let totalError : ℕ → ℝ := fun n ↦ cross n + error n
  have hrhoClosed (n : ℕ) : rho n ∈ Icc (lam 1) (lam 2) :=
    ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  have hdSigma (n : ℕ) : 0 ≤ dSigma n :=
    sixNodeUpperRootGapWeight_nonneg
      ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  have hbelow : BddBelow (Set.range rho) := by
    refine ⟨lam 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hrhoClosed n).1
  have habove : BddAbove (Set.range rho) := by
    refine ⟨lam 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hrhoClosed n).2
  have hcrossBound (n : ℕ) :
      |cross n| ≤ C * (dSigma n * data.upperIncomingNormal n ^ 2) := by
    have hweighted : 0 ≤ dSigma n * data.upperIncomingNormal n ^ 2 :=
      mul_nonneg (hdSigma n) (sq_nonneg _)
    calc
      |cross n| =
          |dRho n * normalForm.crossCoeffRho n| *
            (dSigma n * data.upperIncomingNormal n ^ 2) := by
        rw [← abs_of_nonneg hweighted, ← abs_mul]
        congr 2
        dsimp [cross]
        ring
      _ ≤ C * (dSigma n * data.upperIncomingNormal n ^ 2) :=
        mul_le_mul_of_nonneg_right
          (by simpa [dRho] using hCrossCoeffRho n) hweighted
  have hcrossSummable : Summable (fun n ↦ |cross n|) :=
    Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _)
      hcrossBound (hweightedSigma.mul_left C)
  have herrorSummable : Summable (fun n ↦ |error n|) := by
    simpa [error, lowerRootCoordinateError] using hrootRho
  have htotalError : Summable (fun n ↦ |totalError n|) := by
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
      (hcrossSummable.add herrorSummable)
    simpa [totalError] using abs_add_le (cross n) (error n)
  have hstep (n : ℕ) :
      rho (n + 1) - rho n = main n + totalError n := by
    simpa [main, totalError, cross, error, dRho, dSigma, add_assoc] using
      normalForm.lower_crossTime_decomposition n
  have hcoefficient : ∀ᶠ n in atTop,
      dRho n * normalForm.coefficientRho n ≤ 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact mul_nonpos_of_nonneg_of_nonpos
      (sixNodeLowerRootGapWeight_nonneg
        ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩)
      (hCoefficientRho n hn)
  have horiented : (∀ᶠ n in atTop, 0 ≤ main n) ∨
      (∀ᶠ n in atTop, main n ≤ 0) := by
    rcases honeSided with hzpos | hzneg
    · right
      filter_upwards [hcoefficient, hzpos] with n hcoeff hz
      exact mul_nonpos_of_nonpos_of_nonneg hcoeff hz
    · left
      filter_upwards [hcoefficient, hzneg] with n hcoeff hz
      exact mul_nonneg_of_nonpos_of_nonpos hcoeff hz
  have hvariation :=
    summable_abs_increment_of_bounded_summable_error_eventually_oriented
      hbelow habove htotalError hstep horiented
  have hdist : Summable (fun n ↦ dist (rho n) (rho (n + 1))) := by
    simpa [Real.dist_eq, abs_sub_comm] using hvariation
  obtain ⟨rhoStar, hrho⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)
  exact ⟨hvariation, rhoStar,
    isClosed_Icc.mem_of_tendsto hrho (Eventually.of_forall hrhoClosed), hrho⟩

/-- Eventual one-sidedness of the upper incoming normal gives upper-root
convergence, independently of any lower-normal barrier. -/
theorem upperRoot_tendsto_of_currentReturnRootNormalForm_and_eventually_oneSided
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (normalForm : CurrentReturnRootNormalForm data)
    (honeSided :
      (∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal n) ∨
        (∀ᶠ n in atTop, data.upperIncomingNormal n ≤ 0))
    (hweightedRho : Summable (fun n ↦
      sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2))
    {N : ℕ} {C : ℝ}
    (hCoefficientSigma : ∀ n, N ≤ n → 0 ≤ normalForm.coefficientSigma n)
    (hCrossCoeffSigma : ∀ n,
      |sixNodeUpperRootGapWeight lam (sigma n) *
        normalForm.crossCoeffSigma n| ≤ C)
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      ∃ sigmaStar : ℝ, sigmaStar ∈ Icc (lam 3) (lam 4) ∧
        Tendsto sigma atTop (nhds sigmaStar) := by
  let dRho : ℕ → ℝ := fun n ↦ sixNodeLowerRootGapWeight lam (rho n)
  let dSigma : ℕ → ℝ := fun n ↦ sixNodeUpperRootGapWeight lam (sigma n)
  let main : ℕ → ℝ := fun n ↦
    dSigma n * normalForm.coefficientSigma n * data.upperIncomingNormal n
  let cross : ℕ → ℝ := fun n ↦
    dSigma n * dRho n * data.lowerIncomingNormal n ^ 2 *
      normalForm.crossCoeffSigma n
  let error : ℕ → ℝ := fun n ↦ data.upperRootCoordinateError n
  let totalError : ℕ → ℝ := fun n ↦ cross n + error n
  have hsigmaClosed (n : ℕ) : sigma n ∈ Icc (lam 3) (lam 4) :=
    ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  have hdRho (n : ℕ) : 0 ≤ dRho n :=
    sixNodeLowerRootGapWeight_nonneg
      ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  have hbelow : BddBelow (Set.range sigma) := by
    refine ⟨lam 3, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hsigmaClosed n).1
  have habove : BddAbove (Set.range sigma) := by
    refine ⟨lam 4, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hsigmaClosed n).2
  have hcrossBound (n : ℕ) :
      |cross n| ≤ C * (dRho n * data.lowerIncomingNormal n ^ 2) := by
    have hweighted : 0 ≤ dRho n * data.lowerIncomingNormal n ^ 2 :=
      mul_nonneg (hdRho n) (sq_nonneg _)
    calc
      |cross n| =
          |dSigma n * normalForm.crossCoeffSigma n| *
            (dRho n * data.lowerIncomingNormal n ^ 2) := by
        rw [← abs_of_nonneg hweighted, ← abs_mul]
        congr 2
        dsimp [cross]
        ring
      _ ≤ C * (dRho n * data.lowerIncomingNormal n ^ 2) :=
        mul_le_mul_of_nonneg_right
          (by simpa [dSigma] using hCrossCoeffSigma n) hweighted
  have hcrossSummable : Summable (fun n ↦ |cross n|) :=
    Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _)
      hcrossBound (hweightedRho.mul_left C)
  have herrorSummable : Summable (fun n ↦ |error n|) := by
    simpa [error, upperRootCoordinateError] using hrootSigma
  have htotalError : Summable (fun n ↦ |totalError n|) := by
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
      (hcrossSummable.add herrorSummable)
    simpa [totalError] using abs_add_le (cross n) (error n)
  have hstep (n : ℕ) :
      sigma (n + 1) - sigma n = main n + totalError n := by
    simpa [main, totalError, cross, error, dRho, dSigma, add_assoc] using
      normalForm.upper_crossTime_decomposition n
  have hcoefficient : ∀ᶠ n in atTop,
      0 ≤ dSigma n * normalForm.coefficientSigma n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact mul_nonneg
      (sixNodeUpperRootGapWeight_nonneg
        ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩)
      (hCoefficientSigma n hn)
  have horiented : (∀ᶠ n in atTop, 0 ≤ main n) ∨
      (∀ᶠ n in atTop, main n ≤ 0) := by
    rcases honeSided with hzpos | hzneg
    · left
      filter_upwards [hcoefficient, hzpos] with n hcoeff hz
      exact mul_nonneg hcoeff hz
    · right
      filter_upwards [hcoefficient, hzneg] with n hcoeff hz
      exact mul_nonpos_of_nonneg_of_nonpos hcoeff hz
  have hvariation :=
    summable_abs_increment_of_bounded_summable_error_eventually_oriented
      hbelow habove htotalError hstep horiented
  have hdist : Summable (fun n ↦ dist (sigma n) (sigma (n + 1))) := by
    simpa [Real.dist_eq, abs_sub_comm] using hvariation
  obtain ⟨sigmaStar, hsigma⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)
  exact ⟨hvariation, sigmaStar,
    isClosed_Icc.mem_of_tendsto hsigma (Eventually.of_forall hsigmaClosed),
    hsigma⟩

/-- A lower-normal one-crossing barrier gives finite total variation and
convergence of the lower labelled root.  No upper barrier is required. -/
theorem lowerRoot_tendsto_of_currentReturnRootNormalForm_and_externalBarrier
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (recurrence : NonnegativeReturnedNormalRecurrence data)
    (normalForm : CurrentReturnRootNormalForm data)
    {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ data.lowerIncomingNormal n →
      -data.lowerReturnedNormal n ≤ data.lowerIncomingNormalError n)
    (hweightedSigma : Summable (fun n ↦
      sixNodeUpperRootGapWeight lam (sigma n) *
        data.upperIncomingNormal n ^ 2))
    (hCoefficientRho : ∀ n, N ≤ n → normalForm.coefficientRho n ≤ 0)
    (hCrossCoeffRho : ∀ n,
      |sixNodeLowerRootGapWeight lam (rho n) *
        normalForm.crossCoeffRho n| ≤ C)
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|)) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      ∃ rhoStar : ℝ, rhoStar ∈ Icc (lam 1) (lam 2) ∧
        Tendsto rho atTop (nhds rhoStar) := by
  let dRho : ℕ → ℝ := fun n ↦ sixNodeLowerRootGapWeight lam (rho n)
  let dSigma : ℕ → ℝ := fun n ↦ sixNodeUpperRootGapWeight lam (sigma n)
  let forcing : ℕ → ℝ := fun n ↦
    dSigma n * data.upperIncomingNormal n ^ 2 *
      recurrence.forcingCoeffRho n
  let coefficient : ℕ → ℝ := fun n ↦
    dRho n * normalForm.coefficientRho n
  let cross : ℕ → ℝ := fun n ↦
    dRho n * dSigma n * data.upperIncomingNormal n ^ 2 *
      normalForm.crossCoeffRho n
  let error : ℕ → ℝ := fun n ↦ data.lowerRootCoordinateError n
  let budget : ℕ → ℝ := fun n ↦
    dSigma n * data.upperIncomingNormal n ^ 2 + |error n|
  let C' : ℝ := max 1 C
  have hrhoClosed (n : ℕ) : rho n ∈ Icc (lam 1) (lam 2) :=
    ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  have hdSigma (n : ℕ) : 0 ≤ dSigma n :=
    sixNodeUpperRootGapWeight_nonneg
      ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  have hbelow : BddBelow (Set.range rho) := by
    refine ⟨lam 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hrhoClosed n).1
  have habove : BddAbove (Set.range rho) := by
    refine ⟨lam 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hrhoClosed n).2
  have herrorSummable : Summable (fun n ↦ |error n|) := by
    simpa [error, lowerRootCoordinateError] using hrootRho
  have hbudget : Summable budget := by
    exact hweightedSigma.add herrorSummable
  have hbudgetNonneg (n : ℕ) : 0 ≤ budget n :=
    add_nonneg (mul_nonneg (hdSigma n) (sq_nonneg _)) (abs_nonneg _)
  have hC' : 0 ≤ C' := hC.trans (le_max_right 1 C)
  have hcross (n : ℕ) : |cross n| ≤ C' * budget n := by
    have hweighted : 0 ≤ dSigma n * data.upperIncomingNormal n ^ 2 :=
      mul_nonneg (hdSigma n) (sq_nonneg _)
    calc
      |cross n| =
          |dRho n * normalForm.crossCoeffRho n| *
            (dSigma n * data.upperIncomingNormal n ^ 2) := by
        rw [← abs_of_nonneg hweighted, ← abs_mul]
        congr 2
        dsimp [cross]
        ring
      _ ≤ C * (dSigma n * data.upperIncomingNormal n ^ 2) :=
        mul_le_mul_of_nonneg_right
          (by simpa [dRho] using hCrossCoeffRho n) hweighted
      _ ≤ C' * (dSigma n * data.upperIncomingNormal n ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 C) hweighted
      _ ≤ C' * budget n := by
        apply mul_le_mul_of_nonneg_left _ hC'
        exact le_add_of_nonneg_right (abs_nonneg _)
  have herror (n : ℕ) : |error n| ≤ C' * budget n := by
    have hfirst : |error n| ≤ budget n :=
      le_add_of_nonneg_left
        (mul_nonneg (hdSigma n) (sq_nonneg _))
    have hscale : budget n ≤ C' * budget n := by
      have h := mul_le_mul_of_nonneg_right (le_max_left 1 C)
        (hbudgetNonneg n)
      simpa [C'] using h
    exact hfirst.trans hscale
  have hrec (n : ℕ) :
      data.lowerIncomingNormal (n + 1) =
        recurrence.multiplierRho n * data.lowerIncomingNormal n +
          forcing n + data.lowerIncomingNormalError n := by
    simpa [forcing, dSigma, add_assoc] using
      recurrence.lower_crossTime_recurrence n
  have hbarrier (n : ℕ) (hn : N ≤ n)
      (hz : 0 ≤ data.lowerIncomingNormal n) :
      -(recurrence.multiplierRho n * data.lowerIncomingNormal n +
          forcing n) ≤ data.lowerIncomingNormalError n := by
    have h := hbarrierRho n hn hz
    rw [recurrence.lower_returned_recurrence] at h
    simpa [forcing, dSigma] using h
  have hstep (n : ℕ) : rho (n + 1) - rho n =
      coefficient n * data.lowerIncomingNormal n + cross n + error n := by
    simpa [coefficient, cross, error, dRho, dSigma, add_assoc] using
      normalForm.lower_crossTime_decomposition n
  have hcoefficient (n : ℕ) (hn : N ≤ n) : coefficient n ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos
      (sixNodeLowerRootGapWeight_nonneg
        ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩)
      (hCoefficientRho n hn)
  obtain ⟨hvariation, rhoStar, hrho⟩ :=
    robust_oneCrossing_finiteVariation
      (alpha := rho) (z := data.lowerIncomingNormal)
      (multiplier := recurrence.multiplierRho) (forcing := forcing)
      (xi := data.lowerIncomingNormalError) (coefficient := coefficient)
      (cross := cross) (error := error) (budget := budget)
      (N := N) (C := C') hbelow habove hrec hbarrier hbudget
      hcross herror hstep (Or.inr hcoefficient)
  exact ⟨hvariation, rhoStar,
    isClosed_Icc.mem_of_tendsto hrho (Eventually.of_forall hrhoClosed), hrho⟩

/-- The reflected componentwise theorem: an upper-normal barrier alone gives
finite total variation and convergence of the upper labelled root. -/
theorem upperRoot_tendsto_of_currentReturnRootNormalForm_and_externalBarrier
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (recurrence : NonnegativeReturnedNormalRecurrence data)
    (normalForm : CurrentReturnRootNormalForm data)
    {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ data.upperIncomingNormal n →
      -data.upperReturnedNormal n ≤ data.upperIncomingNormalError n)
    (hweightedRho : Summable (fun n ↦
      sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2))
    (hCoefficientSigma : ∀ n, N ≤ n → 0 ≤ normalForm.coefficientSigma n)
    (hCrossCoeffSigma : ∀ n,
      |sixNodeUpperRootGapWeight lam (sigma n) *
        normalForm.crossCoeffSigma n| ≤ C)
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      ∃ sigmaStar : ℝ, sigmaStar ∈ Icc (lam 3) (lam 4) ∧
        Tendsto sigma atTop (nhds sigmaStar) := by
  let dRho : ℕ → ℝ := fun n ↦ sixNodeLowerRootGapWeight lam (rho n)
  let dSigma : ℕ → ℝ := fun n ↦ sixNodeUpperRootGapWeight lam (sigma n)
  let forcing : ℕ → ℝ := fun n ↦
    dRho n * data.lowerIncomingNormal n ^ 2 *
      recurrence.forcingCoeffSigma n
  let coefficient : ℕ → ℝ := fun n ↦
    dSigma n * normalForm.coefficientSigma n
  let cross : ℕ → ℝ := fun n ↦
    dSigma n * dRho n * data.lowerIncomingNormal n ^ 2 *
      normalForm.crossCoeffSigma n
  let error : ℕ → ℝ := fun n ↦ data.upperRootCoordinateError n
  let budget : ℕ → ℝ := fun n ↦
    dRho n * data.lowerIncomingNormal n ^ 2 + |error n|
  let C' : ℝ := max 1 C
  have hsigmaClosed (n : ℕ) : sigma n ∈ Icc (lam 3) (lam 4) :=
    ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  have hdRho (n : ℕ) : 0 ≤ dRho n :=
    sixNodeLowerRootGapWeight_nonneg
      ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  have hbelow : BddBelow (Set.range sigma) := by
    refine ⟨lam 3, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hsigmaClosed n).1
  have habove : BddAbove (Set.range sigma) := by
    refine ⟨lam 4, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hsigmaClosed n).2
  have herrorSummable : Summable (fun n ↦ |error n|) := by
    simpa [error, upperRootCoordinateError] using hrootSigma
  have hbudget : Summable budget := by
    exact hweightedRho.add herrorSummable
  have hbudgetNonneg (n : ℕ) : 0 ≤ budget n :=
    add_nonneg (mul_nonneg (hdRho n) (sq_nonneg _)) (abs_nonneg _)
  have hC' : 0 ≤ C' := hC.trans (le_max_right 1 C)
  have hcross (n : ℕ) : |cross n| ≤ C' * budget n := by
    have hweighted : 0 ≤ dRho n * data.lowerIncomingNormal n ^ 2 :=
      mul_nonneg (hdRho n) (sq_nonneg _)
    calc
      |cross n| =
          |dSigma n * normalForm.crossCoeffSigma n| *
            (dRho n * data.lowerIncomingNormal n ^ 2) := by
        rw [← abs_of_nonneg hweighted, ← abs_mul]
        congr 2
        dsimp [cross]
        ring
      _ ≤ C * (dRho n * data.lowerIncomingNormal n ^ 2) :=
        mul_le_mul_of_nonneg_right
          (by simpa [dSigma] using hCrossCoeffSigma n) hweighted
      _ ≤ C' * (dRho n * data.lowerIncomingNormal n ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 C) hweighted
      _ ≤ C' * budget n := by
        apply mul_le_mul_of_nonneg_left _ hC'
        exact le_add_of_nonneg_right (abs_nonneg _)
  have herror (n : ℕ) : |error n| ≤ C' * budget n := by
    have hfirst : |error n| ≤ budget n :=
      le_add_of_nonneg_left (mul_nonneg (hdRho n) (sq_nonneg _))
    have hscale : budget n ≤ C' * budget n := by
      have h := mul_le_mul_of_nonneg_right (le_max_left 1 C)
        (hbudgetNonneg n)
      simpa [C'] using h
    exact hfirst.trans hscale
  have hrec (n : ℕ) :
      data.upperIncomingNormal (n + 1) =
        recurrence.multiplierSigma n * data.upperIncomingNormal n +
          forcing n + data.upperIncomingNormalError n := by
    simpa [forcing, dRho, add_assoc] using
      recurrence.upper_crossTime_recurrence n
  have hbarrier (n : ℕ) (hn : N ≤ n)
      (hz : 0 ≤ data.upperIncomingNormal n) :
      -(recurrence.multiplierSigma n * data.upperIncomingNormal n +
          forcing n) ≤ data.upperIncomingNormalError n := by
    have h := hbarrierSigma n hn hz
    rw [recurrence.upper_returned_recurrence] at h
    simpa [forcing, dRho] using h
  have hstep (n : ℕ) : sigma (n + 1) - sigma n =
      coefficient n * data.upperIncomingNormal n + cross n + error n := by
    simpa [coefficient, cross, error, dRho, dSigma, add_assoc] using
      normalForm.upper_crossTime_decomposition n
  have hcoefficient (n : ℕ) (hn : N ≤ n) : 0 ≤ coefficient n := by
    exact mul_nonneg
      (sixNodeUpperRootGapWeight_nonneg
        ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩)
      (hCoefficientSigma n hn)
  obtain ⟨hvariation, sigmaStar, hsigma⟩ :=
    robust_oneCrossing_finiteVariation
      (alpha := sigma) (z := data.upperIncomingNormal)
      (multiplier := recurrence.multiplierSigma) (forcing := forcing)
      (xi := data.upperIncomingNormalError) (coefficient := coefficient)
      (cross := cross) (error := error) (budget := budget)
      (N := N) (C := C') hbelow habove hrec hbarrier hbudget
      hcross herror hstep (Or.inl hcoefficient)
  exact ⟨hvariation, sigmaStar,
    isClosed_Icc.mem_of_tendsto hsigma (Eventually.of_forall hsigmaClosed),
    hsigma⟩

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
