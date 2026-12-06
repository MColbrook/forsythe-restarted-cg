module

public import ProofProject.SixNodeCompletionAdaptedQuotientDynamicEnergy
public import ProofProject.SixNodeExternalMovingRootFiniteMassContinuation
public import ProofProject.SixNodeCompletionMovingPhysicalQCluster

@[expose] public section


/-!
# Sequence-level product bounds with dynamic energy

This file contains the small algebraic adapters that turn bounded analytic
coefficients and remainders into the increment hypotheses of
the factored product estimates.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

/-- A bounded quadratic coefficient and a tail-sized remainder give the required tail-sized transverse increment. -/
theorem abs_exceptional_qIncrement_le_tail_of_faceCoefficientRemainder
    {v q qPlus f₂ remainder T B C : ℝ}
    (hv : 0 ≤ v) (hT : 0 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hvq : v * q ^ 2 ≤ T)
    (hf₂ : |f₂| ≤ B) (hremainder : |remainder| ≤ C * T)
    (hincrement : qPlus - q = v * q ^ 2 * f₂ + remainder) :
    |qPlus - q| ≤ (B + C) * T := by
  have hquadratic : |v * q ^ 2 * f₂| ≤ B * T := by
    rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_pow, sq_abs]
    calc
      v * q ^ 2 * |f₂| ≤ T * B :=
        mul_le_mul hvq hf₂ (abs_nonneg f₂) hT
      _ = B * T := by ring
  rw [hincrement]
  calc
    |v * q ^ 2 * f₂ + remainder| ≤
        |v * q ^ 2 * f₂| + |remainder| := abs_add_le _ _
    _ ≤ B * T + C * T := add_le_add hquadratic hremainder
    _ = (B + C) * T := by ring

/-- Upper completion wrapper for the preceding scalar estimate. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.eventually_upperExceptionalQIncrement_le_of_faceCoefficientRemainder
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf₂ : ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (hremainder : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n| ≤
        C * sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n) :
    ∀ᶠ n in atTop,
      |factorData.upperExceptionalPhysicalQ (n + 1) -
          factorData.upperExceptionalPhysicalQ n| ≤
        (B + C) * sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n := by
  filter_upwards [hf₂, hremainder] with n hf₂n hrem
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let q := factorData.upperExceptionalPhysicalQ n
  let qPlus := factorData.upperExceptionalPhysicalQ (n + 1)
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let d := sixNodeUpperExceptionalPivotDissipation
    (orderedCompletionSpectrum hlam completion hcard) rho n
  have hv : 0 ≤ v := by
    dsimp only [v, sixNodeUpperExceptionalOmittedMass]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 4 |>.le
  have hd : 0 ≤ d := factorData.upperExceptionalPivotDissipation_nonnegative n
  have hE : 0 ≤ E := by
    dsimp only [E, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hT : 0 ≤ sixNodeUpperExceptionalTailEnergy
      hlam completion hcard N factorData n := by
    unfold sixNodeUpperExceptionalTailEnergy
    positivity
  have hvq : v * q ^ 2 ≤ sixNodeUpperExceptionalTailEnergy
      hlam completion hcard N factorData n := by
    unfold sixNodeUpperExceptionalTailEnergy
    dsimp only [v, q, d, E]
    nlinarith [mul_nonneg hd
      (sq_nonneg (factorData.upperExceptionalPhysicalA n)), hE]
  apply abs_exceptional_qIncrement_le_tail_of_faceCoefficientRemainder
    hv hT hB hC hvq hf₂n hrem
  dsimp only [qPlus, q, v,
    sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder]
  ring

/-- Reflected completion wrapper. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.eventually_lowerExceptionalQIncrement_le_of_faceCoefficientRemainder
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf₂ : ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (hremainder : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n| ≤
        C * sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n) :
    ∀ᶠ n in atTop,
      |factorData.lowerExceptionalPhysicalQ (n + 1) -
          factorData.lowerExceptionalPhysicalQ n| ≤
        (B + C) * sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n := by
  filter_upwards [hf₂, hremainder] with n hf₂n hrem
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  let q := factorData.lowerExceptionalPhysicalQ n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let d := sixNodeLowerExceptionalPivotDissipation
    (orderedCompletionSpectrum hlam completion hcard) sigma n
  have hv : 0 ≤ v := by
    dsimp only [v, sixNodeLowerExceptionalOmittedMass]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 1 |>.le
  have hd : 0 ≤ d := factorData.lowerExceptionalPivotDissipation_nonnegative n
  have hE : 0 ≤ E := by
    dsimp only [E, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hT : 0 ≤ sixNodeLowerExceptionalTailEnergy
      hlam completion hcard N factorData n := by
    unfold sixNodeLowerExceptionalTailEnergy
    positivity
  have hvq : v * q ^ 2 ≤ sixNodeLowerExceptionalTailEnergy
      hlam completion hcard N factorData n := by
    unfold sixNodeLowerExceptionalTailEnergy
    dsimp only [v, q, d, E]
    nlinarith [mul_nonneg hd
      (sq_nonneg (factorData.lowerExceptionalPhysicalA n)), hE]
  apply abs_exceptional_qIncrement_le_tail_of_faceCoefficientRemainder
    hv hT hB hC hvq hf₂n hrem
  dsimp only [q, v, sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder]
  ring

/-! ## Uniform absolute control of the actual external first variation -/

/-- On the actual upper exceptional completion tail, the whole external
linear term in exceptional-face coefficient is bounded in absolute value by one fixed multiple of
the outside mass. Compactness is used only after passing to the smallest
closed tube on which the moving-root chart is regular. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalExternalSourceSum_abs_le_outside
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      lam k < orderedCompletionSpectrum hlam completion hcard 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i| ≤
        B * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let K := sixNodeCompletionZeroExternalMovingClusterSet
    hlam completion hcard N sigma
  let U : Set (SixNodeExternalReturnPoint iota) :=
    {p | SixNodeExternalReturnedMovingPhysicalQRegular mu lam p}
  obtain ⟨_, hupperOuter⟩ :=
    factorData.actualOuterMovingResponses hblock hnonzero
  have hlaw := factorData.upperMovingClusterConormalLaw_of_outerFaceResponse
    hblock hnonzero hside hupperOuter
  have hsigma (n : ℕ) : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  have hKcompact : IsCompact K :=
    isCompact_sixNodeCompletionZeroExternalMovingClusterSet
      hlam hnonzero completion hcard N sigma hsigma
  have hKne : K.Nonempty :=
    sixNodeCompletionZeroExternalMovingClusterSet_nonempty
      hlam hnonzero completion hcard N sigma hsigma
  have hU : IsOpen U := by
    simpa only [U, mu] using
      isOpen_sixNodeExternalReturnedMovingPhysicalQRegular mu lam
        (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective
  have hKU : K ⊆ U := by
    intro p hp
    exact sixNodeCompletionZeroExternalMovingCluster_physicalQRegular
      hlam hblock hnonzero completion hcard N sigma hp
  obtain ⟨delta, L, hdelta, hL, htubeU, hderiv⟩ :=
    IsCompact.exists_cthickening_external_jointMap_derivative_abs_bound
      (sixNodeExternalReturnedMovingUpperSourceJoint mu lam)
      hKcompact hKne hU hKU
      (continuousOn_sixNodeExternalReturnedMovingUpperSourceJoint_fderiv_apply
        lam (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective (fun _ hp ↦ hp))
  have hbox := completion.eventually_externalMovingBox_mem_cluster_cthickening
    hlam hblock hnonzero hcard N sigma hsigma hdelta
  let B := L
  have hB : 0 ≤ B := hL
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbox] with n hn
  let E := sixNodeCompletionExternalMass completion (N + n)
  have hE (i : iota) : 0 ≤ E i := by
    exact sixNodeCompletionExternalMass_nonneg completion (N + n) i
  have hbase :
      ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n),
        (0 : iota → ℝ)) ∈ Metric.cthickening delta K := by
    exact hn 0 (fun i ↦ ⟨le_rfl, by simpa [E] using hE i⟩)
  have hcoeff (i : iota) :
      |sixNodeUpperExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i| ≤ B := by
    unfold sixNodeUpperExceptionalExternalSourceCoefficient
    exact hderiv _ hbase i
  calc
    |∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i * E i| ≤
        ∑ i, |sixNodeUpperExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i * E i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, B * E i := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hE i)]
      exact mul_le_mul_of_nonneg_right (hcoeff i) (hE i)
    _ = B * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
      rw [← Finset.mul_sum]
      simpa [E] using congrArg (fun x ↦ B * x)
        (sum_sixNodeCompletionExternalMass completion (N + n))

/-- Reflected absolute external-linear bound on the lower exceptional
completion tail. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalExternalSourceSum_abs_le_outside
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      orderedCompletionSpectrum hlam completion hcard 2 < lam k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i| ≤
        B * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let K := sixNodeCompletionZeroExternalMovingClusterSet
    hlam completion hcard N rho
  let U : Set (SixNodeExternalReturnPoint iota) :=
    {p | SixNodeExternalReturnedMovingPhysicalQRegular mu lam p}
  obtain ⟨hlowerOuter, _⟩ :=
    factorData.actualOuterMovingResponses hblock hnonzero
  have hlaw := factorData.lowerMovingClusterConormalLaw_of_outerFaceResponse
    hblock hnonzero hside hlowerOuter
  have hrho (n : ℕ) : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  have hKcompact : IsCompact K :=
    isCompact_sixNodeCompletionZeroExternalMovingClusterSet
      hlam hnonzero completion hcard N rho hrho
  have hKne : K.Nonempty :=
    sixNodeCompletionZeroExternalMovingClusterSet_nonempty
      hlam hnonzero completion hcard N rho hrho
  have hU : IsOpen U := by
    simpa only [U, mu] using
      isOpen_sixNodeExternalReturnedMovingPhysicalQRegular mu lam
        (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective
  have hKU : K ⊆ U := by
    intro p hp
    exact sixNodeCompletionZeroExternalMovingCluster_physicalQRegular
      hlam hblock hnonzero completion hcard N rho hp
  obtain ⟨delta, L, hdelta, hL, htubeU, hderiv⟩ :=
    IsCompact.exists_cthickening_external_jointMap_derivative_abs_bound
      (sixNodeExternalReturnedMovingLowerSourceJoint mu lam)
      hKcompact hKne hU hKU
      (continuousOn_sixNodeExternalReturnedMovingLowerSourceJoint_fderiv_apply
        lam (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective (fun _ hp ↦ hp))
  have hbox := completion.eventually_externalMovingBox_mem_cluster_cthickening
    hlam hblock hnonzero hcard N rho hrho hdelta
  let B := L
  have hB : 0 ≤ B := hL
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbox] with n hn
  let E := sixNodeCompletionExternalMass completion (N + n)
  have hE (i : iota) : 0 ≤ E i := by
    exact sixNodeCompletionExternalMass_nonneg completion (N + n) i
  have hbase :
      ((orderedCompletionRetraction hlam completion hcard (N + n), rho n),
        (0 : iota → ℝ)) ∈ Metric.cthickening delta K := by
    exact hn 0 (fun i ↦ ⟨le_rfl, by simpa [E] using hE i⟩)
  have hcoeff (i : iota) :
      |sixNodeLowerExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i| ≤ B := by
    unfold sixNodeLowerExceptionalExternalSourceCoefficient
    exact hderiv _ hbase i
  calc
    |∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i * E i| ≤
        ∑ i, |sixNodeLowerExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i * E i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, B * E i := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hE i)]
      exact mul_le_mul_of_nonneg_right (hcoeff i) (hE i)
    _ = B * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
      rw [← Finset.mul_sum]
      simpa [E] using congrArg (fun x ↦ B * x)
        (sum_sixNodeCompletionExternalMass completion (N + n))

/-- Scalar absolute-value assembly for the exact splitting. -/
theorem abs_intrinsic_sub_external_add_taylor_le_tail
    {intrinsic external taylor E T Ci B A : ℝ}
    (hE : 0 ≤ E) (hET : E ≤ T) (hEOne : E ≤ 1)
    (hCi : 0 ≤ Ci) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hintrinsic : |intrinsic| ≤ Ci * T)
    (hexternal : |external| ≤ B * E)
    (htaylor : |taylor| ≤ A * E ^ 2) :
    |intrinsic - external + taylor| ≤ (Ci + B + A) * T := by
  have hEsq : E ^ 2 ≤ E := by nlinarith
  have hBT : B * E ≤ B * T :=
    mul_le_mul_of_nonneg_left hET hB
  have hAT : A * E ^ 2 ≤ A * T :=
    mul_le_mul_of_nonneg_left (hEsq.trans hET) hA
  calc
    |intrinsic - external + taylor| ≤
        |intrinsic - external| + |taylor| := abs_add_le _ _
    _ ≤ (|intrinsic| + |external|) + |taylor| := by
      gcongr
      simpa [sub_eq_add_neg] using abs_add_le intrinsic (-external)
    _ ≤ (Ci * T + B * E) + A * E ^ 2 := by gcongr
    _ ≤ (Ci * T + B * T) + A * T := by gcongr
    _ = (Ci + B + A) * T := by ring

/-- The actual upper external chart and its quadratic Taylor estimate reduce
the full remainder to the intrinsic zero-external source
bound alone. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalFaceCoefficientQIncrementRemainder_abs_le_tail_of_intrinsic
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) {Ci : ℝ} (hCi : 0 ≤ Ci)
    (hintrinsic : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n| ≤
        Ci * sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      lam k < orderedCompletionSpectrum hlam completion hcard 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n| ≤
        C * sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n := by
  obtain ⟨B, hB, hexternal⟩ :=
    factorData.exists_eventually_upperExceptionalExternalSourceSum_abs_le_outside
      hlam hblock hnonzero completion hcard hside
  obtain ⟨_c0, A, _hc0, hA, _hsigned, htaylor⟩ :=
    factorData.exists_eventually_upperExceptionalActualExternalFields
      hlam hblock hnonzero completion hcard hneutral hside
  let E : ℕ → ℝ := fun n ↦
    weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))
  have hE0 : Tendsto E atTop (nhds 0) := by
    have hraw := completion.even_outside_summable.tendsto_atTop_zero
    have hshift := hraw.comp (tendsto_add_atTop_nat N)
    simpa [E, Function.comp_def, Nat.add_comm] using hshift
  have hEOne : ∀ᶠ n in atTop, E n ≤ 1 :=
    (eventually_abs_le_one_of_tendsto_zero hE0).mono
      fun n hn ↦ (le_abs_self (E n)).trans hn
  let C := Ci + B + A
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hintrinsic, hexternal, htaylor, hEOne] with n hi he ht hsmall
  have hEnonneg : 0 ≤ E n := by
    dsimp only [E, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hET : E n ≤ sixNodeUpperExceptionalTailEnergy
      hlam completion hcard N factorData n := by
    unfold sixNodeUpperExceptionalTailEnergy
    have hd := factorData.upperExceptionalPivotDissipation_nonnegative n
    have hv : 0 ≤ sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n := by
      simpa [sixNodeUpperExceptionalOmittedMass,
        sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) 4 |>.le
    dsimp only [E]
    nlinarith [mul_nonneg hd
      (sq_nonneg (factorData.upperExceptionalPhysicalA n)),
      mul_nonneg hv (sq_nonneg (factorData.upperExceptionalPhysicalQ n))]
  rw [factorData.upperExceptionalFaceCoefficientQIncrementRemainder_eq_intrinsic_sub_external_add
    hlam completion hcard f₂ n]
  exact abs_intrinsic_sub_external_add_taylor_le_tail
    hEnonneg hET hsmall hCi hB hA hi he ht

/-- Reflected reduction of the full lower remainder to its intrinsic
zero-external source bound. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalFaceCoefficientQIncrementRemainder_abs_le_tail_of_intrinsic
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) {Ci : ℝ} (hCi : 0 ≤ Ci)
    (hintrinsic : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n| ≤
        Ci * sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      orderedCompletionSpectrum hlam completion hcard 2 < lam k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n| ≤
        C * sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n := by
  obtain ⟨B, hB, hexternal⟩ :=
    factorData.exists_eventually_lowerExceptionalExternalSourceSum_abs_le_outside
      hlam hblock hnonzero completion hcard hside
  obtain ⟨_c0, A, _hc0, hA, _hsigned, htaylor⟩ :=
    factorData.exists_eventually_lowerExceptionalActualExternalFields
      hlam hblock hnonzero completion hcard hneutral hside
  let E : ℕ → ℝ := fun n ↦
    weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))
  have hE0 : Tendsto E atTop (nhds 0) := by
    have hraw := completion.even_outside_summable.tendsto_atTop_zero
    have hshift := hraw.comp (tendsto_add_atTop_nat N)
    simpa [E, Function.comp_def, Nat.add_comm] using hshift
  have hEOne : ∀ᶠ n in atTop, E n ≤ 1 :=
    (eventually_abs_le_one_of_tendsto_zero hE0).mono
      fun n hn ↦ (le_abs_self (E n)).trans hn
  let C := Ci + B + A
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hintrinsic, hexternal, htaylor, hEOne] with n hi he ht hsmall
  have hEnonneg : 0 ≤ E n := by
    dsimp only [E, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hET : E n ≤ sixNodeLowerExceptionalTailEnergy
      hlam completion hcard N factorData n := by
    unfold sixNodeLowerExceptionalTailEnergy
    have hd := factorData.lowerExceptionalPivotDissipation_nonnegative n
    have hv : 0 ≤ sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n := by
      simpa [sixNodeLowerExceptionalOmittedMass,
        sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) 1 |>.le
    dsimp only [E]
    nlinarith [mul_nonneg hd
      (sq_nonneg (factorData.lowerExceptionalPhysicalA n)),
      mul_nonneg hv (sq_nonneg (factorData.lowerExceptionalPhysicalQ n))]
  rw [factorData.lowerExceptionalFaceCoefficientQIncrementRemainder_eq_intrinsic_sub_external_add
    hlam completion hcard f₂ n]
  exact abs_intrinsic_sub_external_add_taylor_le_tail
    hEnonneg hET hsmall hCi hB hA hi he ht

/-! ## adapted quotient with the additive omitted-mass update -/

/-- The change-of-`kappa` product needs no multiplicative estimate
`vPlus = O(v)`. The additive update is enough, because
every term in its expansion is already one of the five components of the
factored envelope. Here `a` and `q` denote absolute values. -/
theorem exceptional_adaptedQuotient_kappa_change_product_le_of_additive_next_bounds
    {v d a q E T F dk vPlus qPlus D Ck Cv Cq : ℝ}
    (hv : 0 ≤ v) (hd : 0 ≤ d) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hE : 0 ≤ E) (hT : 0 ≤ T) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (hvOne : v ≤ 1) (haOne : a ≤ 1) (hqOne : q ≤ 1)
    (hTOne : T ≤ 1) (hdD : d ≤ D)
    (hTleS : T ≤ (D + 2) * (a + q + E))
    (hCk : 0 ≤ Ck) (hCv : 0 ≤ Cv) (hCq : 0 ≤ Cq)
    (hvT : v * T ≤ F)
    (hvdAq : v * d * (a * q) ≤ F)
    (hvSqQSq : v ^ 2 * q ^ 2 ≤ F)
    (hqT : q * T ≤ F)
    (hST : (a + q + E) * T ≤ F)
    (hdk : |dk| ≤ Ck * (d * a + v * q + T))
    (hvPlus : |vPlus| ≤
      v + Cv * (v * q + v * d * a + T))
    (hqPlus : |qPlus| ≤ q + Cq * T) :
    |dk| * |vPlus| * |qPlus| ≤
      (Ck * (3 + Cq * (D + 2) + Cv * (4 * D + 5) +
        Cv * Cq * (D ^ 2 + 5 * D + 5))) * F := by
  let x := d * a + v * q + T
  let yAux := v * q + v * d * a + T
  let s := a + q + E
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hyAux : 0 ≤ yAux := by dsimp only [yAux]; positivity
  have hdaD : d * a ≤ D := by
    calc
      d * a ≤ d * 1 := mul_le_mul_of_nonneg_left haOne hd
      _ = d := mul_one d
      _ ≤ D := hdD
  have hvqOne : v * q ≤ 1 := by
    calc
      v * q ≤ 1 * 1 := mul_le_mul hvOne hqOne hq (by norm_num)
      _ = 1 := one_mul 1
  have hxvq : x * v * q ≤ 3 * F := by
    have hTvq : T * v * q ≤ F := by
      calc
        T * v * q = (v * T) * q := by ring
        _ ≤ F * 1 := mul_le_mul hvT hqOne hq hF
        _ = F := mul_one F
    calc
      x * v * q = v * d * (a * q) + v ^ 2 * q ^ 2 + T * v * q := by
        dsimp only [x]
        ring
      _ ≤ F + F + F := by gcongr
      _ = 3 * F := by ring
  have hxvT : x * v * T ≤ (D + 2) * F := by
    have hda : d * a * v * T ≤ D * F := by
      calc
        d * a * v * T = (d * a) * (v * T) := by ring
        _ ≤ D * F := mul_le_mul hdaD hvT
          (mul_nonneg hv hT) hD
    have hvq : v * q * v * T ≤ F := by
      calc
        v * q * v * T = (v * q) * (v * T) := by ring
        _ ≤ 1 * F := mul_le_mul hvqOne hvT
          (mul_nonneg hv hT) (by norm_num)
        _ = F := one_mul F
    have hTvT : T * v * T ≤ F := by
      calc
        T * v * T = (v * T) * T := by ring
        _ ≤ F * 1 := mul_le_mul hvT hTOne hT hF
        _ = F := mul_one F
    calc
      x * v * T = d * a * v * T + v * q * v * T + T * v * T := by
        dsimp only [x]
        ring
      _ ≤ D * F + F + F := by gcongr
      _ = (D + 2) * F := by ring
  have hxTq : x * T * q ≤ (D + 2) * F := by
    have hda : d * a * T * q ≤ D * F := by
      calc
        d * a * T * q = (d * a) * (q * T) := by ring
        _ ≤ D * F := mul_le_mul hdaD hqT
          (mul_nonneg hq hT) hD
    have hvq : v * q * T * q ≤ F := by
      calc
        v * q * T * q = (v * q) * (q * T) := by ring
        _ ≤ 1 * F := mul_le_mul hvqOne hqT
          (mul_nonneg hq hT) (by norm_num)
        _ = F := one_mul F
    have hTq : T * T * q ≤ F := by
      calc
        T * T * q = (q * T) * T := by ring
        _ ≤ F * 1 := mul_le_mul hqT hTOne hT hF
        _ = F := mul_one F
    calc
      x * T * q = d * a * T * q + v * q * T * q + T * T * q := by
        dsimp only [x]
        ring
      _ ≤ D * F + F + F := by gcongr
      _ = (D + 2) * F := by ring
  have hxleS : x ≤ (2 * D + 3) * s := by
    have has : a ≤ s := by dsimp only [s]; linarith
    have hqs : q ≤ s := by dsimp only [s]; linarith
    have hdA : d * a ≤ D * s := by
      exact (mul_le_mul hdD has ha hD)
    have hvQ : v * q ≤ s := by
      calc
        v * q ≤ 1 * q := mul_le_mul hvOne le_rfl hq (by norm_num)
        _ = q := one_mul q
        _ ≤ s := hqs
    calc
      x = d * a + v * q + T := rfl
      _ ≤ D * s + s + (D + 2) * s := by gcongr
      _ = (2 * D + 3) * s := by ring
  have hxT2 : x * T ^ 2 ≤ (2 * D + 3) * F := by
    have hcoef : 0 ≤ 2 * D + 3 := by positivity
    have hT2 : T ^ 2 ≤ T := by nlinarith
    calc
      x * T ^ 2 ≤ ((2 * D + 3) * s) * T ^ 2 :=
        mul_le_mul_of_nonneg_right hxleS (sq_nonneg T)
      _ ≤ ((2 * D + 3) * s) * T :=
        mul_le_mul_of_nonneg_left hT2 (mul_nonneg hcoef hs)
      _ = (2 * D + 3) * (s * T) := by ring
      _ ≤ (2 * D + 3) * F :=
        mul_le_mul_of_nonneg_left (by simpa only [s] using hST) hcoef
  have hyAuxLe : yAux ≤ (D + 1) * v + T := by
    have hvq : v * q ≤ v := by
      calc
        v * q ≤ v * 1 := mul_le_mul_of_nonneg_left hqOne hv
        _ = v := mul_one v
    have hvda : v * d * a ≤ D * v := by
      calc
        v * d * a = v * (d * a) := by ring
        _ ≤ v * D := mul_le_mul_of_nonneg_left hdaD hv
        _ = D * v := by ring
    dsimp only [yAux]
    linarith
  have hxyq : x * yAux * q ≤ (4 * D + 5) * F := by
    have hxq : 0 ≤ x * q := mul_nonneg hx hq
    calc
      x * yAux * q ≤ x * ((D + 1) * v + T) * q := by gcongr
      _ = (D + 1) * (x * v * q) + x * T * q := by ring
      _ ≤ (D + 1) * (3 * F) + (D + 2) * F := by
        gcongr
      _ = (4 * D + 5) * F := by ring
  have hxyT : x * yAux * T ≤ (D ^ 2 + 5 * D + 5) * F := by
    have hxT : 0 ≤ x * T := mul_nonneg hx hT
    calc
      x * yAux * T ≤ x * ((D + 1) * v + T) * T := by gcongr
      _ = (D + 1) * (x * v * T) + x * T ^ 2 := by ring
      _ ≤ (D + 1) * ((D + 2) * F) + (2 * D + 3) * F := by
        gcongr
      _ = (D ^ 2 + 5 * D + 5) * F := by ring
  have hinside :
      x * v * q + Cq * (x * v * T) + Cv * (x * yAux * q) +
          Cv * Cq * (x * yAux * T) ≤
        (3 + Cq * (D + 2) + Cv * (4 * D + 5) +
          Cv * Cq * (D ^ 2 + 5 * D + 5)) * F := by
    calc
      x * v * q + Cq * (x * v * T) + Cv * (x * yAux * q) +
          Cv * Cq * (x * yAux * T) ≤
        3 * F + Cq * ((D + 2) * F) +
          Cv * ((4 * D + 5) * F) +
          Cv * Cq * ((D ^ 2 + 5 * D + 5) * F) := by gcongr
      _ = (3 + Cq * (D + 2) + Cv * (4 * D + 5) +
          Cv * Cq * (D ^ 2 + 5 * D + 5)) * F := by ring
  calc
    |dk| * |vPlus| * |qPlus| ≤
        (Ck * x) * (v + Cv * yAux) * (q + Cq * T) := by
      dsimp only [x, yAux]
      gcongr
    _ = Ck * (x * v * q + Cq * (x * v * T) +
          Cv * (x * yAux * q) + Cv * Cq * (x * yAux * T)) := by ring
    _ ≤ Ck * ((3 + Cq * (D + 2) + Cv * (4 * D + 5) +
          Cv * Cq * (D ^ 2 + 5 * D + 5)) * F) :=
      mul_le_mul_of_nonneg_left hinside hCk
    _ = (Ck * (3 + Cq * (D + 2) + Cv * (4 * D + 5) +
          Cv * Cq * (D ^ 2 + 5 * D + 5))) * F := by ring

/-- The remainder gives precisely the additive next-mass
bound used by the preceding product lemma. -/
theorem abs_vPlus_le_additive_of_adaptedQuotient_remainder
    {v vPlus ell d a q T Cr L : ℝ}
    (hv : 0 ≤ v) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (hCr : 0 ≤ Cr) (hL : 0 ≤ L) (hell : |ell| ≤ L)
    (hremainder : |vPlus - v - v * ell * q| ≤
      Cr * (v * d * |a| + T)) :
    |vPlus| ≤
      v + (L + Cr) * (v * |q| + v * d * |a| + T) := by
  have hlinear : |v * ell * q| ≤ L * (v * |q|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hv]
    calc
      v * |ell| * |q| ≤ v * L * |q| := by gcongr
      _ = L * (v * |q|) := by ring
  have hvda : 0 ≤ v * d * |a| := by positivity
  have hvq : 0 ≤ v * |q| := by positivity
  have hcombine :
      L * (v * |q|) + Cr * (v * d * |a| + T) ≤
        (L + Cr) * (v * |q| + v * d * |a| + T) := by
    nlinarith [mul_nonneg hL hvda, mul_nonneg hL hT,
      mul_nonneg hCr hvq]
  calc
    |vPlus| = |v + v * ell * q + (vPlus - v - v * ell * q)| := by
      congr 1
      ring
    _ ≤ |v| + |v * ell * q| + |vPlus - v - v * ell * q| := by
      calc
        |v + v * ell * q + (vPlus - v - v * ell * q)| ≤
            |v + v * ell * q| + |vPlus - v - v * ell * q| :=
          abs_add_le _ _
        _ ≤ (|v| + |v * ell * q|) +
            |vPlus - v - v * ell * q| := by
          gcongr
          exact abs_add_le _ _
    _ = v + |v * ell * q| + |vPlus - v - v * ell * q| := by
      rw [abs_of_nonneg hv]
    _ ≤ v + (L * (v * |q|) + Cr * (v * d * |a| + T)) := by
      nlinarith [hlinear, hremainder]
    _ ≤ v + (L + Cr) * (v * |q| + v * d * |a| + T) := by
      linarith

/-- A tail-sized increment gives the corresponding next-state bound. -/
theorem abs_qPlus_le_of_increment_le_tail
    {q qPlus T Cq : ℝ} (hCq : 0 ≤ Cq)
    (hincrement : |qPlus - q| ≤ Cq * T) :
    |qPlus| ≤ |q| + Cq * T := by
  calc
    |qPlus| = |q + (qPlus - q)| := by congr 1 <;> ring
    _ ≤ |q| + |qPlus - q| := abs_add_le _ _
    _ ≤ |q| + Cq * T := by gcongr

/-- The remainder bound itself supplies the coarse omitted-mass
increment required by the fixed-product algebra. -/
theorem abs_exceptional_vIncrement_le_linear_of_adaptedQuotientRemainder
    {v vPlus ell d a q E Cr L D : ℝ}
    (hv : 0 ≤ v) (hvOne : v ≤ 1)
    (hd : 0 ≤ d) (hdD : d ≤ D) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (haOne : |a| ≤ 1) (hqOne : |q| ≤ 1)
    (hCr : 0 ≤ Cr) (hL : 0 ≤ L) (hell : |ell| ≤ L)
    (hremainder : |vPlus - v - v * ell * q| ≤
      Cr * (v * d * |a| + (d * a ^ 2 + v * q ^ 2 + E))) :
    |vPlus - v| ≤
      (L + Cr * (2 * D + 2)) * (|a| + |q| + E) := by
  let S := |a| + |q| + E
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have haSq : a ^ 2 ≤ |a| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg a]
  have hqSq : q ^ 2 ≤ |q| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg q]
  have hvdA : v * d * |a| ≤ D * |a| := by
    calc
      v * d * |a| ≤ 1 * D * |a| := by gcongr
      _ = D * |a| := by ring
  have hda : d * a ^ 2 ≤ D * |a| := by
    exact mul_le_mul hdD haSq (sq_nonneg a) hD
  have hvq : v * q ^ 2 ≤ |q| := by
    calc
      v * q ^ 2 ≤ 1 * |q| :=
        mul_le_mul hvOne hqSq (sq_nonneg q) (by norm_num)
      _ = |q| := one_mul _
  have hsource :
      v * d * |a| + (d * a ^ 2 + v * q ^ 2 + E) ≤
        (2 * D + 2) * S := by
    calc
      v * d * |a| + (d * a ^ 2 + v * q ^ 2 + E) ≤
          D * |a| + (D * |a| + |q| + E) := by gcongr
      _ = 2 * D * |a| + |q| + E := by ring
      _ ≤ (2 * D + 2) * S := by
        dsimp only [S]
        nlinarith [mul_nonneg hD (abs_nonneg q), mul_nonneg hD hE,
          abs_nonneg a, abs_nonneg q]
  have hlinear : |v * ell * q| ≤ L * S := by
    rw [abs_mul, abs_mul, abs_of_nonneg hv]
    calc
      v * |ell| * |q| ≤ 1 * L * |q| := by gcongr
      _ = L * |q| := by ring
      _ ≤ L * S := by
        apply mul_le_mul_of_nonneg_left _ hL
        dsimp only [S]
        nlinarith [abs_nonneg a, hE]
  have hrem : |vPlus - v - v * ell * q| ≤
      Cr * ((2 * D + 2) * S) := by
    exact hremainder.trans (mul_le_mul_of_nonneg_left hsource hCr)
  exact calc
    |vPlus - v| = |v * ell * q + (vPlus - v - v * ell * q)| := by
      congr 1
      ring
    _ ≤ |v * ell * q| + |vPlus - v - v * ell * q| :=
      abs_add_le _ _
    _ ≤ L * S + Cr * ((2 * D + 2) * S) := add_le_add hlinear hrem
    _ = (L + Cr * (2 * D + 2)) * (|a| + |q| + E) := by
      dsimp only [S]
      ring

/-- Actual upper omitted-mass increment bound obtained from the dynamic
estimate. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalOmittedMassIncrement_le_linear
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4))) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n| ≤
        Cv * (|factorData.upperExceptionalPhysicalA n| +
          |factorData.upperExceptionalPhysicalQ n| +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let D := (mu 2 - mu 1) ^ 2
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨Cr, hCr, hrem⟩ :=
    factorData.exists_eventually_upperExceptional_dynamicVIncrementRemainder_le
      hlam hblock hnonzero completion hcard
  have hellT := factorData.tendsto_upperExceptionalDynamicEnergySlope
    hlam hblock completion hcard hsigma
  obtain ⟨L, hL, hell⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hellT
  have ha0 : Tendsto factorData.upperExceptionalPhysicalA atTop (nhds 0) := by
    change Tendsto (fun n ↦ -factorData.lowerIncomingNormal n)
      atTop (nhds 0)
    simpa only [neg_zero] using
      (factorData.lowerIncomingNormal_tendsto_zero
        hlam hblock hnonzero completion hcard).neg
  have hq0 := factorData.upperExceptionalPhysicalQ_tendsto_zero_of_completion
    hlam hblock hnonzero completion hcard
  have haOne := eventually_abs_le_one_of_tendsto_zero ha0
  have hqOne := eventually_abs_le_one_of_tendsto_zero hq0
  let Cv := L + Cr * (2 * D + 2)
  have hCv : 0 ≤ Cv := by dsimp only [Cv]; positivity
  refine ⟨Cv, hCv, ?_⟩
  filter_upwards [hrem, hell, haOne, hqOne] with n hremn helln han hqn
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let vPlus := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N (n + 1)
  let d := sixNodeUpperExceptionalPivotDissipation mu rho n
  let a := factorData.upperExceptionalPhysicalA n
  let q := factorData.upperExceptionalPhysicalQ n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  have hv : 0 ≤ v := by
    dsimp only [v, sixNodeUpperExceptionalOmittedMass]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 4 |>.le
  have hvOne : v ≤ 1 := by
    have hw (i : Fin 6) :
        0 ≤ orderedCompletionRetraction hlam completion hcard (N + n) i := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) i |>.le
    have hsum : ∑ i : Fin 6,
        orderedCompletionRetraction hlam completion hcard (N + n) i = 1 := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_sum (0 : Fin 4)
    dsimp only [v, sixNodeUpperExceptionalOmittedMass]
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ 4)
  have hd : 0 ≤ d := factorData.upperExceptionalPivotDissipation_nonnegative n
  have hdD : d ≤ D := by
    simpa only [d, D, mu] using
      factorData.upperExceptionalPivotDissipation_le_fixedGap_sq n
  have hE : 0 ≤ E := by
    dsimp only [E, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h := abs_exceptional_vIncrement_le_linear_of_adaptedQuotientRemainder
    (v := v) (vPlus := vPlus)
    (ell := sixNodeUpperExceptionalDynamicEnergySlope
      hlam completion hcard factorData n)
    (d := d) (a := a) (q := q) (E := E)
    (Cr := Cr) (L := L) (D := D)
    hv hvOne hd hdD hD hE han hqn hCr hL helln
    (by simpa only [sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder,
      sixNodeUpperExceptionalTailEnergy, vPlus, v, d, a, q, E, mu]
      using hremn)
  simpa only [vPlus, v, a, q, E, Cv] using h

/-- Reflected actual omitted-mass increment bound. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalOmittedMassIncrement_le_linear
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1))) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n| ≤
        Cv * (|factorData.lowerExceptionalPhysicalA n| +
          |factorData.lowerExceptionalPhysicalQ n| +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let D := (mu 4 - mu 3) ^ 2
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨Cr, hCr, hrem⟩ :=
    factorData.exists_eventually_lowerExceptional_dynamicVIncrementRemainder_le
      hlam hblock hnonzero completion hcard
  have hellT := factorData.tendsto_lowerExceptionalDynamicEnergySlope
    hlam hblock completion hcard hrho
  obtain ⟨L, hL, hell⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hellT
  have ha0 : Tendsto factorData.lowerExceptionalPhysicalA atTop (nhds 0) := by
    change Tendsto (fun n ↦ -factorData.upperIncomingNormal n)
      atTop (nhds 0)
    simpa only [neg_zero] using
      (factorData.upperIncomingNormal_tendsto_zero
        hlam hblock hnonzero completion hcard).neg
  have hq0 := factorData.lowerExceptionalPhysicalQ_tendsto_zero_of_completion
    hlam hblock hnonzero completion hcard
  have haOne := eventually_abs_le_one_of_tendsto_zero ha0
  have hqOne := eventually_abs_le_one_of_tendsto_zero hq0
  let Cv := L + Cr * (2 * D + 2)
  have hCv : 0 ≤ Cv := by dsimp only [Cv]; positivity
  refine ⟨Cv, hCv, ?_⟩
  filter_upwards [hrem, hell, haOne, hqOne] with n hremn helln han hqn
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  let vPlus := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N (n + 1)
  let d := sixNodeLowerExceptionalPivotDissipation mu sigma n
  let a := factorData.lowerExceptionalPhysicalA n
  let q := factorData.lowerExceptionalPhysicalQ n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  have hv : 0 ≤ v := by
    dsimp only [v, sixNodeLowerExceptionalOmittedMass]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 1 |>.le
  have hvOne : v ≤ 1 := by
    have hw (i : Fin 6) :
        0 ≤ orderedCompletionRetraction hlam completion hcard (N + n) i := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) i |>.le
    have hsum : ∑ i : Fin 6,
        orderedCompletionRetraction hlam completion hcard (N + n) i = 1 := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_sum (0 : Fin 4)
    dsimp only [v, sixNodeLowerExceptionalOmittedMass]
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ 1)
  have hd : 0 ≤ d := factorData.lowerExceptionalPivotDissipation_nonnegative n
  have hdD : d ≤ D := by
    simpa only [d, D, mu] using
      factorData.lowerExceptionalPivotDissipation_le_fixedGap_sq n
  have hE : 0 ≤ E := by
    dsimp only [E, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h := abs_exceptional_vIncrement_le_linear_of_adaptedQuotientRemainder
    (v := v) (vPlus := vPlus)
    (ell := sixNodeLowerExceptionalDynamicEnergySlope
      hlam completion hcard factorData n)
    (d := d) (a := a) (q := q) (E := E)
    (Cr := Cr) (L := L) (D := D)
    hv hvOne hd hdD hD hE han hqn hCr hL helln
    (by simpa only [sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder,
      sixNodeLowerExceptionalTailEnergy, vPlus, v, d, a, q, E, mu]
      using hremn)
  simpa only [vPlus, v, a, q, E, Cv] using h

/-- Once the upper remainder is tail-sized, all three
fixed-`kappa` products in follow with the dynamic coefficient. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalDynamicAdaptedQuotientFixedProduct_of_faceCoefficientRemainder
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (f₂ : ℕ → ℝ) {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf₂ : ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (hqRemainder : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n| ≤
        C * sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData
            (sixNodeUpperExceptionalDynamicEnergySlope
              hlam completion hcard factorData) n| *
            |factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| ≤
      K * sixNodeUpperExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n := by
  obtain ⟨Cr, hCr, hvRemainder⟩ :=
    factorData.exists_eventually_upperExceptional_dynamicVIncrementRemainder_le
      hlam hblock hnonzero completion hcard
  have hqIncrement :=
    factorData.eventually_upperExceptionalQIncrement_le_of_faceCoefficientRemainder
      hlam completion hcard f₂ hB hC hf₂ hqRemainder
  obtain ⟨Cv, hCv, hvIncrement⟩ :=
    factorData.exists_eventually_upperExceptionalOmittedMassIncrement_le_linear
      hlam hblock hnonzero completion hcard hsigma
  let K := 2 * Cr + (B + C) + Cv * (B + C)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  simpa only [K] using
    factorData.eventually_upperExceptionalAdaptedQuotient_fixedProduct_of_sourceBounds
      hlam completion hcard
      (sixNodeUpperExceptionalDynamicEnergySlope
        hlam completion hcard factorData)
      hCr (add_nonneg hB hC) hCv hvRemainder hqIncrement hvIncrement

/-- Reflected fixed-product assembly. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalDynamicAdaptedQuotientFixedProduct_of_faceCoefficientRemainder
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (f₂ : ℕ → ℝ) {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf₂ : ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (hqRemainder : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n| ≤
        C * sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData
            (sixNodeLowerExceptionalDynamicEnergySlope
              hlam completion hcard factorData) n| *
            |factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| ≤
      K * sixNodeLowerExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n := by
  obtain ⟨Cr, hCr, hvRemainder⟩ :=
    factorData.exists_eventually_lowerExceptional_dynamicVIncrementRemainder_le
      hlam hblock hnonzero completion hcard
  have hqIncrement :=
    factorData.eventually_lowerExceptionalQIncrement_le_of_faceCoefficientRemainder
      hlam completion hcard f₂ hB hC hf₂ hqRemainder
  obtain ⟨Cv, hCv, hvIncrement⟩ :=
    factorData.exists_eventually_lowerExceptionalOmittedMassIncrement_le_linear
      hlam hblock hnonzero completion hcard hrho
  let K := 2 * Cr + (B + C) + Cv * (B + C)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  simpa only [K] using
    factorData.eventually_lowerExceptionalAdaptedQuotient_fixedProduct_of_sourceBounds
      hlam completion hcard
      (sixNodeLowerExceptionalDynamicEnergySlope
        hlam completion hcard factorData)
      hCr (add_nonneg hB hC) hCv hvRemainder hqIncrement hvIncrement

/-- The actual upper product follows from the local adapted
coefficient increment and the remainder. In particular no
multiplicative next-omitted-mass hypothesis is used. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalDynamicAdaptedQuotientKappaChangeProduct_of_faceCoefficientRemainder
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (f₂ kappa : ℕ → ℝ) {B C Ck : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hCk : 0 ≤ Ck)
    (hf₂ : ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (hqRemainder : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n| ≤
        C * sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n)
    (hkappaIncrement : ∀ᶠ n in atTop,
      |kappa (n + 1) - kappa n| ≤
        Ck * (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n| +
          sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            |factorData.upperExceptionalPhysicalQ n| +
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |kappa (n + 1) - kappa n| *
          |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
        K * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let D := (mu 2 - mu 1) ^ 2
  obtain ⟨Cr, hCr, hvRemainder⟩ :=
    factorData.exists_eventually_upperExceptional_dynamicVIncrementRemainder_le
      hlam hblock hnonzero completion hcard
  have hellT := factorData.tendsto_upperExceptionalDynamicEnergySlope
    hlam hblock completion hcard hsigma
  obtain ⟨L, hL, hell⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hellT
  have hqIncrement :=
    factorData.eventually_upperExceptionalQIncrement_le_of_faceCoefficientRemainder
      hlam completion hcard f₂ hB hC hf₂ hqRemainder
  have ha0 : Tendsto factorData.upperExceptionalPhysicalA atTop (nhds 0) := by
    change Tendsto (fun n ↦ -factorData.lowerIncomingNormal n)
      atTop (nhds 0)
    simpa only [neg_zero] using
      (factorData.lowerIncomingNormal_tendsto_zero
        hlam hblock hnonzero completion hcard).neg
  have hq0 := factorData.upperExceptionalPhysicalQ_tendsto_zero_of_completion
    hlam hblock hnonzero completion hcard
  have hT0 : Tendsto (sixNodeUpperExceptionalTailEnergy
      hlam completion hcard N factorData) atTop (nhds 0) :=
    (factorData.upperExceptionalTailEnergy_summable
      hlam hblock completion hcard hsigma).tendsto_atTop_zero
  have haOne := eventually_abs_le_one_of_tendsto_zero ha0
  have hqOne := eventually_abs_le_one_of_tendsto_zero hq0
  have hTOne : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalTailEnergy
        hlam completion hcard N factorData n ≤ 1 :=
    (eventually_abs_le_one_of_tendsto_zero hT0).mono
      fun n hn ↦ (le_abs_self _).trans hn
  let Cv := L + Cr
  let Cq := B + C
  let K := Ck * (3 + Cq * (D + 2) + Cv * (4 * D + 5) +
    Cv * Cq * (D ^ 2 + 5 * D + 5))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hCv : 0 ≤ Cv := add_nonneg hL hCr
  have hCq : 0 ≤ Cq := add_nonneg hB hC
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hvRemainder, hell, hqIncrement, hkappaIncrement,
    haOne, hqOne, hTOne] with n hvRem hellN hqInc hkInc haN hqN hTN
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let vPlus := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N (n + 1)
  let d := sixNodeUpperExceptionalPivotDissipation mu rho n
  let a := factorData.upperExceptionalPhysicalA n
  let q := factorData.upperExceptionalPhysicalQ n
  let qPlus := factorData.upperExceptionalPhysicalQ (n + 1)
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let T := sixNodeUpperExceptionalTailEnergy
    hlam completion hcard N factorData n
  let F := sixNodeUpperExceptionalFactoredProductEnvelope
    hlam completion hcard N factorData n
  have hv : 0 ≤ v := by
    dsimp only [v, sixNodeUpperExceptionalOmittedMass]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 4 |>.le
  have hvOne : v ≤ 1 := by
    have hw (i : Fin 6) :
        0 ≤ orderedCompletionRetraction hlam completion hcard (N + n) i := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) i |>.le
    have hsum : ∑ i : Fin 6,
        orderedCompletionRetraction hlam completion hcard (N + n) i = 1 := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_sum (0 : Fin 4)
    dsimp only [v, sixNodeUpperExceptionalOmittedMass]
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ 4)
  have hd : 0 ≤ d := by
    dsimp only [d]
    exact factorData.upperExceptionalPivotDissipation_nonnegative n
  have hdD : d ≤ D := by
    simpa only [d, D, mu] using
      factorData.upperExceptionalPivotDissipation_le_fixedGap_sq n
  have hE : 0 ≤ E := by
    dsimp only [E, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hT : 0 ≤ T := by
    dsimp only [T]
    exact factorData.upperExceptionalTailEnergy_nonnegative
      hlam completion hcard n
  have hc := exceptional_productEnvelope_factored_envelope_component_bounds
    (v := v) (d := d) (a := a) (q := q) (E := E) hv hd hE
  have hc' :
      0 ≤ T ∧ 0 ≤ F ∧ v * T ≤ F ∧
      v * d * |a * q| ≤ F ∧ v ^ 2 * q ^ 2 ≤ F ∧
      |q| * T ≤ F ∧ (|a| + |q| + E) * T ≤ F := by
    simpa only [T, F, v, d, a, q, E,
      sixNodeUpperExceptionalTailEnergy,
      sixNodeUpperExceptionalFactoredProductEnvelope] using hc
  have hTleS : T ≤ (D + 2) * (|a| + |q| + E) := by
    have haSq : a ^ 2 ≤ |a| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg a]
    have hqSq : q ^ 2 ≤ |q| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg q]
    have hda : d * a ^ 2 ≤ D * |a| :=
      mul_le_mul hdD haSq (sq_nonneg a) hD
    have hvq : v * q ^ 2 ≤ |q| := by
      calc
        v * q ^ 2 ≤ 1 * |q| :=
          mul_le_mul hvOne hqSq (sq_nonneg q) (by norm_num)
        _ = |q| := one_mul _
    have hDcoef : D ≤ D + 2 := by linarith
    have hOneCoef : (1 : ℝ) ≤ D + 2 := by linarith
    have haCoeff : D * |a| ≤ (D + 2) * |a| :=
      mul_le_mul_of_nonneg_right hDcoef (abs_nonneg a)
    have hqCoeff : |q| ≤ (D + 2) * |q| := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hOneCoef (abs_nonneg q)
    have hECoeff : E ≤ (D + 2) * E := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hOneCoef hE
    change d * a ^ 2 + v * q ^ 2 + E ≤
      (D + 2) * (|a| + |q| + E)
    calc
      d * a ^ 2 + v * q ^ 2 + E ≤ D * |a| + |q| + E := by
        gcongr
      _ ≤ (D + 2) * |a| + (D + 2) * |q| + (D + 2) * E :=
        add_le_add (add_le_add haCoeff hqCoeff) hECoeff
      _ = (D + 2) * (|a| + |q| + E) := by ring
  have hvPlusBound : |vPlus| ≤
      v + Cv * (v * |q| + v * d * |a| + T) := by
    apply abs_vPlus_le_additive_of_adaptedQuotient_remainder
      hv hd hT hCr hL hellN
    simpa only [vPlus, v, d, a, q, T,
      sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder,
      sixNodeUpperExceptionalTailEnergy, mu] using hvRem
  have hqPlusBound : |qPlus| ≤ |q| + Cq * T := by
    apply abs_qPlus_le_of_increment_le_tail hCq
    simpa only [qPlus, q, Cq, T] using hqInc
  have hkInc' : |kappa (n + 1) - kappa n| ≤
      Ck * (d * |a| + v * |q| + T) := by
    simpa only [d, a, v, q, T, mu] using hkInc
  have hchange :=
    exceptional_adaptedQuotient_kappa_change_product_le_of_additive_next_bounds
      hv hd (abs_nonneg a) (abs_nonneg q) hE hT hc'.2.1 hD
      hvOne haN hqN hTN hdD hTleS hCk hCv hCq
      hc'.2.2.1
      (by simpa only [abs_mul] using hc'.2.2.2.1)
      (by simpa only [sq_abs] using hc'.2.2.2.2.1)
      hc'.2.2.2.2.2.1 hc'.2.2.2.2.2.2
      hkInc' hvPlusBound hqPlusBound
  simpa only [vPlus, qPlus, F, K] using hchange

/-- Reflected lower-face product from the local adapted coefficient
increment and the remainder. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalDynamicAdaptedQuotientKappaChangeProduct_of_faceCoefficientRemainder
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (f₂ kappa : ℕ → ℝ) {B C Ck : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hCk : 0 ≤ Ck)
    (hf₂ : ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (hqRemainder : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n| ≤
        C * sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n)
    (hkappaIncrement : ∀ᶠ n in atTop,
      |kappa (n + 1) - kappa n| ≤
        Ck * (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n| +
          sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            |factorData.lowerExceptionalPhysicalQ n| +
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |kappa (n + 1) - kappa n| *
          |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
        K * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let D := (mu 4 - mu 3) ^ 2
  obtain ⟨Cr, hCr, hvRemainder⟩ :=
    factorData.exists_eventually_lowerExceptional_dynamicVIncrementRemainder_le
      hlam hblock hnonzero completion hcard
  have hellT := factorData.tendsto_lowerExceptionalDynamicEnergySlope
    hlam hblock completion hcard hrho
  obtain ⟨L, hL, hell⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hellT
  have hqIncrement :=
    factorData.eventually_lowerExceptionalQIncrement_le_of_faceCoefficientRemainder
      hlam completion hcard f₂ hB hC hf₂ hqRemainder
  have ha0 : Tendsto factorData.lowerExceptionalPhysicalA atTop (nhds 0) := by
    change Tendsto (fun n ↦ -factorData.upperIncomingNormal n)
      atTop (nhds 0)
    simpa only [neg_zero] using
      (factorData.upperIncomingNormal_tendsto_zero
        hlam hblock hnonzero completion hcard).neg
  have hq0 := factorData.lowerExceptionalPhysicalQ_tendsto_zero_of_completion
    hlam hblock hnonzero completion hcard
  have hT0 : Tendsto (sixNodeLowerExceptionalTailEnergy
      hlam completion hcard N factorData) atTop (nhds 0) :=
    (factorData.lowerExceptionalTailEnergy_summable
      hlam hblock completion hcard hrho).tendsto_atTop_zero
  have haOne := eventually_abs_le_one_of_tendsto_zero ha0
  have hqOne := eventually_abs_le_one_of_tendsto_zero hq0
  have hTOne : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalTailEnergy
        hlam completion hcard N factorData n ≤ 1 :=
    (eventually_abs_le_one_of_tendsto_zero hT0).mono
      fun n hn ↦ (le_abs_self _).trans hn
  let Cv := L + Cr
  let Cq := B + C
  let K := Ck * (3 + Cq * (D + 2) + Cv * (4 * D + 5) +
    Cv * Cq * (D ^ 2 + 5 * D + 5))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hCv : 0 ≤ Cv := add_nonneg hL hCr
  have hCq : 0 ≤ Cq := add_nonneg hB hC
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hvRemainder, hell, hqIncrement, hkappaIncrement,
    haOne, hqOne, hTOne] with n hvRem hellN hqInc hkInc haN hqN hTN
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  let vPlus := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N (n + 1)
  let d := sixNodeLowerExceptionalPivotDissipation mu sigma n
  let a := factorData.lowerExceptionalPhysicalA n
  let q := factorData.lowerExceptionalPhysicalQ n
  let qPlus := factorData.lowerExceptionalPhysicalQ (n + 1)
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let T := sixNodeLowerExceptionalTailEnergy
    hlam completion hcard N factorData n
  let F := sixNodeLowerExceptionalFactoredProductEnvelope
    hlam completion hcard N factorData n
  have hv : 0 ≤ v := by
    dsimp only [v, sixNodeLowerExceptionalOmittedMass]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 1 |>.le
  have hvOne : v ≤ 1 := by
    have hw (i : Fin 6) :
        0 ≤ orderedCompletionRetraction hlam completion hcard (N + n) i := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) i |>.le
    have hsum : ∑ i : Fin 6,
        orderedCompletionRetraction hlam completion hcard (N + n) i = 1 := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_sum (0 : Fin 4)
    dsimp only [v, sixNodeLowerExceptionalOmittedMass]
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ 1)
  have hd : 0 ≤ d := by
    dsimp only [d]
    exact factorData.lowerExceptionalPivotDissipation_nonnegative n
  have hdD : d ≤ D := by
    simpa only [d, D, mu] using
      factorData.lowerExceptionalPivotDissipation_le_fixedGap_sq n
  have hE : 0 ≤ E := by
    dsimp only [E, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hT : 0 ≤ T := by
    dsimp only [T]
    exact factorData.lowerExceptionalTailEnergy_nonnegative
      hlam completion hcard n
  have hc := exceptional_productEnvelope_factored_envelope_component_bounds
    (v := v) (d := d) (a := a) (q := q) (E := E) hv hd hE
  have hc' :
      0 ≤ T ∧ 0 ≤ F ∧ v * T ≤ F ∧
      v * d * |a * q| ≤ F ∧ v ^ 2 * q ^ 2 ≤ F ∧
      |q| * T ≤ F ∧ (|a| + |q| + E) * T ≤ F := by
    simpa only [T, F, v, d, a, q, E,
      sixNodeLowerExceptionalTailEnergy,
      sixNodeLowerExceptionalFactoredProductEnvelope] using hc
  have hTleS : T ≤ (D + 2) * (|a| + |q| + E) := by
    have haSq : a ^ 2 ≤ |a| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg a]
    have hqSq : q ^ 2 ≤ |q| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg q]
    have hda : d * a ^ 2 ≤ D * |a| :=
      mul_le_mul hdD haSq (sq_nonneg a) hD
    have hvq : v * q ^ 2 ≤ |q| := by
      calc
        v * q ^ 2 ≤ 1 * |q| :=
          mul_le_mul hvOne hqSq (sq_nonneg q) (by norm_num)
        _ = |q| := one_mul _
    have hDcoef : D ≤ D + 2 := by linarith
    have hOneCoef : (1 : ℝ) ≤ D + 2 := by linarith
    have haCoeff : D * |a| ≤ (D + 2) * |a| :=
      mul_le_mul_of_nonneg_right hDcoef (abs_nonneg a)
    have hqCoeff : |q| ≤ (D + 2) * |q| := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hOneCoef (abs_nonneg q)
    have hECoeff : E ≤ (D + 2) * E := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hOneCoef hE
    change d * a ^ 2 + v * q ^ 2 + E ≤
      (D + 2) * (|a| + |q| + E)
    calc
      d * a ^ 2 + v * q ^ 2 + E ≤ D * |a| + |q| + E := by
        gcongr
      _ ≤ (D + 2) * |a| + (D + 2) * |q| + (D + 2) * E :=
        add_le_add (add_le_add haCoeff hqCoeff) hECoeff
      _ = (D + 2) * (|a| + |q| + E) := by ring
  have hvPlusBound : |vPlus| ≤
      v + Cv * (v * |q| + v * d * |a| + T) := by
    apply abs_vPlus_le_additive_of_adaptedQuotient_remainder
      hv hd hT hCr hL hellN
    simpa only [vPlus, v, d, a, q, T,
      sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder,
      sixNodeLowerExceptionalTailEnergy, mu] using hvRem
  have hqPlusBound : |qPlus| ≤ |q| + Cq * T := by
    apply abs_qPlus_le_of_increment_le_tail hCq
    simpa only [qPlus, q, Cq, T] using hqInc
  have hkInc' : |kappa (n + 1) - kappa n| ≤
      Ck * (d * |a| + v * |q| + T) := by
    simpa only [d, a, v, q, T, mu] using hkInc
  have hchange :=
    exceptional_adaptedQuotient_kappa_change_product_le_of_additive_next_bounds
      hv hd (abs_nonneg a) (abs_nonneg q) hE hT hc'.2.1 hD
      hvOne haN hqN hTN hdD hTleS hCk hCv hCq
      hc'.2.2.1
      (by simpa only [abs_mul] using hc'.2.2.2.1)
      (by simpa only [sq_abs] using hc'.2.2.2.2.1)
      hc'.2.2.2.2.2.1 hc'.2.2.2.2.2.2
      hkInc' hvPlusBound hqPlusBound
  simpa only [vPlus, qPlus, F, K] using hchange

/-- Bounded `f₂` gives bounded adapted quotient for the dynamic upper
coefficient. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalDynamicAdaptedQuotientKappaBound_of_bounded_f₂
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (f₂ : ℕ → ℝ)
    (hf₂ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂
        (sixNodeUpperExceptionalDynamicEnergySlope
          hlam completion hcard factorData) n| ≤ K := by
  obtain ⟨ell0, hell0, hell⟩ :=
    factorData.exists_eventually_upperExceptionalDynamicEnergySlope_lowerBound
      hlam hblock completion hcard hsigma
  obtain ⟨B, hB, hf₂B⟩ := hf₂
  refine ⟨B / ell0, div_nonneg hB hell0.le, ?_⟩
  exact eventually_abs_sixNodeExceptionalAdaptedQuotientKappa_le_div
    hB hell0 hf₂B hell

/-- Reflected dynamic quotient bound. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalDynamicAdaptedQuotientKappaBound_of_bounded_f₂
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (f₂ : ℕ → ℝ)
    (hf₂ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂
        (sixNodeLowerExceptionalDynamicEnergySlope
          hlam completion hcard factorData) n| ≤ K := by
  obtain ⟨ell0, hell0, hell⟩ :=
    factorData.exists_eventually_lowerExceptionalDynamicEnergySlope_lowerBound
      hlam hblock completion hcard hrho
  obtain ⟨B, hB, hf₂B⟩ := hf₂
  refine ⟨B / ell0, div_nonneg hB hell0.le, ?_⟩
  exact eventually_abs_sixNodeExceptionalAdaptedQuotientKappa_le_div
    hB hell0 hf₂B hell

end

end ProofProject
