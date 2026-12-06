module

public import ProofProject.FiveNodeCompletionRootShear

@[expose] public section


/-!
# Completion cancellation bounds

The selected pivot interval supplies a fixed positive lower bound for the
moving-root denominator. This file combines the actual-to-face first
variation, the exact continued divided difference, the concrete root shear,
and the exact algebraic cancellation.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 3000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Distinct missing root to the right of the selected pivot interval. -/
theorem fiveNodeCompletionDistinctRight_cancellation_of_pivotIcc
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {alpha r : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (halphaNodes : ∀ i : Fin 5,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (hralpha : r < alpha)
    (hpivot : ∀ᶠ n in atTop,
      fiveNodeCompletionMovingPivot hlam data hcard n ≤ r)
    (external : ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let betaAlpha := fiveNodeCompletionDistinctBetaAlpha
        mu alpha (lam external)
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      let q := fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard alpha n
      let D := (Lagrange.nodal Finset.univ mu).eval (lam external)
      |(-2 * betaAlpha / data.energy * dD.eval alpha -
            betaAlpha * (theta (n + 1) - theta n) /
              (alpha - theta n)) -
          2 * D * q / data.energy| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨K₁, hK₁, hactualFace⟩ :=
    eventually_abs_fiveNodeCoefficientProductFirstVariation_actual_sub_face_eval_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral alpha
  obtain ⟨K₂, hK₂, hfaceExact⟩ :=
    eventually_abs_fiveNodeCompletion_faceFirstVariation_eval_sub_continuedDividedDifference_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral hfactor alpha
  obtain ⟨K₃, hK₃, hroot⟩ :=
    eventually_fiveNodeCompletion_movingPivotIncrement_sub_continuedRootModel_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral hfactor
  let mu := orderedCompletionSpectrum hlam data hcard
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let gamma := alpha - r
  let betaAlpha := fiveNodeCompletionDistinctBetaAlpha
    mu alpha (lam external)
  let K := (|-2 * betaAlpha / data.energy| * (K₁ + K₂) +
    (|betaAlpha| / gamma) * K₃)
  have hgamma : 0 < gamma := sub_pos.mpr hralpha
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hpivot, hactualFace, hfaceExact, hroot] with
      n hnPivot hnActualFace hnFaceExact hnRoot
  let w := orderedCompletionRetraction hlam data hcard
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w n))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
      (pFace - pStar).2
  let Dpoly := Lagrange.nodal Finset.univ mu
  let U := fiveNodeContinuedFactorNormalPolynomial mu alpha (w n)
  let dDExact := sixNodeDividedDifference (Dpoly * U) (theta n)
  let a := -fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha (w n)
  let e := -fiveNodeContinuedFactorNormalAtMissingRoot mu alpha (w n) /
    (alpha - theta n)
  let rootIncrement := theta (n + 1) - theta n
  let rootModel := -2 * Dpoly.eval (theta n) / data.energy * a
  let q := fiveNodeCompletionActualContinuedTransverseQ
    hlam data hcard alpha n
  have hthetaDef : theta n =
      fiveNodeCurrentRecoveryPivot mu (w n) := by
    rfl
  have hnSide : theta n < alpha := hnPivot.trans_lt hralpha
  have hgap : gamma ≤ |alpha - theta n| := by
    rw [abs_of_pos (sub_pos.mpr hnSide)]
    dsimp only [gamma]
    linarith
  have hnActualFace' : |dD.eval alpha - dDFace.eval alpha| ≤
      K₁ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, w, p, pFace, pStar, dD, dDFace] using hnActualFace
  have hnFaceExact' : |dDFace.eval alpha - dDExact.eval alpha| ≤
      K₂ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, w, pFace, pStar, dDFace, Dpoly, U,
      dDExact, hthetaDef] using hnFaceExact
  have hnRoot' : |rootIncrement - rootModel| ≤
      K₃ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, w, theta, Dpoly, a, rootIncrement, rootModel]
      using hnRoot
  have hthetaAlpha :
      fiveNodeCurrentRecoveryPivot mu (w n) ≠ alpha := by
    rw [← hthetaDef]
    exact ne_of_lt hnSide
  have hcoordinates :=
    fiveNodeContinuedFactorNormalPolynomial_eq_transverse_coordinates
      mu (w := w n) hthetaAlpha
  dsimp only at hcoordinates
  have hexact := fiveNodeCompletionDistinct_B843_exact_cancellation
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
    (theta := theta n) (alpha := alpha) (h := lam external)
    (H := data.energy) (a := a) (e := e)
    data.energy_pos.ne'
    (ne_of_lt hnSide).symm halphaNodes
  dsimp only at hexact
  have hcoordinates' :
      U = C (a / (alpha - theta n)) * (X - C alpha) -
        C e * (X - C (theta n)) := by
    simpa only [U, a, e, hthetaDef] using hcoordinates
  rw [← hcoordinates'] at hexact
  have hq : q = e := by
    dsimp only [q, fiveNodeCompletionActualContinuedTransverseQ,
      fiveNodeContinuedTransverseQ, fiveNodeContinuedTransverseE, e,
      mu, w]
    rw [← hthetaDef]
    rw [Real.sign_of_pos (sub_pos.mpr hnSide)]
    ring
  have hexact' :
      -2 * betaAlpha / data.energy * dDExact.eval alpha -
          betaAlpha * rootModel / (alpha - theta n) =
        2 * Dpoly.eval (lam external) * e / data.energy := by
    dsimp only [betaAlpha, dDExact, rootModel, Dpoly]
    rw [show mu = fun j : Fin 5 ↦
      lam (orderedSpectralIndexEquiv lam hlam data.completion hcard j) by rfl]
    simpa only [orderedCompletionSpectrum, div_eq_mul_inv, mul_assoc,
      mul_left_comm, mul_comm]
      using hexact
  have hX : 0 ≤ fiveNodeCompletionEnergyDefect data n := by
    unfold fiveNodeCompletionEnergyDefect
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hbound := abs_fiveNodeDistinctCancellation_error_le
    (beta := betaAlpha) (H := data.energy)
    (g := alpha - theta n)
    (dD := dD.eval alpha) (dDFace := dDFace.eval alpha)
    (dDExact := dDExact.eval alpha)
    (rootIncrement := rootIncrement) (rootModel := rootModel)
    (rhs := 2 * Dpoly.eval (lam external) * e / data.energy)
    (X := fiveNodeCompletionEnergyDefect data n)
    (K₁ := K₁) (K₂ := K₂) (K₃ := K₃) (gamma := gamma)
    hX
    hK₁.le hK₂.le hK₃.le hgamma hgap
    hnActualFace' hnFaceExact' hnRoot'
    hexact'
  change
    |(-2 * betaAlpha / data.energy * dD.eval alpha -
          betaAlpha * rootIncrement / (alpha - theta n)) -
        2 * Dpoly.eval (lam external) * q / data.energy| ≤
      K * fiveNodeCompletionEnergyDefect data n ^ 2
  rw [hq]
  simpa only [K] using hbound

/-- Distinct missing root to the left of the selected pivot interval. -/
theorem fiveNodeCompletionDistinctLeft_cancellation_of_pivotIcc
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {alpha ell : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (halphaNodes : ∀ i : Fin 5,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (halphaell : alpha < ell)
    (hpivot : ∀ᶠ n in atTop,
      ell ≤ fiveNodeCompletionMovingPivot hlam data hcard n)
    (external : ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let betaAlpha := fiveNodeCompletionDistinctBetaAlpha
        mu alpha (lam external)
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      let q := fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard alpha n
      let D := (Lagrange.nodal Finset.univ mu).eval (lam external)
      |(-2 * betaAlpha / data.energy * dD.eval alpha +
            betaAlpha * (theta (n + 1) - theta n) /
              (theta n - alpha)) -
          2 * (-D) * q / data.energy| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨K₁, hK₁, hactualFace⟩ :=
    eventually_abs_fiveNodeCoefficientProductFirstVariation_actual_sub_face_eval_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral alpha
  obtain ⟨K₂, hK₂, hfaceExact⟩ :=
    eventually_abs_fiveNodeCompletion_faceFirstVariation_eval_sub_continuedDividedDifference_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral hfactor alpha
  obtain ⟨K₃, hK₃, hroot⟩ :=
    eventually_fiveNodeCompletion_movingPivotIncrement_sub_continuedRootModel_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral hfactor
  let mu := orderedCompletionSpectrum hlam data hcard
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let gamma := ell - alpha
  let betaAlpha := fiveNodeCompletionDistinctBetaAlpha
    mu alpha (lam external)
  let K := (|-2 * betaAlpha / data.energy| * (K₁ + K₂) +
    (|betaAlpha| / gamma) * K₃)
  have hgamma : 0 < gamma := sub_pos.mpr halphaell
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hpivot, hactualFace, hfaceExact, hroot] with
      n hnPivot hnActualFace hnFaceExact hnRoot
  let w := orderedCompletionRetraction hlam data hcard
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w n))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
      (pFace - pStar).2
  let Dpoly := Lagrange.nodal Finset.univ mu
  let U := fiveNodeContinuedFactorNormalPolynomial mu alpha (w n)
  let dDExact := sixNodeDividedDifference (Dpoly * U) (theta n)
  let a := -fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha (w n)
  let e := -fiveNodeContinuedFactorNormalAtMissingRoot mu alpha (w n) /
    (alpha - theta n)
  let rootIncrement := theta (n + 1) - theta n
  let rootModel := -2 * Dpoly.eval (theta n) / data.energy * a
  let q := fiveNodeCompletionActualContinuedTransverseQ
    hlam data hcard alpha n
  have hthetaDef : theta n =
      fiveNodeCurrentRecoveryPivot mu (w n) := by rfl
  have hnSide : alpha < theta n := halphaell.trans_le hnPivot
  have hgap : gamma ≤ |alpha - theta n| := by
    rw [abs_of_neg (sub_neg.mpr hnSide)]
    dsimp only [gamma]
    linarith
  have hnActualFace' : |dD.eval alpha - dDFace.eval alpha| ≤
      K₁ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, w, p, pFace, pStar, dD, dDFace] using hnActualFace
  have hnFaceExact' : |dDFace.eval alpha - dDExact.eval alpha| ≤
      K₂ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, w, pFace, pStar, dDFace, Dpoly, U,
      dDExact, hthetaDef] using hnFaceExact
  have hnRoot' : |rootIncrement - rootModel| ≤
      K₃ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, w, theta, Dpoly, a, rootIncrement, rootModel]
      using hnRoot
  have hthetaAlpha :
      fiveNodeCurrentRecoveryPivot mu (w n) ≠ alpha := by
    rw [← hthetaDef]
    exact (ne_of_lt hnSide).symm
  have hcoordinates :=
    fiveNodeContinuedFactorNormalPolynomial_eq_transverse_coordinates
      mu (w := w n) hthetaAlpha
  dsimp only at hcoordinates
  have hexact := fiveNodeCompletionDistinct_B843_exact_cancellation
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
    (theta := theta n) (alpha := alpha) (h := lam external)
    (H := data.energy) (a := a) (e := e)
    data.energy_pos.ne' (ne_of_lt hnSide) halphaNodes
  dsimp only at hexact
  have hcoordinates' :
      U = C (a / (alpha - theta n)) * (X - C alpha) -
        C e * (X - C (theta n)) := by
    simpa only [U, a, e, hthetaDef] using hcoordinates
  rw [← hcoordinates'] at hexact
  have hq : q = -e := by
    dsimp only [q, fiveNodeCompletionActualContinuedTransverseQ,
      fiveNodeContinuedTransverseQ, fiveNodeContinuedTransverseE, e,
      mu, w]
    rw [← hthetaDef]
    rw [Real.sign_of_neg (sub_neg.mpr hnSide)]
    ring
  have hexact' :
      -2 * betaAlpha / data.energy * dDExact.eval alpha -
          betaAlpha * rootModel / (alpha - theta n) =
        2 * Dpoly.eval (lam external) * e / data.energy := by
    dsimp only [betaAlpha, dDExact, rootModel, Dpoly]
    rw [show mu = fun j : Fin 5 ↦
      lam (orderedSpectralIndexEquiv lam hlam data.completion hcard j) by rfl]
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      using hexact
  have hX : 0 ≤ fiveNodeCompletionEnergyDefect data n := by
    unfold fiveNodeCompletionEnergyDefect
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hbound := abs_fiveNodeDistinctCancellation_error_le
    (beta := betaAlpha) (H := data.energy)
    (g := alpha - theta n)
    (dD := dD.eval alpha) (dDFace := dDFace.eval alpha)
    (dDExact := dDExact.eval alpha)
    (rootIncrement := rootIncrement) (rootModel := rootModel)
    (rhs := 2 * Dpoly.eval (lam external) * e / data.energy)
    (X := fiveNodeCompletionEnergyDefect data n)
    (K₁ := K₁) (K₂ := K₂) (K₃ := K₃) (gamma := gamma)
    hX hK₁.le hK₂.le hK₃.le hgamma hgap
    hnActualFace' hnFaceExact' hnRoot' hexact'
  have hden : theta n - alpha ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt hnSide).symm
  have hrootRewrite :
      betaAlpha * rootIncrement / (theta n - alpha) =
        -betaAlpha * rootIncrement / (alpha - theta n) := by
    field_simp [hden, sub_ne_zero.mpr (ne_of_lt hnSide)]
    ring
  change
    |(-2 * betaAlpha / data.energy * dD.eval alpha +
          betaAlpha * rootIncrement / (theta n - alpha)) -
        2 * (-Dpoly.eval (lam external)) * q / data.energy| ≤
      K * fiveNodeCompletionEnergyDefect data n ^ 2
  rw [hrootRewrite, hq]
  dsimp only [K]
  convert hbound using 1 <;> ring

/-- Repeated missing root to the right of the selected pivot interval. -/
theorem fiveNodeCompletionConfluentRight_cancellation_of_pivotIcc
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (cidx : Fin 5) {r : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam *
          (X - C (orderedCompletionSpectrum hlam data hcard cidx)))
    (hrc : r < orderedCompletionSpectrum hlam data hcard cidx)
    (hpivot : ∀ᶠ n in atTop,
      fiveNodeCompletionMovingPivot hlam data hcard n ≤ r)
    (external : ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let c := mu cidx
      let kappa := fiveNodeCompletionConfluentKappa
        mu cidx (lam external)
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      let q := fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard c n
      let D := (Lagrange.nodal Finset.univ mu).eval (lam external)
      |(-2 * kappa / data.energy * dD.derivative.eval c +
            kappa * (theta (n + 1) - theta n) /
              (c - theta n) ^ 2) -
          2 * D * q / data.energy| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let c := mu cidx
  obtain ⟨K₁, hK₁, hactualFace⟩ :=
    eventually_abs_fiveNodeCoefficientProductFirstVariation_actual_sub_face_derivative_eval_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral c
  obtain ⟨K₂, hK₂, hfaceExact⟩ :=
    eventually_abs_fiveNodeCompletion_faceFirstVariation_derivative_eval_sub_continuedDividedDifference_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral hfactor c
  obtain ⟨K₃, hK₃, hroot⟩ :=
    eventually_fiveNodeCompletion_movingPivotIncrement_sub_continuedRootModel_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral hfactor
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let gamma := c - r
  let kappa := fiveNodeCompletionConfluentKappa mu cidx (lam external)
  let K := (|-2 * kappa / data.energy| * (K₁ + K₂) +
    (|kappa| / gamma ^ 2) * K₃)
  have hgamma : 0 < gamma := by
    dsimp only [gamma, c, mu]
    exact sub_pos.mpr hrc
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hpivot, hactualFace, hfaceExact, hroot] with
      n hnPivot hnActualFace hnFaceExact hnRoot
  let w := orderedCompletionRetraction hlam data hcard
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w n))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
      (pFace - pStar).2
  let Dpoly := Lagrange.nodal Finset.univ mu
  let U := fiveNodeContinuedFactorNormalPolynomial mu c (w n)
  let dDExact := sixNodeDividedDifference (Dpoly * U) (theta n)
  let a := -fiveNodeContinuedFactorNormalAtCurrentPivot mu c (w n)
  let e := -fiveNodeContinuedFactorNormalAtMissingRoot mu c (w n) /
    (c - theta n)
  let rootIncrement := theta (n + 1) - theta n
  let rootModel := -2 * Dpoly.eval (theta n) / data.energy * a
  let q := fiveNodeCompletionActualContinuedTransverseQ
    hlam data hcard c n
  have hthetaDef : theta n =
      fiveNodeCurrentRecoveryPivot mu (w n) := by rfl
  have hnSide : theta n < c := by
    exact hnPivot.trans_lt (by simpa only [c, mu] using hrc)
  have hgap : gamma ≤ |c - theta n| := by
    rw [abs_of_pos (sub_pos.mpr hnSide)]
    dsimp only [gamma]
    linarith
  have hnActualFace' :
      |dD.derivative.eval c - dDFace.derivative.eval c| ≤
        K₁ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, c, w, p, pFace, pStar, dD, dDFace]
      using hnActualFace
  have hnFaceExact' :
      |dDFace.derivative.eval c - dDExact.derivative.eval c| ≤
        K₂ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, c, w, pFace, pStar, dDFace, Dpoly, U,
      dDExact, hthetaDef] using hnFaceExact
  have hnRoot' : |rootIncrement - rootModel| ≤
      K₃ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, c, w, theta, Dpoly, a, rootIncrement, rootModel]
      using hnRoot
  have hthetaC : fiveNodeCurrentRecoveryPivot mu (w n) ≠ c := by
    rw [← hthetaDef]
    exact ne_of_lt hnSide
  have hcoordinates :=
    fiveNodeContinuedFactorNormalPolynomial_eq_transverse_coordinates
      mu (w := w n) hthetaC
  dsimp only at hcoordinates
  have hexact := fiveNodeCompletionConfluent_B855_exact_cancellation
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective cidx
    (theta := theta n) (h := lam external) (H := data.energy)
    (a := a) (e := e) data.energy_pos.ne' (ne_of_lt hnSide).symm
  dsimp only at hexact
  have hcoordinates' :
      U = C (a / (c - theta n)) * (X - C c) -
        C e * (X - C (theta n)) := by
    simpa only [U, a, e, hthetaDef] using hcoordinates
  dsimp only [U, c, mu, orderedCompletionSpectrum] at hcoordinates'
  rw [← hcoordinates'] at hexact
  unfold orderedCompletionSpectrum at hexact
  have hq : q = e := by
    dsimp only [q, fiveNodeCompletionActualContinuedTransverseQ,
      fiveNodeContinuedTransverseQ, fiveNodeContinuedTransverseE, e,
      mu, c, w]
    rw [← hthetaDef]
    rw [Real.sign_of_pos (sub_pos.mpr hnSide)]
    ring
  have hexact' :
      -2 * kappa / data.energy * dDExact.derivative.eval c +
          kappa * rootModel / (c - theta n) ^ 2 =
        2 * Dpoly.eval (lam external) * e / data.energy := by
    dsimp only [kappa, dDExact, rootModel, Dpoly, c, U]
    rw [show mu = fun j : Fin 5 ↦
      lam (orderedSpectralIndexEquiv lam hlam data.completion hcard j) by rfl]
    simpa only [orderedCompletionSpectrum, div_eq_mul_inv, mul_assoc,
      mul_left_comm, mul_comm]
      using hexact
  have hX : 0 ≤ fiveNodeCompletionEnergyDefect data n := by
    unfold fiveNodeCompletionEnergyDefect
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hbound := abs_fiveNodeConfluentCancellation_error_le
    (kappa := kappa) (H := data.energy) (g := c - theta n)
    (dD := dD.derivative.eval c)
    (dDFace := dDFace.derivative.eval c)
    (dDExact := dDExact.derivative.eval c)
    (rootIncrement := rootIncrement) (rootModel := rootModel)
    (rhs := 2 * Dpoly.eval (lam external) * e / data.energy)
    (X := fiveNodeCompletionEnergyDefect data n)
    (K₁ := K₁) (K₂ := K₂) (K₃ := K₃) (gamma := gamma)
    hX hK₁.le hK₂.le hK₃.le hgamma hgap
    hnActualFace' hnFaceExact' hnRoot' hexact'
  change
    |(-2 * kappa / data.energy * dD.derivative.eval c +
          kappa * rootIncrement / (c - theta n) ^ 2) -
        2 * Dpoly.eval (lam external) * q / data.energy| ≤
      K * fiveNodeCompletionEnergyDefect data n ^ 2
  rw [hq]
  simpa only [K] using hbound

/-- Repeated missing root to the left of the selected pivot interval. -/
theorem fiveNodeCompletionConfluentLeft_cancellation_of_pivotIcc
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (cidx : Fin 5) {ell : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam *
          (X - C (orderedCompletionSpectrum hlam data hcard cidx)))
    (hcEll : orderedCompletionSpectrum hlam data hcard cidx < ell)
    (hpivot : ∀ᶠ n in atTop,
      ell ≤ fiveNodeCompletionMovingPivot hlam data hcard n)
    (external : ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let c := mu cidx
      let kappa := fiveNodeCompletionConfluentKappa
        mu cidx (lam external)
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      let q := fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard c n
      let D := (Lagrange.nodal Finset.univ mu).eval (lam external)
      |(-2 * kappa / data.energy * dD.derivative.eval c +
            kappa * (theta (n + 1) - theta n) /
              (c - theta n) ^ 2) -
          2 * (-D) * q / data.energy| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let c := mu cidx
  obtain ⟨K₁, hK₁, hactualFace⟩ :=
    eventually_abs_fiveNodeCoefficientProductFirstVariation_actual_sub_face_derivative_eval_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral c
  obtain ⟨K₂, hK₂, hfaceExact⟩ :=
    eventually_abs_fiveNodeCompletion_faceFirstVariation_derivative_eval_sub_continuedDividedDifference_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral hfactor c
  obtain ⟨K₃, hK₃, hroot⟩ :=
    eventually_fiveNodeCompletion_movingPivotIncrement_sub_continuedRootModel_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral hfactor
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let gamma := ell - c
  let kappa := fiveNodeCompletionConfluentKappa mu cidx (lam external)
  let K := (|-2 * kappa / data.energy| * (K₁ + K₂) +
    (|kappa| / gamma ^ 2) * K₃)
  have hgamma : 0 < gamma := by
    dsimp only [gamma, c, mu]
    exact sub_pos.mpr hcEll
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hpivot, hactualFace, hfaceExact, hroot] with
      n hnPivot hnActualFace hnFaceExact hnRoot
  let w := orderedCompletionRetraction hlam data hcard
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w n))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
      (pFace - pStar).2
  let Dpoly := Lagrange.nodal Finset.univ mu
  let U := fiveNodeContinuedFactorNormalPolynomial mu c (w n)
  let dDExact := sixNodeDividedDifference (Dpoly * U) (theta n)
  let a := -fiveNodeContinuedFactorNormalAtCurrentPivot mu c (w n)
  let e := -fiveNodeContinuedFactorNormalAtMissingRoot mu c (w n) /
    (c - theta n)
  let rootIncrement := theta (n + 1) - theta n
  let rootModel := -2 * Dpoly.eval (theta n) / data.energy * a
  let q := fiveNodeCompletionActualContinuedTransverseQ
    hlam data hcard c n
  have hthetaDef : theta n =
      fiveNodeCurrentRecoveryPivot mu (w n) := by rfl
  have hnSide : c < theta n := by
    have hcEll' : c < ell := by
      simpa only [c, mu] using hcEll
    exact hcEll'.trans_le hnPivot
  have hgap : gamma ≤ |c - theta n| := by
    rw [abs_of_neg (sub_neg.mpr hnSide)]
    dsimp only [gamma]
    linarith
  have hnActualFace' :
      |dD.derivative.eval c - dDFace.derivative.eval c| ≤
        K₁ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, c, w, p, pFace, pStar, dD, dDFace]
      using hnActualFace
  have hnFaceExact' :
      |dDFace.derivative.eval c - dDExact.derivative.eval c| ≤
        K₂ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, c, w, pFace, pStar, dDFace, Dpoly, U,
      dDExact, hthetaDef] using hnFaceExact
  have hnRoot' : |rootIncrement - rootModel| ≤
      K₃ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, c, w, theta, Dpoly, a, rootIncrement, rootModel]
      using hnRoot
  have hthetaC : fiveNodeCurrentRecoveryPivot mu (w n) ≠ c := by
    rw [← hthetaDef]
    exact (ne_of_lt hnSide).symm
  have hcoordinates :=
    fiveNodeContinuedFactorNormalPolynomial_eq_transverse_coordinates
      mu (w := w n) hthetaC
  dsimp only at hcoordinates
  have hexact := fiveNodeCompletionConfluent_B855_exact_cancellation
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective cidx
    (theta := theta n) (h := lam external) (H := data.energy)
    (a := a) (e := e) data.energy_pos.ne' (ne_of_lt hnSide)
  dsimp only at hexact
  have hcoordinates' :
      U = C (a / (c - theta n)) * (X - C c) -
        C e * (X - C (theta n)) := by
    simpa only [U, a, e, hthetaDef] using hcoordinates
  dsimp only [U, c, mu, orderedCompletionSpectrum] at hcoordinates'
  rw [← hcoordinates'] at hexact
  unfold orderedCompletionSpectrum at hexact
  have hq : q = -e := by
    dsimp only [q, fiveNodeCompletionActualContinuedTransverseQ,
      fiveNodeContinuedTransverseQ, fiveNodeContinuedTransverseE, e,
      mu, c, w]
    rw [← hthetaDef]
    rw [Real.sign_of_neg (sub_neg.mpr hnSide)]
    ring
  have hexact' :
      -2 * kappa / data.energy * dDExact.derivative.eval c +
          kappa * rootModel / (c - theta n) ^ 2 =
        2 * Dpoly.eval (lam external) * e / data.energy := by
    dsimp only [kappa, dDExact, rootModel, Dpoly, c, U]
    rw [show mu = fun j : Fin 5 ↦
      lam (orderedSpectralIndexEquiv lam hlam data.completion hcard j) by rfl]
    simpa only [orderedCompletionSpectrum, div_eq_mul_inv, mul_assoc,
      mul_left_comm, mul_comm]
      using hexact
  have hX : 0 ≤ fiveNodeCompletionEnergyDefect data n := by
    unfold fiveNodeCompletionEnergyDefect
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hbound := abs_fiveNodeConfluentCancellation_error_le
    (kappa := kappa) (H := data.energy) (g := c - theta n)
    (dD := dD.derivative.eval c)
    (dDFace := dDFace.derivative.eval c)
    (dDExact := dDExact.derivative.eval c)
    (rootIncrement := rootIncrement) (rootModel := rootModel)
    (rhs := 2 * Dpoly.eval (lam external) * e / data.energy)
    (X := fiveNodeCompletionEnergyDefect data n)
    (K₁ := K₁) (K₂ := K₂) (K₃ := K₃) (gamma := gamma)
    hX hK₁.le hK₂.le hK₃.le hgamma hgap
    hnActualFace' hnFaceExact' hnRoot' hexact'
  change
    |(-2 * kappa / data.energy * dD.derivative.eval c +
          kappa * rootIncrement / (c - theta n) ^ 2) -
        2 * (-Dpoly.eval (lam external)) * q / data.energy| ≤
      K * fiveNodeCompletionEnergyDefect data n ^ 2
  rw [hq]
  dsimp only [K]
  convert hbound using 1 <;> ring

end

end ProofProject
