module

public import ProofProject.FiveNodeFirstVariationStability
public import ProofProject.FiveNodeCompletionCoefficientPointFaceQuadratic
public import ProofProject.FiveNodeExactFaceCancellation
public import ProofProject.FiveNodeCompletionQuadraticPseudoDefect
public import ProofProject.FiveNodeCompletionTransverseUnforced

@[expose] public section


/-!
# Concrete five-node moving-root cancellation

This module assembles the exact five-node face product identity with the
quadratic actual-to-face estimates. It supplies the concrete
cancellation hypotheses consumed by the canonical raw
inequalities.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem threeStepLimitPolynomial_eq_generalMonicPolynomial_three
    (c : Fin 3 → ℝ) :
    threeStepLimitPolynomial c = generalMonicPolynomial 3 c := by
  apply Polynomial.funext
  intro t
  simp [threeStepLimitPolynomial_eval, threeStepLimitEval]

/-- The top two coefficients of a product of two monic cubics are Lipschitz
in the lower-coefficient point on a unit ball.  This is the collision-safe
linear functional defining the current affine normal. -/
theorem abs_fiveNode_monicCubicProductTopNormal_sub_le
    (p pStar : FiveNodeMultiplierCoefficientPoint) (c : ℝ)
    (hsmall : ‖p - pStar‖ ≤ 1) :
    let R := generalMonicPolynomial 3 p.1.1 *
        generalMonicPolynomial 3 p.1.2 -
      generalMonicPolynomial 3 pStar.1.1 *
        generalMonicPolynomial 3 pStar.1.2
    |R.coeff 4 + c * R.coeff 5| ≤
      (3 + |pStar.1.1 2| + |pStar.1.2 2| + 2 * |c|) *
        ‖p - pStar‖ := by
  dsimp only
  let M := ‖p - pStar‖
  have hpaNorm : ‖p.1.1 - pStar.1.1‖ ≤ M := by
    dsimp only [M]
    simp only [Prod.sub_def, Prod.norm_def]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hpbNorm : ‖p.1.2 - pStar.1.2‖ ≤ M := by
    dsimp only [M]
    simp only [Prod.sub_def, Prod.norm_def]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hpa (j : Fin 3) : |p.1.1 j - pStar.1.1 j| ≤ M := by
    exact (by simpa [Real.norm_eq_abs] using
      (norm_le_pi_norm (p.1.1 - pStar.1.1) j).trans hpaNorm)
  have hpb (j : Fin 3) : |p.1.2 j - pStar.1.2 j| ≤ M := by
    exact (by simpa [Real.norm_eq_abs] using
      (norm_le_pi_norm (p.1.2 - pStar.1.2) j).trans hpbNorm)
  have hM : 0 ≤ M := norm_nonneg _
  have hpb2 : |p.1.2 2| ≤ M + |pStar.1.2 2| := by
    calc
      |p.1.2 2| = |(p.1.2 2 - pStar.1.2 2) + pStar.1.2 2| := by ring
      _ ≤ |p.1.2 2 - pStar.1.2 2| + |pStar.1.2 2| := abs_add_le _ _
      _ ≤ M + |pStar.1.2 2| := add_le_add (hpb 2) le_rfl
  have hcoeffOne (d : Fin 3 → ℝ) :
      (generalMonicPolynomial 3 d).coeff 1 = d 1 := by
    rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
    simp [threeStepLimitPolynomial]
  have hcoeffTwo (d : Fin 3 → ℝ) :
      (generalMonicPolynomial 3 d).coeff 2 = d 2 := by
    rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
    simp [threeStepLimitPolynomial]
  let R := generalMonicPolynomial 3 p.1.1 *
      generalMonicPolynomial 3 p.1.2 -
    generalMonicPolynomial 3 pStar.1.1 *
      generalMonicPolynomial 3 pStar.1.2
  have hR5 : R.coeff 5 =
      (p.1.1 2 - pStar.1.1 2) +
        (p.1.2 2 - pStar.1.2 2) := by
    dsimp only [R]
    rw [Polynomial.coeff_sub,
      fiveNode_monicCubic_mul_monicCubic_coeff_five,
      fiveNode_monicCubic_mul_monicCubic_coeff_five]
    · simp only [hcoeffTwo]
      ring
    · rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
      exact threeStepLimitPolynomial_isMonicOfDegree _
    · rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
      exact threeStepLimitPolynomial_isMonicOfDegree _
    · rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
      exact threeStepLimitPolynomial_isMonicOfDegree _
    · rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
      exact threeStepLimitPolynomial_isMonicOfDegree _
  have hR4 : R.coeff 4 =
      (p.1.1 1 - pStar.1.1 1) +
        (p.1.2 1 - pStar.1.2 1) +
        ((p.1.1 2 - pStar.1.1 2) * p.1.2 2 +
          pStar.1.1 2 * (p.1.2 2 - pStar.1.2 2)) := by
    dsimp only [R]
    rw [Polynomial.coeff_sub,
      monicCubic_mul_monicCubic_coeff_four,
      monicCubic_mul_monicCubic_coeff_four]
    · simp only [hcoeffOne, hcoeffTwo]
      ring
    · rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
      exact threeStepLimitPolynomial_isMonicOfDegree _
    · rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
      exact threeStepLimitPolynomial_isMonicOfDegree _
    · rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
      exact threeStepLimitPolynomial_isMonicOfDegree _
    · rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
      exact threeStepLimitPolynomial_isMonicOfDegree _
  have hR5abs : |R.coeff 5| ≤ 2 * M := by
    rw [hR5]
    calc
      _ ≤ |p.1.1 2 - pStar.1.1 2| +
          |p.1.2 2 - pStar.1.2 2| := abs_add_le _ _
      _ ≤ M + M := add_le_add (hpa 2) (hpb 2)
      _ = 2 * M := by ring
  have hprod :
      |(p.1.1 2 - pStar.1.1 2) * p.1.2 2 +
          pStar.1.1 2 * (p.1.2 2 - pStar.1.2 2)| ≤
        (1 + |pStar.1.1 2| + |pStar.1.2 2|) * M := by
    calc
      _ ≤ |p.1.1 2 - pStar.1.1 2| * |p.1.2 2| +
          |pStar.1.1 2| * |p.1.2 2 - pStar.1.2 2| := by
        simpa only [abs_mul] using abs_add_le
          ((p.1.1 2 - pStar.1.1 2) * p.1.2 2)
          (pStar.1.1 2 * (p.1.2 2 - pStar.1.2 2))
      _ ≤ M * (M + |pStar.1.2 2|) + |pStar.1.1 2| * M := by
        exact add_le_add
          (mul_le_mul (hpa 2) hpb2 (abs_nonneg _) hM)
          (mul_le_mul_of_nonneg_left (hpb 2) (abs_nonneg _))
      _ ≤ M * (1 + |pStar.1.2 2|) + |pStar.1.1 2| * M := by
        gcongr
      _ = (1 + |pStar.1.1 2| + |pStar.1.2 2|) * M := by ring
  have hR4abs : |R.coeff 4| ≤
      (3 + |pStar.1.1 2| + |pStar.1.2 2|) * M := by
    rw [hR4]
    calc
      _ ≤ |(p.1.1 1 - pStar.1.1 1) +
            (p.1.2 1 - pStar.1.2 1)| +
          |(p.1.1 2 - pStar.1.1 2) * p.1.2 2 +
            pStar.1.1 2 * (p.1.2 2 - pStar.1.2 2)| := abs_add_le _ _
      _ ≤ (|p.1.1 1 - pStar.1.1 1| +
            |p.1.2 1 - pStar.1.2 1|) +
          |(p.1.1 2 - pStar.1.1 2) * p.1.2 2 +
            pStar.1.1 2 * (p.1.2 2 - pStar.1.2 2)| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ (M + M) +
          (1 + |pStar.1.1 2| + |pStar.1.2 2|) * M :=
        add_le_add (add_le_add (hpa 1) (hpb 1)) hprod
      _ = (3 + |pStar.1.1 2| + |pStar.1.2 2|) * M := by ring
  calc
    |R.coeff 4 + c * R.coeff 5| ≤
        |R.coeff 4| + |c| * |R.coeff 5| := by
      simpa only [abs_mul] using abs_add_le (R.coeff 4) (c * R.coeff 5)
    _ ≤ (3 + |pStar.1.1 2| + |pStar.1.2 2|) * M +
          |c| * (2 * M) :=
      add_le_add hR4abs
        (mul_le_mul_of_nonneg_left hR5abs (abs_nonneg c))
    _ = (3 + |pStar.1.1 2| + |pStar.1.2 2| + 2 * |c|) * M := by ring

/-- The exact five-node face coefficient point is itself `O(X_n)` from the
limiting fixed coefficient point.  The actual point is `O(X_n)`, while its
distance from the exact face point is already `O(X_n^2)`. -/
theorem eventually_norm_fiveNodeFaceMultiplierCoefficientPoint_sub_limit_le_energyDefect
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      let pFace : FiveNodeMultiplierCoefficientPoint :=
        ((generalMonicCoefficients 3 mu (w n),
            generalMonicCoefficients 3 mu
              (threeStepWeightMap mu (w n))),
          threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
      ‖pFace - fiveNodeLimitMultiplierCoefficientPoint data‖ ≤
        C * fiveNodeCompletionEnergyDefect data n := by
  obtain ⟨C0, hC0, hactual⟩ :=
    eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_limit_le_defect
      hblock data
  obtain ⟨C1, hC1, hface⟩ :=
    eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_faceReturn_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral
  let X : ℕ → ℝ := fiveNodeCompletionEnergyDefect data
  have hXtendsto : Tendsto X atTop (nhds 0) := by
    have heven := data.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hconst : Tendsto (fun _ : ℕ ↦ data.energy) atTop
        (nhds data.energy) := tendsto_const_nhds
    change Tendsto
      (fun n : ℕ ↦ data.energy - threeStepOrbitEnergy lam y (2 * n))
      atTop (nhds 0)
    simpa using hconst.sub heven
  have hXsmall : ∀ᶠ n in atTop, X n ≤ 1 :=
    (hXtendsto.eventually (eventually_lt_nhds zero_lt_one)).mono
      (fun _ hn ↦ hn.le)
  let C := C0 + C1 + 1
  have hC : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  filter_upwards [hactual, hface, hXsmall] with n hnActual hnFace hnSmall
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w n))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  have hX : 0 ≤ X n := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hnActual' : ‖p - pStar‖ ≤ C0 * X n := by
    simpa only [p, pStar, X] using hnActual
  have hnFace' : ‖p - pFace‖ ≤ C1 * X n ^ 2 := by
    simpa only [mu, w, p, pFace, X] using hnFace
  have hsq : X n ^ 2 ≤ X n := by nlinarith
  change ‖pFace - pStar‖ ≤ C * X n
  calc
    ‖pFace - pStar‖ = ‖(pFace - p) + (p - pStar)‖ := by
      congr 1
      abel
    _ ≤ ‖pFace - p‖ + ‖p - pStar‖ := norm_add_le _ _
    _ = ‖p - pFace‖ + ‖p - pStar‖ := by rw [norm_sub_rev pFace p]
    _ ≤ C1 * X n ^ 2 + C0 * X n := add_le_add hnFace' hnActual'
    _ ≤ C1 * X n + C0 * X n := by
      gcongr
    _ ≤ C * X n := by
      dsimp only [C]
      nlinarith [mul_nonneg hC0.le hX, mul_nonneg hC1.le hX]

/-- The collision-safe current-root value of the exact five-node affine
normal is `O(X_n)`.  Only the top two product coefficients enter, so this
estimate is uniform even when the recovery pivot approaches a retained
node. -/
theorem eventually_abs_fiveNodeCompletion_continuedCurrentNormal_le_energyDefect
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      |fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha (w n)| ≤
        K * fiveNodeCompletionEnergyDefect data n := by
  obtain ⟨C0, hC0, hpoint⟩ :=
    eventually_norm_fiveNodeFaceMultiplierCoefficientPoint_sub_limit_le_energyDefect
      hlam hblock hnonzero data hcard hneutral
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let Xd : ℕ → ℝ := fiveNodeCompletionEnergyDefect data
  let c := -alpha - (fiveNodeCompletedNodalPolynomial mu alpha).coeff 5
  let A := 3 + |pStar.1.1 2| + |pStar.1.2 2| + 2 * |c|
  let K := A * C0 + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hXtendsto : Tendsto Xd atTop (nhds 0) := by
    have heven := data.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hconst : Tendsto (fun _ : ℕ ↦ data.energy) atTop
        (nhds data.energy) := tendsto_const_nhds
    change Tendsto
      (fun n : ℕ ↦ data.energy - threeStepOrbitEnergy lam y (2 * n))
      atTop (nhds 0)
    simpa using hconst.sub heven
  have hscaled : Tendsto (fun n ↦ C0 * Xd n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hXtendsto)
  have hsmall : ∀ᶠ n in atTop, C0 * Xd n ≤ 1 :=
    (hscaled.eventually (eventually_lt_nhds zero_lt_one)).mono
      (fun _ hn ↦ hn.le)
  have hnodal : Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ mu := by
    simpa [mu] using
      lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
        hlam data hcard
  have hfixed :
      generalMonicPolynomial 3 data.cEven *
            generalMonicPolynomial 3 data.cOdd - C data.energy =
        fiveNodeCompletedNodalPolynomial mu alpha := by
    rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three,
      ← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange, ← hnodal]
    simpa [threeStepCompletionPolynomial] using hfactor
  refine ⟨K, hK, ?_⟩
  filter_upwards [hpoint, hsmall] with n hn hnSmall
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w n))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
  have hn' : ‖pFace - pStar‖ ≤ C0 * Xd n := by
    simpa only [mu, w, pFace, pStar, Xd] using hn
  have hunit : ‖pFace - pStar‖ ≤ 1 := hn'.trans hnSmall
  have htop := abs_fiveNode_monicCubicProductTopNormal_sub_le
    pFace pStar c hunit
  let R := generalMonicPolynomial 3 pFace.1.1 *
      generalMonicPolynomial 3 pFace.1.2 -
    generalMonicPolynomial 3 pStar.1.1 *
      generalMonicPolynomial 3 pStar.1.2
  have hfaceProduct :
      threeStepWeightPolynomial mu (w n) *
          threeStepWeightPolynomial mu (threeStepWeightMap mu (w n)) =
        generalMonicPolynomial 3 pFace.1.1 *
          generalMonicPolynomial 3 pFace.1.2 := by
    simp [pFace, threeStepWeightPolynomial,
      threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
  have hRpoly :
      fiveNodeVirtualCubicProductDefect mu alpha (w n) =
        R + C data.energy := by
    unfold fiveNodeVirtualCubicProductDefect
    rw [hfaceProduct, ← hfixed]
    dsimp only [R, pStar, fiveNodeLimitMultiplierCoefficientPoint]
    ring
  have hcurrent :
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha (w n) =
        R.coeff 4 + c * R.coeff 5 := by
    unfold fiveNodeContinuedFactorNormalAtCurrentPivot
    dsimp only
    rw [hRpoly]
    dsimp only [c]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C,
      if_neg (by omega : (4 : ℕ) ≠ 0),
      if_neg (by omega : (5 : ℕ) ≠ 0), add_zero]
  change |fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha (w n)| ≤
    K * Xd n
  rw [hcurrent]
  calc
    _ ≤ A * ‖pFace - pStar‖ := by
      simpa only [A, R, c] using htop
    _ ≤ A * (C0 * Xd n) := mul_le_mul_of_nonneg_left hn' hA.le
    _ ≤ K * Xd n := by
      dsimp only [K]
      have hX : 0 ≤ Xd n := by
        dsimp only [Xd, fiveNodeCompletionEnergyDefect]
        apply sub_nonneg.mpr
        apply ge_of_tendsto data.energy_tendsto
        exact eventually_atTop.mpr
          ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
      nlinarith

end

end ProofProject
