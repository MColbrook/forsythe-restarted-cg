module

public import ProofProject.SixNodeActualRootCurvatureBridge
public import ProofProject.SixNodeActualCurvatureEvaluation
public import ProofProject.SixNodeBoundaryFactorCoordinates
public import ProofProject.SixNodeCollisionRegularShear
public import ProofProject.FiveNodeCompletionActualMultiplierExpansion
public import ProofProject.FiveNodeCompletionTransverseFiniteBarrier
public import ProofProject.FiveNodeCompletionPivotSideTotalClosure
public import ProofProject.FiveNodeVirtualFactorNormalDynamics

@[expose] public section


/-!
# The virtual-face pure-normal tangent

This file contains the one boundary fact needed before the clean six-node
curvature calculation can be restricted to a virtual five-node face.  The
inverse of the regular factor-coordinate differential sends a pure affine
normal direction to a tangent which does not turn on a zero spectral weight.

No local inverse chart is used: this is only a statement about the constructed linear equivalence at the fixed point.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

/-! ## Radial domination in the actual multiplier chart -/

/-- The signed two-block scale defect controls one half of the remaining
even energy defect.  This is the exact radial inequality used when the
cancelled multiplier expansion is converted into a nonnegative raw
increment. -/
theorem fiveNodeCompletion_half_energyDefect_le_neg_multiplierScaleDisplacement
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) (n : ℕ) :
    (1 / 2 : ℝ) * fiveNodeCompletionEnergyDefect data n ≤
      -(fiveNodeOrbitMultiplierCoefficientPoint lam y n -
          fiveNodeLimitMultiplierCoefficientPoint data).2 := by
  let E₀ := threeStepOrbitEnergy lam y (2 * n)
  let E₁ := threeStepOrbitEnergy lam y (2 * n + 1)
  let H := data.energy
  let S := Real.sqrt (E₀ * E₁)
  have hmono : Monotone (threeStepOrbitEnergy lam y) :=
    threeStepOrbit_energy_mono hblock
  have hle (k : ℕ) : threeStepOrbitEnergy lam y k ≤ H := by
    dsimp only [H]
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr ⟨k, fun m hm ↦ hmono hm⟩
  have hE₀pos : 0 < E₀ := threeStepOrbit_energy_pos hblock (2 * n)
  have hE₁pos : 0 < E₁ :=
    threeStepOrbit_energy_pos hblock (2 * n + 1)
  have hE₀H : E₀ ≤ H := by simpa [E₀] using hle (2 * n)
  have hE₁H : E₁ ≤ H := by simpa [E₁] using hle (2 * n + 1)
  have hSnonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = E₀ * E₁ := by
    dsimp only [S]
    exact Real.sq_sqrt (mul_nonneg hE₀pos.le hE₁pos.le)
  have hfour : 4 * S ^ 2 ≤ (H + E₀) ^ 2 := by
    have hprod : E₀ * E₁ ≤ E₀ * H :=
      mul_le_mul_of_nonneg_left hE₁H hE₀pos.le
    rw [hSsq]
    nlinarith [sq_nonneg (H - E₀)]
  have hmean : 2 * S ≤ H + E₀ := by
    have hright : 0 ≤ H + E₀ := by
      exact add_nonneg data.energy_pos.le hE₀pos.le
    nlinarith
  change (1 / 2 : ℝ) * (H - E₀) ≤ -(S - H)
  linarith

/-- Once the transverse part of the cancelled multiplier expansion has a
favorable sign, the exact radial scale defect absorbs every quadratic
energy-defect remainder.  This is the final scalar step used by both the
distinct and confluent canonical raw inequalities. -/
theorem eventually_nonneg_fiveNodeCompletion_rawIncrement_of_radialTransverseExpansion
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {D K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K)
    (q increment : ℕ → ℝ)
    (hq : ∀ᶠ n in atTop, 0 ≤ q n)
    (hrem : ∀ᶠ n in atTop,
      |increment n -
        (-4 * (fiveNodeOrbitMultiplierCoefficientPoint lam y n -
              fiveNodeLimitMultiplierCoefficientPoint data).2 /
            data.energy + 2 * D * q n / data.energy)| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2) :
    ∀ᶠ n in atTop, 0 ≤ increment n := by
  let X : ℕ → ℝ := fun n ↦ fiveNodeCompletionEnergyDefect data n
  let x : ℕ → ℝ := fun n ↦
    (fiveNodeOrbitMultiplierCoefficientPoint lam y n -
      fiveNodeLimitMultiplierCoefficientPoint data).2
  have hmono : Monotone (threeStepOrbitEnergy lam y) :=
    threeStepOrbit_energy_mono hblock
  have hXnonneg (n : ℕ) : 0 ≤ X n := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr ⟨2 * n, fun m hm ↦ hmono hm⟩
  have hXzero : Tendsto X atTop (nhds 0) := by
    have heven := data.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hconst : Tendsto (fun _ : ℕ ↦ data.energy) atTop
        (nhds data.energy) := tendsto_const_nhds
    simpa [X, fiveNodeCompletionEnergyDefect] using hconst.sub heven
  have hright : 0 < 2 / data.energy :=
    div_pos (by norm_num) data.energy_pos
  have hsmall : ∀ᶠ n in atTop, K * X n ≤ 2 / data.energy := by
    have ht : Tendsto (fun n ↦ K * X n) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hXzero
    exact (ht.eventually (eventually_lt_nhds hright)).mono fun _ hn ↦ hn.le
  filter_upwards [hq, hrem, hsmall] with n hqn hremn hsmalln
  apply fiveNode_individual_increment_nonneg_of_B858
    (H := data.energy) (D := D) (c := 1 / 2) (K := K)
    (X := X n) (x := x n) (e := q n) (increment := increment n)
    data.energy_pos (by norm_num : (0 : ℝ) < 1 / 2) hK (hXnonneg n)
  · simpa [X, x] using
      (fiveNodeCompletion_half_energyDefect_le_neg_multiplierScaleDisplacement
        (hblock := hblock) data n)
  · exact mul_nonneg hD hqn
  · simpa [X, x] using hremn
  · convert hsmalln using 1 <;> ring

/-! The external remainder scale used in the actual cancellation chart. -/

/-- When a signed-neutral completion mode is present, all mass outside the
five-node completion is quadratic in the remaining even energy defect. The
neutral estimate is the persistent-support argument; the stable part is eventually dominated by the
neutral part. -/
theorem eventually_fiveNodeCompletion_outsideMass_le_energyDefect_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      weightOutsideMass data.completion (spectralWeight (y (2 * n))) ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨K₀, hK₀, hneutralMass⟩ :=
    data.neutral_even_mass_quadratic hblock hnonzero
  have hstableMass :=
    data.stable_even_mass_isLittleO_neutral_even_mass
      hblock hnonzero hneutral 1 (by norm_num)
  let K := 2 * K₀ / data.energy
  have hK : 0 < K := div_pos (mul_pos (by norm_num) hK₀) data.energy_pos
  refine ⟨K, hK, ?_⟩
  filter_upwards [hneutralMass, hstableMass] with n hn hs
  let E := threeStepOrbitEnergy lam y (2 * n)
  let a := Real.sqrt data.energy
  let b := Real.sqrt E
  let X := fiveNodeCompletionEnergyDefect data n
  have hmono : Monotone (threeStepOrbitEnergy lam y) :=
    threeStepOrbit_energy_mono hblock
  have hEH : E ≤ data.energy := by
    dsimp only [E]
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr ⟨2 * n, fun m hm ↦ hmono hm⟩
  have hE0 : 0 ≤ E := (threeStepOrbit_energy_pos hblock (2 * n)).le
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = data.energy := Real.sq_sqrt data.energy_pos.le
  have hb2 : b ^ 2 = E := Real.sq_sqrt hE0
  have hX : X = (a - b) * (a + b) := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    change data.energy - E = (a - b) * (a + b)
    rw [← ha2, ← hb2]
    ring
  have hden : data.energy ≤ (a + b) ^ 2 := by
    rw [← ha2]
    nlinarith
  have hsqrtSq : data.energy * (a - b) ^ 2 ≤ X ^ 2 := by
    calc
      data.energy * (a - b) ^ 2 ≤
          (a + b) ^ 2 * (a - b) ^ 2 :=
        mul_le_mul_of_nonneg_right hden (sq_nonneg _)
      _ = X ^ 2 := by rw [hX]; ring
  have hneutralEnergy :
      threeStepCompletionNeutralMass data (y (2 * n)) ≤
        (K₀ / data.energy) * X ^ 2 := by
    calc
      threeStepCompletionNeutralMass data (y (2 * n)) ≤
          K₀ * (a - b) ^ 2 := by
        simpa [a, b, E] using hn
      _ ≤ (K₀ / data.energy) * X ^ 2 := by
        rw [show (K₀ / data.energy) * X ^ 2 =
          (K₀ * X ^ 2) / data.energy by ring]
        apply (le_div_iff₀ data.energy_pos).2
        calc
          K₀ * (a - b) ^ 2 * data.energy =
              K₀ * (data.energy * (a - b) ^ 2) := by ring
          _ ≤ K₀ * X ^ 2 :=
            mul_le_mul_of_nonneg_left hsqrtSq hK₀.le
  rw [data.outsideMass_eq_stableMass_add_neutralMass
    hblock hnonzero]
  calc
    threeStepCompletionStableMass data (y (2 * n)) +
          threeStepCompletionNeutralMass data (y (2 * n)) ≤
        2 * threeStepCompletionNeutralMass data (y (2 * n)) := by
      have hs' : threeStepCompletionStableMass data (y (2 * n)) ≤
          threeStepCompletionNeutralMass data (y (2 * n)) := by
        simpa using hs
      linarith
    _ ≤ 2 * ((K₀ / data.energy) * X ^ 2) :=
      mul_le_mul_of_nonneg_left hneutralEnergy (by norm_num)
    _ = K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      dsimp only [K, X]
      ring

/-- The distinct-root right-hand raw inequality follows from the
actual favorable continued transverse coordinate once the moving-root cancellation has been bounded by the same quadratic energy
defect as the multiplier expansion. The sign of the retained nodal factor
at the neutral node is derived here from the completed factorization. -/
theorem fiveNodeCompletionDistinctRightRawInequality_of_actualTransverseQ_and_cancellation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ} {external : ι}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (halphaNodes : ∀ i : Fin 5,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (hexternal : external ∈ threeStepCompletionNeutralIndices data)
    (hexternalSide : lam external < alpha)
    (hq : ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard alpha n)
    (hcancel : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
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
        K * fiveNodeCompletionEnergyDefect data n ^ 2) :
    FiveNodeCompletionDistinctRightRawInequality
      hlam data hcard alpha external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionDistinctBeta mu alpha (lam external)
  let betaAlpha := fiveNodeCompletionDistinctBetaAlpha
    mu alpha (lam external)
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let q := fiveNodeCompletionActualContinuedTransverseQ
    hlam data hcard alpha
  let D := (Lagrange.nodal Finset.univ mu).eval (lam external)
  have hneutralCompleted :=
    fiveNodeCompletedNodalPolynomial_eval_neutral_of_factor
      hlam data hcard hfactor hexternal
  have hDfactor : D * (lam external - alpha) = -2 * data.energy := by
    simpa [D, mu, fiveNodeCompletedNodalPolynomial_eq_lagrange,
      Polynomial.eval_mul] using hneutralCompleted
  have hD : 0 ≤ D := by
    have hgap : lam external - alpha < 0 := sub_neg.mpr hexternalSide
    nlinarith [data.energy_pos]
  obtain ⟨K₂, hK₂, hcancel₂⟩ := hcancel
  obtain ⟨K₁, hK₁, hmult⟩ :=
    eventually_fiveNodeCompletion_distinct_actualMultiplierExpansion
      hlam hblock data hcard alpha hexternal beta betaAlpha
        (fiveNodeCompletionDistinctInterpolation_canonical
          (orderedCompletionSpectrum_strictMono hlam data hcard).injective
          halphaNodes)
  let increment : ℕ → ℝ := fun n ↦
    fiveNodeCompletionRawMultiplierLinearizedIncrement
      hlam data hcard external beta
        (fun n ↦ -betaAlpha * (theta (n + 1) - theta n) /
          (alpha - theta n)) n
  have hrem : ∀ᶠ n in atTop,
      |increment n -
        (-4 * (fiveNodeOrbitMultiplierCoefficientPoint lam y n -
              fiveNodeLimitMultiplierCoefficientPoint data).2 /
            data.energy + 2 * D * q n / data.energy)| ≤
        (K₁ + K₂) * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    filter_upwards [hmult, hcancel₂] with n hmn hcn
    let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
    let pStar := fiveNodeLimitMultiplierCoefficientPoint data
    let dD := fiveNodeCoefficientProductFirstVariationPolynomial
      data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
        (p - pStar).2
    let linear := -betaAlpha * (theta (n + 1) - theta n) /
      (alpha - theta n)
    let chart := fiveNodeCoefficientMultiplierLogSum
      (Fin.snoc mu (lam external)) (Fin.snoc beta (1 : ℝ)) p
    have hmn' :
        |chart - (-4 * (p - pStar).2 / data.energy -
          2 * betaAlpha / data.energy * dD.eval alpha)| ≤
          K₁ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      simpa [chart, mu, beta, betaAlpha, p, pStar, dD, Real.norm_eq_abs]
        using hmn
    have hcn' :
        |(-2 * betaAlpha / data.energy * dD.eval alpha + linear) -
            2 * D * q n / data.energy| ≤
          K₂ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      convert hcn using 1 <;>
        simp [mu, betaAlpha, theta, p, pStar, dD, q, D, linear] <;> ring
    have heq : increment n = chart + linear := by
      simpa [increment, chart, linear, mu, beta, theta, p,
        fiveNodeCompletionMultiplierChartNode,
        fiveNodeCompletionMultiplierChartWeight] using
        fiveNodeCompletionRawMultiplierLinearizedIncrement_eq_chart
          hlam data hcard external beta
            (fun n ↦ -betaAlpha * (theta (n + 1) - theta n) /
              (alpha - theta n)) n
    rw [heq]
    have hsplit :
        (chart + linear) -
          (-4 * (p - pStar).2 / data.energy +
            2 * D * q n / data.energy) =
        (chart - (-4 * (p - pStar).2 / data.energy -
            2 * betaAlpha / data.energy * dD.eval alpha)) +
          ((-2 * betaAlpha / data.energy * dD.eval alpha + linear) -
            2 * D * q n / data.energy) := by ring
    rw [show fiveNodeOrbitMultiplierCoefficientPoint lam y n = p by rfl,
      show fiveNodeLimitMultiplierCoefficientPoint data = pStar by rfl,
      hsplit]
    exact (abs_add_le _ _).trans <| by
      calc
        _ ≤ K₁ * fiveNodeCompletionEnergyDefect data n ^ 2 +
            K₂ * fiveNodeCompletionEnergyDefect data n ^ 2 :=
          add_le_add hmn' hcn'
        _ = (K₁ + K₂) * fiveNodeCompletionEnergyDefect data n ^ 2 := by ring
  have hraw :=
    eventually_nonneg_fiveNodeCompletion_rawIncrement_of_radialTransverseExpansion
      hblock data hD (add_nonneg hK₁.le hK₂) q increment hq hrem
  simpa [FiveNodeCompletionDistinctRightRawInequality,
    mu, beta, betaAlpha, theta, q, increment] using hraw

/-- The reflected distinct-root left-hand raw inequality.  Here the retained
nodal factor is negative, so `-D` is the nonnegative coefficient multiplying
the favorable continued transverse coordinate. -/
theorem fiveNodeCompletionDistinctLeftRawInequality_of_actualTransverseQ_and_cancellation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ} {external : ι}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (halphaNodes : ∀ i : Fin 5,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (hexternal : external ∈ threeStepCompletionNeutralIndices data)
    (hexternalSide : alpha < lam external)
    (hq : ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard alpha n)
    (hcancel : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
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
        K * fiveNodeCompletionEnergyDefect data n ^ 2) :
    FiveNodeCompletionDistinctLeftRawInequality
      hlam data hcard alpha external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionDistinctBeta mu alpha (lam external)
  let betaAlpha := fiveNodeCompletionDistinctBetaAlpha
    mu alpha (lam external)
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let q := fiveNodeCompletionActualContinuedTransverseQ
    hlam data hcard alpha
  let D0 := (Lagrange.nodal Finset.univ mu).eval (lam external)
  let D := -D0
  have hneutralCompleted :=
    fiveNodeCompletedNodalPolynomial_eval_neutral_of_factor
      hlam data hcard hfactor hexternal
  have hDfactor : D0 * (lam external - alpha) = -2 * data.energy := by
    simpa [D0, mu, fiveNodeCompletedNodalPolynomial_eq_lagrange,
      Polynomial.eval_mul] using hneutralCompleted
  have hD : 0 ≤ D := by
    have hgap : 0 < lam external - alpha := sub_pos.mpr hexternalSide
    dsimp only [D]
    nlinarith [data.energy_pos]
  obtain ⟨K₂, hK₂, hcancel₂⟩ := hcancel
  obtain ⟨K₁, hK₁, hmult⟩ :=
    eventually_fiveNodeCompletion_distinct_actualMultiplierExpansion
      hlam hblock data hcard alpha hexternal beta betaAlpha
        (fiveNodeCompletionDistinctInterpolation_canonical
          (orderedCompletionSpectrum_strictMono hlam data hcard).injective
          halphaNodes)
  let increment : ℕ → ℝ := fun n ↦
    fiveNodeCompletionRawMultiplierLinearizedIncrement
      hlam data hcard external beta
        (fun n ↦ betaAlpha * (theta (n + 1) - theta n) /
          (theta n - alpha)) n
  have hrem : ∀ᶠ n in atTop,
      |increment n -
        (-4 * (fiveNodeOrbitMultiplierCoefficientPoint lam y n -
              fiveNodeLimitMultiplierCoefficientPoint data).2 /
            data.energy + 2 * D * q n / data.energy)| ≤
        (K₁ + K₂) * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    filter_upwards [hmult, hcancel₂] with n hmn hcn
    let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
    let pStar := fiveNodeLimitMultiplierCoefficientPoint data
    let dD := fiveNodeCoefficientProductFirstVariationPolynomial
      data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
        (p - pStar).2
    let linear := betaAlpha * (theta (n + 1) - theta n) /
      (theta n - alpha)
    let chart := fiveNodeCoefficientMultiplierLogSum
      (Fin.snoc mu (lam external)) (Fin.snoc beta (1 : ℝ)) p
    have hmn' :
        |chart - (-4 * (p - pStar).2 / data.energy -
          2 * betaAlpha / data.energy * dD.eval alpha)| ≤
          K₁ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      simpa [chart, mu, beta, betaAlpha, p, pStar, dD, Real.norm_eq_abs]
        using hmn
    have hcn' :
        |(-2 * betaAlpha / data.energy * dD.eval alpha + linear) -
            2 * D * q n / data.energy| ≤
          K₂ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      convert hcn using 1 <;>
        simp [mu, betaAlpha, theta, p, pStar, dD, q, D, D0, linear] <;>
          ring
    have heq : increment n = chart + linear := by
      simpa [increment, chart, linear, mu, beta, theta, p,
        fiveNodeCompletionMultiplierChartNode,
        fiveNodeCompletionMultiplierChartWeight] using
        fiveNodeCompletionRawMultiplierLinearizedIncrement_eq_chart
          hlam data hcard external beta
            (fun n ↦ betaAlpha * (theta (n + 1) - theta n) /
              (theta n - alpha)) n
    rw [heq]
    have hsplit :
        (chart + linear) -
          (-4 * (p - pStar).2 / data.energy +
            2 * D * q n / data.energy) =
        (chart - (-4 * (p - pStar).2 / data.energy -
            2 * betaAlpha / data.energy * dD.eval alpha)) +
          ((-2 * betaAlpha / data.energy * dD.eval alpha + linear) -
            2 * D * q n / data.energy) := by ring
    rw [show fiveNodeOrbitMultiplierCoefficientPoint lam y n = p by rfl,
      show fiveNodeLimitMultiplierCoefficientPoint data = pStar by rfl,
      hsplit]
    exact (abs_add_le _ _).trans <| by
      calc
        _ ≤ K₁ * fiveNodeCompletionEnergyDefect data n ^ 2 +
            K₂ * fiveNodeCompletionEnergyDefect data n ^ 2 :=
          add_le_add hmn' hcn'
        _ = (K₁ + K₂) * fiveNodeCompletionEnergyDefect data n ^ 2 := by ring
  have hraw :=
    eventually_nonneg_fiveNodeCompletion_rawIncrement_of_radialTransverseExpansion
      hblock data hD (add_nonneg hK₁.le hK₂) q increment hq hrem
  simpa [FiveNodeCompletionDistinctLeftRawInequality,
    mu, beta, betaAlpha, theta, q, increment] using hraw

/-- The confluent analogue of the right-hand cancellation adapter. The
Hermite first-variation term and the squared moving-root term are combined
before the same radial absorption is applied. -/
theorem fiveNodeCompletionConfluentRightRawInequality_of_actualTransverseQ_and_cancellation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (cidx : Fin 5) {external : ι}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam *
          (X - C (orderedCompletionSpectrum hlam data hcard cidx)))
    (hexternal : external ∈ threeStepCompletionNeutralIndices data)
    (hexternalSide : lam external <
      orderedCompletionSpectrum hlam data hcard cidx)
    (hq : ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard
          (orderedCompletionSpectrum hlam data hcard cidx) n)
    (hcancel : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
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
        K * fiveNodeCompletionEnergyDefect data n ^ 2) :
    FiveNodeCompletionConfluentRawInequality
      hlam data hcard cidx external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let c := mu cidx
  let beta := fiveNodeCompletionConfluentBeta mu cidx (lam external)
  let kappa := fiveNodeCompletionConfluentKappa mu cidx (lam external)
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let q := fiveNodeCompletionActualContinuedTransverseQ
    hlam data hcard c
  let D := (Lagrange.nodal Finset.univ mu).eval (lam external)
  have hneutralCompleted :=
    fiveNodeCompletedNodalPolynomial_eval_neutral_of_factor
      hlam data hcard hfactor hexternal
  have hDfactor : D * (lam external - c) = -2 * data.energy := by
    simpa [D, c, mu, fiveNodeCompletedNodalPolynomial_eq_lagrange,
      Polynomial.eval_mul] using hneutralCompleted
  have hD : 0 ≤ D := by
    have hgap : lam external - c < 0 := by
      exact sub_neg.mpr hexternalSide
    nlinarith [data.energy_pos]
  obtain ⟨K₂, hK₂, hcancel₂⟩ := hcancel
  obtain ⟨K₁, hK₁, hmult⟩ :=
    eventually_fiveNodeCompletion_confluent_actualMultiplierExpansion
      hlam hblock data hcard c hexternal beta kappa
        (fiveNodeCompletionConfluentInterpolation_canonical
          (orderedCompletionSpectrum_strictMono hlam data hcard).injective
          cidx (lam external))
  let increment : ℕ → ℝ := fun n ↦
    fiveNodeCompletionRawMultiplierLinearizedIncrement
      hlam data hcard external beta
        (fun n ↦ kappa * (theta (n + 1) - theta n) /
          (c - theta n) ^ 2) n
  have hrem : ∀ᶠ n in atTop,
      |increment n -
        (-4 * (fiveNodeOrbitMultiplierCoefficientPoint lam y n -
              fiveNodeLimitMultiplierCoefficientPoint data).2 /
            data.energy + 2 * D * q n / data.energy)| ≤
        (K₁ + K₂) * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    filter_upwards [hmult, hcancel₂] with n hmn hcn
    let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
    let pStar := fiveNodeLimitMultiplierCoefficientPoint data
    let dD := fiveNodeCoefficientProductFirstVariationPolynomial
      data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
        (p - pStar).2
    let linear := kappa * (theta (n + 1) - theta n) /
      (c - theta n) ^ 2
    let chart := fiveNodeCoefficientMultiplierLogSum
      (Fin.snoc mu (lam external)) (Fin.snoc beta (1 : ℝ)) p
    have hmn' :
        |chart - (-4 * (p - pStar).2 / data.energy -
          2 * kappa / data.energy * dD.derivative.eval c)| ≤
          K₁ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      simpa [chart, mu, c, beta, kappa, p, pStar, dD,
        Real.norm_eq_abs] using hmn
    have hcn' :
        |(-2 * kappa / data.energy * dD.derivative.eval c + linear) -
            2 * D * q n / data.energy| ≤
          K₂ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      simpa [mu, c, kappa, theta, p, pStar, dD, q, D, linear] using hcn
    have heq : increment n = chart + linear := by
      simpa [increment, chart, linear, mu, beta, theta, p,
        fiveNodeCompletionMultiplierChartNode,
        fiveNodeCompletionMultiplierChartWeight] using
        fiveNodeCompletionRawMultiplierLinearizedIncrement_eq_chart
          hlam data hcard external beta
            (fun n ↦ kappa * (theta (n + 1) - theta n) /
              (c - theta n) ^ 2) n
    rw [heq]
    have hsplit :
        (chart + linear) -
          (-4 * (p - pStar).2 / data.energy +
            2 * D * q n / data.energy) =
        (chart - (-4 * (p - pStar).2 / data.energy -
            2 * kappa / data.energy * dD.derivative.eval c)) +
          ((-2 * kappa / data.energy * dD.derivative.eval c + linear) -
            2 * D * q n / data.energy) := by ring
    rw [show fiveNodeOrbitMultiplierCoefficientPoint lam y n = p by rfl,
      show fiveNodeLimitMultiplierCoefficientPoint data = pStar by rfl,
      hsplit]
    exact (abs_add_le _ _).trans <| by
      calc
        _ ≤ K₁ * fiveNodeCompletionEnergyDefect data n ^ 2 +
            K₂ * fiveNodeCompletionEnergyDefect data n ^ 2 :=
          add_le_add hmn' hcn'
        _ = (K₁ + K₂) * fiveNodeCompletionEnergyDefect data n ^ 2 := by ring
  have hraw :=
    eventually_nonneg_fiveNodeCompletion_rawIncrement_of_radialTransverseExpansion
      hblock data hD (add_nonneg hK₁.le hK₂) q increment hq hrem
  simpa [FiveNodeCompletionConfluentRawInequality,
    mu, c, beta, kappa, theta, q, increment] using hraw

/-- The reflected confluent adapter.  For an external node to the right of
the repeated root, the negative retained nodal value is absorbed by using
its negation as the favorable transverse coefficient. -/
theorem fiveNodeCompletionConfluentLeftRawInequality_of_actualTransverseQ_and_cancellation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (cidx : Fin 5) {external : ι}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam *
          (X - C (orderedCompletionSpectrum hlam data hcard cidx)))
    (hexternal : external ∈ threeStepCompletionNeutralIndices data)
    (hexternalSide :
      orderedCompletionSpectrum hlam data hcard cidx < lam external)
    (hq : ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard
          (orderedCompletionSpectrum hlam data hcard cidx) n)
    (hcancel : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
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
        K * fiveNodeCompletionEnergyDefect data n ^ 2) :
    FiveNodeCompletionConfluentRawInequality
      hlam data hcard cidx external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let c := mu cidx
  let beta := fiveNodeCompletionConfluentBeta mu cidx (lam external)
  let kappa := fiveNodeCompletionConfluentKappa mu cidx (lam external)
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let q := fiveNodeCompletionActualContinuedTransverseQ
    hlam data hcard c
  let D0 := (Lagrange.nodal Finset.univ mu).eval (lam external)
  let D := -D0
  have hneutralCompleted :=
    fiveNodeCompletedNodalPolynomial_eval_neutral_of_factor
      hlam data hcard hfactor hexternal
  have hDfactor : D0 * (lam external - c) = -2 * data.energy := by
    simpa [D0, c, mu, fiveNodeCompletedNodalPolynomial_eq_lagrange,
      Polynomial.eval_mul] using hneutralCompleted
  have hD : 0 ≤ D := by
    have hgap : 0 < lam external - c := by
      exact sub_pos.mpr hexternalSide
    dsimp only [D]
    nlinarith [data.energy_pos]
  obtain ⟨K₂, hK₂, hcancel₂⟩ := hcancel
  obtain ⟨K₁, hK₁, hmult⟩ :=
    eventually_fiveNodeCompletion_confluent_actualMultiplierExpansion
      hlam hblock data hcard c hexternal beta kappa
        (fiveNodeCompletionConfluentInterpolation_canonical
          (orderedCompletionSpectrum_strictMono hlam data hcard).injective
          cidx (lam external))
  let increment : ℕ → ℝ := fun n ↦
    fiveNodeCompletionRawMultiplierLinearizedIncrement
      hlam data hcard external beta
        (fun n ↦ kappa * (theta (n + 1) - theta n) /
          (c - theta n) ^ 2) n
  have hrem : ∀ᶠ n in atTop,
      |increment n -
        (-4 * (fiveNodeOrbitMultiplierCoefficientPoint lam y n -
              fiveNodeLimitMultiplierCoefficientPoint data).2 /
            data.energy + 2 * D * q n / data.energy)| ≤
        (K₁ + K₂) * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    filter_upwards [hmult, hcancel₂] with n hmn hcn
    let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
    let pStar := fiveNodeLimitMultiplierCoefficientPoint data
    let dD := fiveNodeCoefficientProductFirstVariationPolynomial
      data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
        (p - pStar).2
    let linear := kappa * (theta (n + 1) - theta n) /
      (c - theta n) ^ 2
    let chart := fiveNodeCoefficientMultiplierLogSum
      (Fin.snoc mu (lam external)) (Fin.snoc beta (1 : ℝ)) p
    have hmn' :
        |chart - (-4 * (p - pStar).2 / data.energy -
          2 * kappa / data.energy * dD.derivative.eval c)| ≤
          K₁ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      simpa [chart, mu, c, beta, kappa, p, pStar, dD,
        Real.norm_eq_abs] using hmn
    have hcn' :
        |(-2 * kappa / data.energy * dD.derivative.eval c + linear) -
            2 * D * q n / data.energy| ≤
          K₂ * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      simpa [mu, c, kappa, theta, p, pStar, dD, q, D, D0, linear] using hcn
    have heq : increment n = chart + linear := by
      simpa [increment, chart, linear, mu, beta, theta, p,
        fiveNodeCompletionMultiplierChartNode,
        fiveNodeCompletionMultiplierChartWeight] using
        fiveNodeCompletionRawMultiplierLinearizedIncrement_eq_chart
          hlam data hcard external beta
            (fun n ↦ kappa * (theta (n + 1) - theta n) /
              (c - theta n) ^ 2) n
    rw [heq]
    have hsplit :
        (chart + linear) -
          (-4 * (p - pStar).2 / data.energy +
            2 * D * q n / data.energy) =
        (chart - (-4 * (p - pStar).2 / data.energy -
            2 * kappa / data.energy * dD.derivative.eval c)) +
          ((-2 * kappa / data.energy * dD.derivative.eval c + linear) -
            2 * D * q n / data.energy) := by ring
    rw [show fiveNodeOrbitMultiplierCoefficientPoint lam y n = p by rfl,
      show fiveNodeLimitMultiplierCoefficientPoint data = pStar by rfl,
      hsplit]
    exact (abs_add_le _ _).trans <| by
      calc
        _ ≤ K₁ * fiveNodeCompletionEnergyDefect data n ^ 2 +
            K₂ * fiveNodeCompletionEnergyDefect data n ^ 2 :=
          add_le_add hmn' hcn'
        _ = (K₁ + K₂) * fiveNodeCompletionEnergyDefect data n ^ 2 := by ring
  have hraw :=
    eventually_nonneg_fiveNodeCompletion_rawIncrement_of_radialTransverseExpansion
      hblock data hD (add_nonneg hK₁.le hK₂) q increment hq hrem
  simpa [FiveNodeCompletionConfluentRawInequality,
    mu, c, beta, kappa, theta, q, increment] using hraw

/-- The four distinct/confluent raw branches assemble into exactly
the pivot-side canonical datum consumed by the five-node endpoint-selection
closure. The case split here is only root exhaustiveness; no analytic
hypothesis is hidden by this packaging step. -/
theorem fiveNodeCompletionPivotSideCanonicalRawInequalityData_of_branchRawInequalities
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ)
    (hdistinctRight : ∀ {external : ι},
      external ∈ threeStepCompletionNeutralIndices data →
      lam external < alpha →
      (∀ i : Fin 5,
        alpha ≠ orderedCompletionSpectrum hlam data hcard i) →
      FiveNodeCompletionDistinctRightRawInequality
        hlam data hcard alpha external)
    (hdistinctLeft : ∀ {external : ι},
      external ∈ threeStepCompletionNeutralIndices data →
      alpha < lam external →
      (∀ i : Fin 5,
        alpha ≠ orderedCompletionSpectrum hlam data hcard i) →
      FiveNodeCompletionDistinctLeftRawInequality
        hlam data hcard alpha external)
    (hconfluentRight : ∀ (cidx : Fin 5) {external : ι},
      alpha = orderedCompletionSpectrum hlam data hcard cidx →
      external ∈ threeStepCompletionNeutralIndices data →
      lam external < alpha →
      FiveNodeCompletionConfluentRawInequality
        hlam data hcard cidx external)
    (hconfluentLeft : ∀ (cidx : Fin 5) {external : ι},
      alpha = orderedCompletionSpectrum hlam data hcard cidx →
      external ∈ threeStepCompletionNeutralIndices data →
      alpha < lam external →
      FiveNodeCompletionConfluentRawInequality
        hlam data hcard cidx external) :
    FiveNodeCompletionPivotSideCanonicalRawInequalityData
      hlam data hcard alpha := by
  let mu := orderedCompletionSpectrum hlam data hcard
  have hneutralOfMem (external : ι)
      (hexternal : external ∈ threeStepCompletionNeutralIndices data) :
      FiveNodeCompletionNeutralIndex data external := by
    simpa [FiveNodeCompletionNeutralIndex,
      ThreeStepCompletionNeutralIndex] using
        (mem_threeStepCompletionNeutralIndices_iff data external).1 hexternal
  change
    (mu 2 < alpha →
        (∀ k, FiveNodeCompletionNeutralIndex data k → lam k < alpha) →
          ∀ k ∈ threeStepCompletionNeutralIndices data,
            FiveNodeCompletionCanonicalRightRawInequality
              hlam data hcard alpha k) ∧
      (alpha < mu 2 →
        (∀ k, FiveNodeCompletionNeutralIndex data k → alpha < lam k) →
          ∀ k ∈ threeStepCompletionNeutralIndices data,
            FiveNodeCompletionCanonicalLeftRawInequality
              hlam data hcard alpha k)
  constructor
  · intro _ hall external hexternal
    have hexternalSide : lam external < alpha :=
      hall external (hneutralOfMem external hexternal)
    by_cases hnodes : ∀ i : Fin 5, alpha ≠ mu i
    · exact Or.inl ⟨hnodes,
        hdistinctRight hexternal hexternalSide (by simpa [mu] using hnodes)⟩
    · push_neg at hnodes
      obtain ⟨cidx, hcidx⟩ := hnodes
      exact Or.inr ⟨cidx, hcidx,
        hconfluentRight cidx (by simpa [mu] using hcidx)
          hexternal hexternalSide⟩
  · intro _ hall external hexternal
    have hexternalSide : alpha < lam external :=
      hall external (hneutralOfMem external hexternal)
    by_cases hnodes : ∀ i : Fin 5, alpha ≠ mu i
    · exact Or.inl ⟨hnodes,
        hdistinctLeft hexternal hexternalSide (by simpa [mu] using hnodes)⟩
    · push_neg at hnodes
      obtain ⟨cidx, hcidx⟩ := hnodes
      exact Or.inr ⟨cidx, hcidx,
        hconfluentLeft cidx (by simpa [mu] using hcidx)
          hexternal hexternalSide⟩

/-- Direct endpoint-selection consumer of the preceding root-exhaustive raw
branches.  This is the first result in this file whose conclusion is the
five-node rigidity premise used by the restart-three completion closure. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_branchRawInequalities
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (honeSided : FiveNodeCompletionNeutralIndicesOneSided data alpha)
    (hdistinctRight : ∀ {external : ι},
      external ∈ threeStepCompletionNeutralIndices data →
      lam external < alpha →
      (∀ i : Fin 5,
        alpha ≠ orderedCompletionSpectrum hlam data hcard i) →
      FiveNodeCompletionDistinctRightRawInequality
        hlam data hcard alpha external)
    (hdistinctLeft : ∀ {external : ι},
      external ∈ threeStepCompletionNeutralIndices data →
      alpha < lam external →
      (∀ i : Fin 5,
        alpha ≠ orderedCompletionSpectrum hlam data hcard i) →
      FiveNodeCompletionDistinctLeftRawInequality
        hlam data hcard alpha external)
    (hconfluentRight : ∀ (cidx : Fin 5) {external : ι},
      alpha = orderedCompletionSpectrum hlam data hcard cidx →
      external ∈ threeStepCompletionNeutralIndices data →
      lam external < alpha →
      FiveNodeCompletionConfluentRawInequality
        hlam data hcard cidx external)
    (hconfluentLeft : ∀ (cidx : Fin 5) {external : ι},
      alpha = orderedCompletionSpectrum hlam data hcard cidx →
      external ∈ threeStepCompletionNeutralIndices data →
      alpha < lam external →
      FiveNodeCompletionConfluentRawInequality
        hlam data hcard cidx external) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  have hcanonical :=
    fiveNodeCompletionPivotSideCanonicalRawInequalityData_of_branchRawInequalities
      hlam data hcard alpha hdistinctRight hdistinctLeft
        hconfluentRight hconfluentLeft
  intro _
  exact
    fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_pivotSideCanonicalRawData
      hlam hblock hnonzero data hcard hfactor hneutral hcanonical honeSided

/-! ## The resultant-free divided-difference identity -/

/-- Exact first variation in the collision-safe five-node presentation. The
completion first variation is the divided difference of `D_J U` at the
moving pivot. Evaluating that divided difference at the missing root uses
only the nonzero pivot--missing-root gap; in particular, no value of a
factor resultant and no value of `D_J` at the missing root is divided out. -/
theorem fiveNode_completionFirstVariation_eval_missingRoot
    (mu : Fin 5 → ℝ) {theta alpha a e : ℝ}
    (hgap : alpha ≠ theta) :
    let D := Lagrange.nodal Finset.univ mu
    let g := alpha - theta
    let U := C (a / g) * (X - C alpha) - C e * (X - C theta)
    (sixNodeDividedDifference (D * U) theta).eval alpha =
      -D.eval alpha * e + D.eval theta / g * a := by
  dsimp only
  let D := Lagrange.nodal Finset.univ mu
  let g := alpha - theta
  let U := C (a / g) * (X - C alpha) - C e * (X - C theta)
  have hg : g ≠ 0 := sub_ne_zero.mpr hgap
  have hdiv := sixNodeDividedDifference_eval (D * U) theta alpha
  have hUtheta : U.eval theta = -a := by
    dsimp [U, g]
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    field_simp [hg]
    ring
  have hUalpha : U.eval alpha = -g * e := by
    dsimp [U, g]
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    ring
  simp only [eval_mul, hUtheta, hUalpha] at hdiv
  change (sixNodeDividedDifference (D * U) theta).eval alpha =
    -D.eval alpha * e + D.eval theta / g * a
  field_simp [hg]
  linear_combination hdiv

/-- Confluent first variation at a collision of the missing root with a retained
node. Differentiating the divided-difference identity produces the
additional `-D(theta) a / g²` term; this is exactly the term cancelled by
the squared moving-root correction in the moving-root cancellation. No factor resultant occurs. -/
theorem fiveNode_completionFirstVariation_deriv_missingRoot
    (mu : Fin 5 → ℝ) {theta alpha a e : ℝ}
    (hgap : alpha ≠ theta)
    (hnode : (Lagrange.nodal Finset.univ mu).eval alpha = 0) :
    let D := Lagrange.nodal Finset.univ mu
    let g := alpha - theta
    let U := C (a / g) * (X - C alpha) - C e * (X - C theta)
    (sixNodeDividedDifference (D * U) theta).derivative.eval alpha =
      -D.derivative.eval alpha * e - D.eval theta / g ^ 2 * a := by
  dsimp only
  let D := Lagrange.nodal Finset.univ mu
  let g := alpha - theta
  let U := C (a / g) * (X - C alpha) - C e * (X - C theta)
  let G := sixNodeDividedDifference (D * U) theta
  have hg : g ≠ 0 := sub_ne_zero.mpr hgap
  have hG := fiveNode_completionFirstVariation_eval_missingRoot
    mu (theta := theta) (alpha := alpha) (a := a) (e := e) hgap
  have hGalpha : G.eval alpha = D.eval theta / g * a := by
    simpa [G, D, g, U, hnode] using hG
  have hfactor := sixNodeDividedDifference_factor (D * U) theta
  have hderiv := congrArg Polynomial.derivative hfactor
  have hderivEval := congrArg (fun F : ℝ[X] ↦ F.eval alpha) hderiv
  have hUalpha : U.eval alpha = -g * e := by
    dsimp [U, g]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  change G.derivative.eval alpha =
    -D.derivative.eval alpha * e - D.eval theta / g ^ 2 * a
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, Polynomial.derivative_one,
    Polynomial.derivative_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_zero, Polynomial.eval_C, Polynomial.eval_X,
    one_mul, sub_zero, add_zero] at hderivEval
  rw [hUalpha, show D.eval alpha = 0 by simpa [D] using hnode,
    zero_mul, add_zero, hGalpha] at hderivEval
  have hderivEval' :
      D.eval theta / g * a + g * G.derivative.eval alpha =
        D.derivative.eval alpha * (-g * e) := by
    simpa only [G, g] using hderivEval
  field_simp [hg]
  field_simp [hg] at hderivEval'
  linear_combination hderivEval'

/-! ## Exact interpolation factors -/

/-- Interpolation factors in the distinct-root chart: when the canonical degree-five
interpolation identity is applied to the retained nodal polynomial, all
five retained values vanish. Thus the missing-root coefficient converts
the missing-root value exactly into the external value. -/
theorem fiveNodeCompletionDistinctBetaAlpha_mul_nodal_eval
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha h : ℝ} (halpha : ∀ i, alpha ≠ mu i) :
    fiveNodeCompletionDistinctBetaAlpha mu alpha h *
        (Lagrange.nodal Finset.univ mu).eval alpha =
      (Lagrange.nodal Finset.univ mu).eval h := by
  let D := Lagrange.nodal Finset.univ mu
  have hD : D.IsMonicOfDegree 5 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simp [D, Lagrange.natDegree_nodal]
  have hdegree : D.degree < (6 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hD.monic.ne_zero,
      hD.natDegree_eq]
    norm_num
  have hnode (i : Fin 5) : D.eval (mu i) = 0 := by
    simpa [D] using Lagrange.eval_nodal_at_node
      (v := mu) (s := Finset.univ) (Finset.mem_univ i)
  have hinterp := fiveNodeCompletionDistinctInterpolation_canonical
    hmu (h := h) halpha D hdegree
  simp only [hnode, mul_zero, Finset.sum_const_zero, zero_add] at hinterp
  exact hinterp.symm

/-- Interpolation factors in the confluent chart: applying canonical Hermite
interpolation to the retained nodal polynomial leaves only the derivative
datum at the repeated root. -/
theorem fiveNodeCompletionConfluentKappa_mul_nodal_derivative_eval
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (cidx : Fin 5) (h : ℝ) :
    fiveNodeCompletionConfluentKappa mu cidx h *
        (Lagrange.nodal Finset.univ mu).derivative.eval (mu cidx) =
      (Lagrange.nodal Finset.univ mu).eval h := by
  let D := Lagrange.nodal Finset.univ mu
  have hD : D.IsMonicOfDegree 5 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simp [D, Lagrange.natDegree_nodal]
  have hdegree : D.degree < (6 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hD.monic.ne_zero,
      hD.natDegree_eq]
    norm_num
  have hnode (i : Fin 5) : D.eval (mu i) = 0 := by
    simpa [D] using Lagrange.eval_nodal_at_node
      (v := mu) (s := Finset.univ) (Finset.mem_univ i)
  have hinterp := fiveNodeCompletionConfluentInterpolation_canonical
    hmu cidx h D hdegree
  simp only [hnode, mul_zero, Finset.sum_const_zero, zero_add] at hinterp
  exact hinterp.symm

/-! ## Exact moving-root cancellation -/

/-- The distinct first variation and the linear root shear
cancel exactly after the interpolation conversion. Written with
the denominator `alpha - theta`, this single identity is the linear term
used by both reflected pivot-side cocycles. -/
theorem fiveNodeCompletionDistinct_B843_exact_cancellation
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {theta alpha h H a e : ℝ}
    (hH : H ≠ 0) (hgap : alpha ≠ theta)
    (halpha : ∀ i, alpha ≠ mu i) :
    let D := Lagrange.nodal Finset.univ mu
    let g := alpha - theta
    let U := C (a / g) * (X - C alpha) - C e * (X - C theta)
    let dD := sixNodeDividedDifference (D * U) theta
    let betaAlpha := fiveNodeCompletionDistinctBetaAlpha mu alpha h
    let dtheta := -2 * D.eval theta / H * a
    (-2 * betaAlpha / H * dD.eval alpha -
          betaAlpha * dtheta / g =
      2 * D.eval h / H * e) := by
  dsimp only
  let D := Lagrange.nodal Finset.univ mu
  let g := alpha - theta
  let U := C (a / g) * (X - C alpha) - C e * (X - C theta)
  let dD := sixNodeDividedDifference (D * U) theta
  let betaAlpha := fiveNodeCompletionDistinctBetaAlpha mu alpha h
  let dtheta := -2 * D.eval theta / H * a
  have hg : g ≠ 0 := sub_ne_zero.mpr hgap
  have hdD : dD.eval alpha =
      -D.eval alpha * e + D.eval theta / g * a := by
    simpa [D, g, U, dD] using
      fiveNode_completionFirstVariation_eval_missingRoot
        mu (theta := theta) (alpha := alpha) (a := a) (e := e) hgap
  have hbeta : betaAlpha * D.eval alpha = D.eval h := by
    simpa [D, betaAlpha] using
      fiveNodeCompletionDistinctBetaAlpha_mul_nodal_eval
        hmu (h := h) halpha
  change -2 * betaAlpha / H * dD.eval alpha -
      betaAlpha * dtheta / g = 2 * D.eval h / H * e
  rw [hdD, ← hbeta]
  dsimp only [dtheta]
  field_simp [hH, hg]
  ring

/-- The confluent first variation and the squared-denominator
root correction cancel exactly. The identity uses only
the retained nodal polynomial and remains meaningful at the repeated
missing-root collision. -/
theorem fiveNodeCompletionConfluent_B855_exact_cancellation
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (cidx : Fin 5) {theta h H a e : ℝ}
    (hH : H ≠ 0) (hgap : mu cidx ≠ theta) :
    let D := Lagrange.nodal Finset.univ mu
    let c := mu cidx
    let g := c - theta
    let U := C (a / g) * (X - C c) - C e * (X - C theta)
    let dD := sixNodeDividedDifference (D * U) theta
    let kappa := fiveNodeCompletionConfluentKappa mu cidx h
    let dtheta := -2 * D.eval theta / H * a
    (-2 * kappa / H * dD.derivative.eval c +
          kappa * dtheta / g ^ 2 =
      2 * D.eval h / H * e) := by
  dsimp only
  let D := Lagrange.nodal Finset.univ mu
  let c := mu cidx
  let g := c - theta
  let U := C (a / g) * (X - C c) - C e * (X - C theta)
  let dD := sixNodeDividedDifference (D * U) theta
  let kappa := fiveNodeCompletionConfluentKappa mu cidx h
  let dtheta := -2 * D.eval theta / H * a
  have hg : g ≠ 0 := sub_ne_zero.mpr hgap
  have hnode : D.eval c = 0 := by
    simpa [D, c] using Lagrange.eval_nodal_at_node
      (v := mu) (s := Finset.univ) (Finset.mem_univ cidx)
  have hdD : dD.derivative.eval c =
      -D.derivative.eval c * e - D.eval theta / g ^ 2 * a := by
    simpa [D, c, g, U, dD] using
      fiveNode_completionFirstVariation_deriv_missingRoot
        mu (theta := theta) (alpha := c) (a := a) (e := e)
          hgap hnode
  have hkappa : kappa * D.derivative.eval c = D.eval h := by
    simpa [D, c, kappa] using
      fiveNodeCompletionConfluentKappa_mul_nodal_derivative_eval
        hmu cidx h
  change -2 * kappa / H * dD.derivative.eval c +
      kappa * dtheta / g ^ 2 = 2 * D.eval h / H * e
  rw [hdD, ← hkappa]
  dsimp only [dtheta]
  field_simp [hH, hg]
  ring

/-! ## Exact quadratic remainder in the coefficient product -/

/-- The monic cubic with displaced lower coefficients is the original
monic cubic plus its lower-coefficient variation. This elementary identity
keeps the remainder completely explicit. -/
theorem generalMonicPolynomial_three_add_eq_add_lowerVariation
    (a da : Fin 3 → ℝ) :
    generalMonicPolynomial 3 (a + da) =
      generalMonicPolynomial 3 a +
        monicCubicLowerVariationPolynomial da := by
  apply Polynomial.funext
  intro t
  simp [generalMonicPolynomial, monicCubicLowerVariationPolynomial,
    Fin.sum_univ_succ]
  ring

/-- Exact quadratic remainder after subtracting the first
variation from the displaced cubic product. There is no resultant or root
denominator: the remainder is just the product of the two lower-cubic
variations. -/
theorem fiveNodeCoefficientProductDisplacement_sub_firstVariation
    (a b da db : Fin 3 → ℝ) (x dx : ℝ) :
    (generalMonicPolynomial 3 (a + da) *
          generalMonicPolynomial 3 (b + db) - C (x + dx)) -
        (generalMonicPolynomial 3 a * generalMonicPolynomial 3 b - C x) -
        fiveNodeCoefficientProductFirstVariationPolynomial a b da db dx =
      monicCubicLowerVariationPolynomial da *
        monicCubicLowerVariationPolynomial db := by
  rw [generalMonicPolynomial_three_add_eq_add_lowerVariation,
    generalMonicPolynomial_three_add_eq_add_lowerVariation]
  unfold fiveNodeCoefficientProductFirstVariationPolynomial
  simp only [map_add]
  ring

/-- Distinct-root evaluation of the preceding exact quadratic remainder. -/
theorem fiveNodeCoefficientProductDisplacement_eval_sub_firstVariation
    (a b da db : Fin 3 → ℝ) (x dx t : ℝ) :
    ((generalMonicPolynomial 3 (a + da) *
            generalMonicPolynomial 3 (b + db) - C (x + dx)) -
          (generalMonicPolynomial 3 a * generalMonicPolynomial 3 b - C x) -
          fiveNodeCoefficientProductFirstVariationPolynomial a b da db dx).eval t =
      monicCubicLowerVariationEval da t *
        monicCubicLowerVariationEval db t := by
  rw [fiveNodeCoefficientProductDisplacement_sub_firstVariation]
  simp

/-- Confluent derivative evaluation of the same quadratic remainder. -/
theorem fiveNodeCoefficientProductDisplacement_derivative_eval_sub_firstVariation
    (a b da db : Fin 3 → ℝ) (x dx t : ℝ) :
    ((generalMonicPolynomial 3 (a + da) *
            generalMonicPolynomial 3 (b + db) - C (x + dx)) -
          (generalMonicPolynomial 3 a * generalMonicPolynomial 3 b - C x) -
          fiveNodeCoefficientProductFirstVariationPolynomial a b da db dx).derivative.eval t =
      (monicCubicLowerVariationPolynomial da).derivative.eval t *
          monicCubicLowerVariationEval db t +
        monicCubicLowerVariationEval da t *
          (monicCubicLowerVariationPolynomial db).derivative.eval t := by
  rw [fiveNodeCoefficientProductDisplacement_sub_firstVariation]
  simp

/-- Evaluation of a lower-cubic variation is bounded by its coefficient
sup norm with an explicit polynomial weight. -/
theorem abs_monicCubicLowerVariationEval_le
    (d : Fin 3 → ℝ) (t : ℝ) :
    |monicCubicLowerVariationEval d t| ≤
      (1 + |t| + |t| ^ 2) * ‖d‖ := by
  have hd (i : Fin 3) : |d i| ≤ ‖d‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm d i
  unfold monicCubicLowerVariationEval
  calc
    |(d 2 * t ^ 2 + d 1 * t) + d 0| ≤
        |d 2 * t ^ 2 + d 1 * t| + |d 0| := abs_add_le _ _
    _ ≤ |d 2 * t ^ 2| + |d 1 * t| + |d 0| := by
      have h := abs_add_le (d 2 * t ^ 2) (d 1 * t)
      linarith
    _ = |d 2| * |t| ^ 2 + |d 1| * |t| + |d 0| := by
      rw [abs_mul, abs_pow, abs_mul]
    _ ≤ ‖d‖ * |t| ^ 2 + ‖d‖ * |t| + ‖d‖ := by
      exact add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_right (hd 2) (sq_nonneg |t|))
          (mul_le_mul_of_nonneg_right (hd 1) (abs_nonneg t)))
        (hd 0)
    _ = (1 + |t| + |t| ^ 2) * ‖d‖ := by ring

/-- The derivative evaluation of a lower-cubic variation has the analogous
explicit coefficient bound. -/
theorem abs_monicCubicLowerVariationPolynomial_derivative_eval_le
    (d : Fin 3 → ℝ) (t : ℝ) :
    |(monicCubicLowerVariationPolynomial d).derivative.eval t| ≤
      (1 + 2 * |t|) * ‖d‖ := by
  have hd (i : Fin 3) : |d i| ≤ ‖d‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm d i
  have heval :
      (monicCubicLowerVariationPolynomial d).derivative.eval t =
        2 * d 2 * t + d 1 := by
    simp [monicCubicLowerVariationPolynomial, Fin.sum_univ_succ]
    ring
  rw [heval]
  calc
    |2 * d 2 * t + d 1| ≤ |2 * d 2 * t| + |d 1| := abs_add_le _ _
    _ = 2 * |t| * |d 2| + |d 1| := by
      rw [abs_mul, abs_mul]
      norm_num
      ring
    _ ≤ 2 * |t| * ‖d‖ + ‖d‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hd 2)
          (mul_nonneg (by norm_num) (abs_nonneg t)))
        (hd 1)
    _ = (1 + 2 * |t|) * ‖d‖ := by ring

/-- Quantitative distinct evaluation of the exact product remainder. -/
theorem abs_fiveNodeCoefficientProductDisplacement_eval_sub_firstVariation_le
    (a b da db : Fin 3 → ℝ) (x dx t : ℝ) :
    |((generalMonicPolynomial 3 (a + da) *
            generalMonicPolynomial 3 (b + db) - C (x + dx)) -
          (generalMonicPolynomial 3 a * generalMonicPolynomial 3 b - C x) -
          fiveNodeCoefficientProductFirstVariationPolynomial a b da db dx).eval t| ≤
      (1 + |t| + |t| ^ 2) ^ 2 * ‖da‖ * ‖db‖ := by
  rw [fiveNodeCoefficientProductDisplacement_eval_sub_firstVariation,
    abs_mul]
  have hda := abs_monicCubicLowerVariationEval_le da t
  have hdb := abs_monicCubicLowerVariationEval_le db t
  let C0 := 1 + |t| + |t| ^ 2
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  calc
    |monicCubicLowerVariationEval da t| *
          |monicCubicLowerVariationEval db t| ≤
        (C0 * ‖da‖) * |monicCubicLowerVariationEval db t| :=
      mul_le_mul_of_nonneg_right (by simpa [C0] using hda) (abs_nonneg _)
    _ ≤ (C0 * ‖da‖) * (C0 * ‖db‖) :=
      mul_le_mul_of_nonneg_left (by simpa [C0] using hdb)
        (mul_nonneg hC0 (norm_nonneg _))
    _ = (1 + |t| + |t| ^ 2) ^ 2 * ‖da‖ * ‖db‖ := by
      dsimp only [C0]
      ring

/-- Quantitative confluent derivative evaluation of the same exact
quadratic remainder. -/
theorem abs_fiveNodeCoefficientProductDisplacement_derivative_eval_sub_firstVariation_le
    (a b da db : Fin 3 → ℝ) (x dx t : ℝ) :
    |((generalMonicPolynomial 3 (a + da) *
            generalMonicPolynomial 3 (b + db) - C (x + dx)) -
          (generalMonicPolynomial 3 a * generalMonicPolynomial 3 b - C x) -
          fiveNodeCoefficientProductFirstVariationPolynomial a b da db dx).derivative.eval t| ≤
      2 * (1 + |t| + |t| ^ 2) * (1 + 2 * |t|) *
        ‖da‖ * ‖db‖ := by
  rw [fiveNodeCoefficientProductDisplacement_derivative_eval_sub_firstVariation]
  have hda0 := abs_monicCubicLowerVariationEval_le da t
  have hdb0 := abs_monicCubicLowerVariationEval_le db t
  have hda1 :=
    abs_monicCubicLowerVariationPolynomial_derivative_eval_le da t
  have hdb1 :=
    abs_monicCubicLowerVariationPolynomial_derivative_eval_le db t
  calc
    |(monicCubicLowerVariationPolynomial da).derivative.eval t *
          monicCubicLowerVariationEval db t +
        monicCubicLowerVariationEval da t *
          (monicCubicLowerVariationPolynomial db).derivative.eval t| ≤
      |(monicCubicLowerVariationPolynomial da).derivative.eval t| *
          |monicCubicLowerVariationEval db t| +
          |monicCubicLowerVariationEval da t| *
          |(monicCubicLowerVariationPolynomial db).derivative.eval t| := by
        have h := abs_add_le
          ((monicCubicLowerVariationPolynomial da).derivative.eval t *
            monicCubicLowerVariationEval db t)
          (monicCubicLowerVariationEval da t *
            (monicCubicLowerVariationPolynomial db).derivative.eval t)
        simpa only [abs_mul] using h
    _ ≤ ((1 + 2 * |t|) * ‖da‖) *
          ((1 + |t| + |t| ^ 2) * ‖db‖) +
        ((1 + |t| + |t| ^ 2) * ‖da‖) *
          ((1 + 2 * |t|) * ‖db‖) := by
      apply add_le_add
      · exact mul_le_mul hda1 hdb0 (abs_nonneg _)
          (mul_nonneg (by positivity) (norm_nonneg _))
      · exact mul_le_mul hda0 hdb1 (abs_nonneg _)
          (mul_nonneg (by positivity) (norm_nonneg _))
    _ = 2 * (1 + |t| + |t| ^ 2) * (1 + 2 * |t|) *
          ‖da‖ * ‖db‖ := by ring

/-- Coefficient-point form of the distinct quadratic product bound.  The
two lower-cubic displacements are automatically bounded by the norm of the
full multiplier coefficient displacement. -/
theorem abs_fiveNodeMultiplierCoefficientProductDisplacement_eval_sub_firstVariation_le
    (p pStar : FiveNodeMultiplierCoefficientPoint) (t : ℝ) :
    |((generalMonicPolynomial 3 p.1.1 * generalMonicPolynomial 3 p.1.2 -
            C p.2) -
          (generalMonicPolynomial 3 pStar.1.1 *
              generalMonicPolynomial 3 pStar.1.2 - C pStar.2) -
          fiveNodeCoefficientProductFirstVariationPolynomial
            pStar.1.1 pStar.1.2 (p - pStar).1.1 (p - pStar).1.2
              (p - pStar).2).eval t| ≤
      (1 + |t| + |t| ^ 2) ^ 2 * ‖p - pStar‖ ^ 2 := by
  let dp := p - pStar
  have heven : pStar.1.1 + dp.1.1 = p.1.1 := by
    funext j
    simp [dp]
  have hodd : pStar.1.2 + dp.1.2 = p.1.2 := by
    funext j
    simp [dp]
  have hscale : pStar.2 + dp.2 = p.2 := by simp [dp]
  have hraw :=
    abs_fiveNodeCoefficientProductDisplacement_eval_sub_firstVariation_le
      pStar.1.1 pStar.1.2 dp.1.1 dp.1.2 pStar.2 dp.2 t
  rw [heven, hodd, hscale] at hraw
  have hdeven : ‖dp.1.1‖ ≤ ‖dp‖ := by
    simp only [Prod.norm_def]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hdodd : ‖dp.1.2‖ ≤ ‖dp‖ := by
    simp only [Prod.norm_def]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hC : 0 ≤ (1 + |t| + |t| ^ 2) ^ 2 := sq_nonneg _
  calc
    _ ≤ (1 + |t| + |t| ^ 2) ^ 2 * ‖dp.1.1‖ * ‖dp.1.2‖ := by
      simpa only [dp] using hraw
    _ ≤ (1 + |t| + |t| ^ 2) ^ 2 * ‖dp‖ * ‖dp‖ := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hdeven hC) hdodd (norm_nonneg _)
          (mul_nonneg hC (norm_nonneg _))
    _ = (1 + |t| + |t| ^ 2) ^ 2 * ‖p - pStar‖ ^ 2 := by
      dsimp only [dp]
      ring

/-- Coefficient-point form of the confluent quadratic product bound. -/
theorem abs_fiveNodeMultiplierCoefficientProductDisplacement_derivative_eval_sub_firstVariation_le
    (p pStar : FiveNodeMultiplierCoefficientPoint) (t : ℝ) :
    |((generalMonicPolynomial 3 p.1.1 * generalMonicPolynomial 3 p.1.2 -
            C p.2) -
          (generalMonicPolynomial 3 pStar.1.1 *
              generalMonicPolynomial 3 pStar.1.2 - C pStar.2) -
          fiveNodeCoefficientProductFirstVariationPolynomial
            pStar.1.1 pStar.1.2 (p - pStar).1.1 (p - pStar).1.2
              (p - pStar).2).derivative.eval t| ≤
      2 * (1 + |t| + |t| ^ 2) * (1 + 2 * |t|) *
        ‖p - pStar‖ ^ 2 := by
  let dp := p - pStar
  have heven : pStar.1.1 + dp.1.1 = p.1.1 := by
    funext j
    simp [dp]
  have hodd : pStar.1.2 + dp.1.2 = p.1.2 := by
    funext j
    simp [dp]
  have hscale : pStar.2 + dp.2 = p.2 := by simp [dp]
  have hraw :=
    abs_fiveNodeCoefficientProductDisplacement_derivative_eval_sub_firstVariation_le
      pStar.1.1 pStar.1.2 dp.1.1 dp.1.2 pStar.2 dp.2 t
  rw [heven, hodd, hscale] at hraw
  have hdeven : ‖dp.1.1‖ ≤ ‖dp‖ := by
    simp only [Prod.norm_def]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hdodd : ‖dp.1.2‖ ≤ ‖dp‖ := by
    simp only [Prod.norm_def]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hC : 0 ≤ 2 * (1 + |t| + |t| ^ 2) * (1 + 2 * |t|) := by
    positivity
  calc
    _ ≤ 2 * (1 + |t| + |t| ^ 2) * (1 + 2 * |t|) *
          ‖dp.1.1‖ * ‖dp.1.2‖ := by
      simpa only [dp] using hraw
    _ ≤ 2 * (1 + |t| + |t| ^ 2) * (1 + 2 * |t|) *
          ‖dp‖ * ‖dp‖ := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hdeven hC) hdodd (norm_nonneg _)
          (mul_nonneg hC (norm_nonneg _))
    _ = 2 * (1 + |t| + |t| ^ 2) * (1 + 2 * |t|) *
          ‖p - pStar‖ ^ 2 := by
      dsimp only [dp]
      ring

/-- Actual-tail distinct specialization: the full nonlinear cubic-product
displacement differs from its first variation by the required
quadratic energy-defect scale. -/
theorem eventually_fiveNodeCompletion_coefficientProduct_eval_remainder_le_energyDefect_sq
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    [Fintype ι] [DecidableEq ι]
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      |((generalMonicPolynomial 3 p.1.1 *
              generalMonicPolynomial 3 p.1.2 - C p.2) -
            (generalMonicPolynomial 3 data.cEven *
              generalMonicPolynomial 3 data.cOdd - C data.energy) -
            dD).eval t| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨C0, hC0, hbound⟩ :=
    eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_limit_le_defect
      hblock data
  let A := (1 + |t| + |t| ^ 2) ^ 2
  let K := A * C0 ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  have hK : 0 < K := mul_pos hA (sq_pos_of_pos hC0)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound] with n hn
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  have hproduct :=
    abs_fiveNodeMultiplierCoefficientProductDisplacement_eval_sub_firstVariation_le
      p pStar t
  have hdefect : 0 ≤ fiveNodeCompletionEnergyDefect data n := by
    unfold fiveNodeCompletionEnergyDefect
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ (threeStepOrbit_energy_mono hblock) hm⟩
  calc
    _ ≤ A * ‖p - pStar‖ ^ 2 := by
      simpa [A, p, pStar, dD, fiveNodeLimitMultiplierCoefficientPoint]
        using hproduct
    _ ≤ A * (C0 * fiveNodeCompletionEnergyDefect data n) ^ 2 := by
      gcongr
    _ = K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      dsimp only [K]
      ring

/-- Actual-tail confluent derivative specialization of the same product
remainder. -/
theorem eventually_fiveNodeCompletion_coefficientProduct_derivative_eval_remainder_le_energyDefect_sq
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    [Fintype ι] [DecidableEq ι]
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      |((generalMonicPolynomial 3 p.1.1 *
              generalMonicPolynomial 3 p.1.2 - C p.2) -
            (generalMonicPolynomial 3 data.cEven *
              generalMonicPolynomial 3 data.cOdd - C data.energy) -
            dD).derivative.eval t| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨C0, hC0, hbound⟩ :=
    eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_limit_le_defect
      hblock data
  let A := 2 * (1 + |t| + |t| ^ 2) * (1 + 2 * |t|)
  let K := A * C0 ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  have hK : 0 < K := mul_pos hA (sq_pos_of_pos hC0)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound] with n hn
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  have hproduct :=
    abs_fiveNodeMultiplierCoefficientProductDisplacement_derivative_eval_sub_firstVariation_le
      p pStar t
  have hdefect : 0 ≤ fiveNodeCompletionEnergyDefect data n := by
    unfold fiveNodeCompletionEnergyDefect
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ (threeStepOrbit_energy_mono hblock) hm⟩
  calc
    _ ≤ A * ‖p - pStar‖ ^ 2 := by
      simpa [A, p, pStar, dD, fiveNodeLimitMultiplierCoefficientPoint]
        using hproduct
    _ ≤ A * (C0 * fiveNodeCompletionEnergyDefect data n) ^ 2 := by
      gcongr
    _ = K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      dsimp only [K]
      ring

/-! ## Collision-safe form of the curvature -/

/-- A lower-gap cubic stays strictly positive on the *closed* pivot gap.
The strictness at the endpoints is important: its three roots lie in the
other node gaps. -/
private theorem fiveNodeCubicLowerGapPattern_eval_pos_on_Icc
    {lam : Fin 5 → ℝ} {P : ℝ[X]}
    (hP : FiveNodeCubicLowerGapPattern lam P) :
    ∀ t ∈ Set.Icc (lam 1) (lam 2), 0 < P.eval t := by
  rintro t ⟨htl, htr⟩
  rcases hP with ⟨a, b, c, rfl, ha, hb, hc⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  have hta : 0 < t - a := sub_pos.mpr (lt_of_lt_of_le ha.2 htl)
  have htb : t - b < 0 := sub_neg.mpr (lt_of_le_of_lt htr hb.1)
  have htc : t - c < 0 :=
    sub_neg.mpr (lt_of_le_of_lt htr
      (lt_trans hb.1 (lt_trans hb.2 hc.1)))
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hta htb) htc

/-- The reflected closed-gap sign for an upper-gap cubic. -/
private theorem fiveNodeCubicUpperGapPattern_eval_neg_on_Icc
    {lam : Fin 5 → ℝ} {P : ℝ[X]}
    (hP : FiveNodeCubicUpperGapPattern lam P) :
    ∀ t ∈ Set.Icc (lam 2) (lam 3), P.eval t < 0 := by
  rintro t ⟨htl, htr⟩
  rcases hP with ⟨a, b, c, rfl, ha, hb, hc⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  have hta : 0 < t - a :=
    sub_pos.mpr (lt_trans (lt_trans ha.2 hb.1)
      (lt_of_lt_of_le hb.2 htl))
  have htb : 0 < t - b := sub_pos.mpr (lt_of_lt_of_le hb.2 htl)
  have htc : t - c < 0 := sub_neg.mpr (lt_of_le_of_lt htr hc.1)
  exact mul_neg_of_pos_of_neg (mul_pos hta htb) htc

/-- Resultant-free endpoint factorization on the closed lower pivot interval. The
curvature is exactly the pivot boundary distance times a strictly positive
factor. No coprimality hypothesis occurs, so the statement continues
unchanged through simple and tied common-root collisions. -/
theorem fiveNodeMissingRootCurvature_lower_closed_factorization
    {lam : Fin 5 → ℝ} {P Q : ℝ[X]} {C0 theta alpha : ℝ}
    (hord : FiveNodeStrictOrder lam)
    (hP : FiveNodeCubicLowerSecondKindInterlacing lam alpha P)
    (hQ : FiveNodeCubicLowerSecondKindInterlacing lam alpha Q)
    (hC0 : 0 < C0)
    (htheta : theta ∈ Set.Icc (lam 1) (lam 2)) :
    ∃ c : ℝ, 0 < c ∧
      fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial lam alpha)
          C0 theta alpha =
        (theta - lam 1) * (lam 2 - theta) * c := by
  have hPt : 0 < P.eval theta :=
    fiveNodeCubicLowerGapPattern_eval_pos_on_Icc
      (lowerSecondKindInterlacing.toGapPattern hP) theta htheta
  have hQt : 0 < Q.eval theta :=
    fiveNodeCubicLowerGapPattern_eval_pos_on_Icc
      (lowerSecondKindInterlacing.toGapPattern hQ) theta htheta
  have hPa : P.eval alpha < 0 :=
    cubic_neg_at_alpha_of_lowerSecondKindInterlacing hord hP
  have hQa : Q.eval alpha < 0 :=
    cubic_neg_at_alpha_of_lowerSecondKindInterlacing hord hQ
  have hratioP : P.eval theta / P.eval alpha < 0 :=
    div_neg_of_pos_of_neg hPt hPa
  have hratioQ : Q.eval theta / Q.eval alpha < 0 :=
    div_neg_of_pos_of_neg hQt hQa
  have hratio :
      P.eval theta / P.eval alpha + Q.eval theta / Q.eval alpha < 0 :=
    add_neg hratioP hratioQ
  have h0 : 0 < theta - lam 0 := by
    exact sub_pos.mpr (lt_of_lt_of_le hord.1 htheta.1)
  have h3 : theta - lam 3 < 0 := by
    exact sub_neg.mpr (lt_of_le_of_lt htheta.2 hord.2.2.1)
  have h4 : theta - lam 4 < 0 := by
    exact sub_neg.mpr
      (lt_of_le_of_lt htheta.2 (lt_trans hord.2.2.1 hord.2.2.2))
  have halpha : lam 2 < alpha := by
    obtain ⟨a, b, d, hfac, haGap, hb, hd, hba, had⟩ := hP
    exact hb.1.trans hba
  have ha : theta - alpha < 0 := by
    exact sub_neg.mpr (lt_of_le_of_lt htheta.2 halpha)
  let dunit : ℝ :=
    -((theta - lam 0) * (theta - lam 3) *
      (theta - lam 4) * (theta - alpha))
  have hdunit : 0 < dunit := by
    dsimp only [dunit]
    have hprod :
        (theta - lam 0) * (theta - lam 3) *
            (theta - lam 4) * (theta - alpha) < 0 := by
      exact mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h0 h3) h4) ha
    exact neg_pos.mpr hprod
  let c : ℝ := -(dunit / C0) *
    (P.eval theta / P.eval alpha + Q.eval theta / Q.eval alpha)
  have hc : 0 < c := by
    dsimp only [c]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos hdunit hC0)) hratio
  refine ⟨c, hc, ?_⟩
  have hD :
      (fiveNodeCompletedNodalPolynomial lam alpha).eval theta =
        (theta - lam 1) * (lam 2 - theta) * dunit := by
    simp [fiveNodeCompletedNodalPolynomial, dunit]
    ring
  unfold fiveNodeMissingRootCurvature
  rw [hD]
  dsimp only [c]
  ring

/-- Reflected resultant-free factorization on the closed upper
pivot interval. -/
theorem fiveNodeMissingRootCurvature_upper_closed_factorization
    {lam : Fin 5 → ℝ} {P Q : ℝ[X]} {C0 theta alpha : ℝ}
    (hord : FiveNodeStrictOrder lam)
    (hP : FiveNodeCubicUpperSecondKindInterlacing lam alpha P)
    (hQ : FiveNodeCubicUpperSecondKindInterlacing lam alpha Q)
    (hC0 : 0 < C0)
    (htheta : theta ∈ Set.Icc (lam 2) (lam 3)) :
    ∃ c : ℝ, 0 < c ∧
      fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial lam alpha)
          C0 theta alpha =
        (theta - lam 2) * (lam 3 - theta) * c := by
  have hPt : P.eval theta < 0 :=
    fiveNodeCubicUpperGapPattern_eval_neg_on_Icc
      (upperSecondKindInterlacing.toGapPattern hP) theta htheta
  have hQt : Q.eval theta < 0 :=
    fiveNodeCubicUpperGapPattern_eval_neg_on_Icc
      (upperSecondKindInterlacing.toGapPattern hQ) theta htheta
  have hPa : 0 < P.eval alpha :=
    cubic_pos_at_alpha_of_upperSecondKindInterlacing hord hP
  have hQa : 0 < Q.eval alpha :=
    cubic_pos_at_alpha_of_upperSecondKindInterlacing hord hQ
  have hratioP : P.eval theta / P.eval alpha < 0 :=
    div_neg_of_neg_of_pos hPt hPa
  have hratioQ : Q.eval theta / Q.eval alpha < 0 :=
    div_neg_of_neg_of_pos hQt hQa
  have hratio :
      P.eval theta / P.eval alpha + Q.eval theta / Q.eval alpha < 0 :=
    add_neg hratioP hratioQ
  have h0 : 0 < theta - lam 0 := by
    exact sub_pos.mpr
      (lt_of_lt_of_le (lt_trans hord.1 hord.2.1) htheta.1)
  have h1 : 0 < theta - lam 1 := by
    exact sub_pos.mpr
      (lt_of_lt_of_le hord.2.1 htheta.1)
  have h4 : theta - lam 4 < 0 := by
    exact sub_neg.mpr (lt_of_le_of_lt htheta.2 hord.2.2.2)
  have halpha : alpha < lam 2 := by
    obtain ⟨a, b, d, hfac, haGap, hb, hd, hab, hab'⟩ := hP
    exact hab'.trans hb.2
  have ha : 0 < theta - alpha := by
    exact sub_pos.mpr (lt_of_lt_of_le halpha htheta.1)
  let dunit : ℝ :=
    -((theta - lam 0) * (theta - lam 1) *
      (theta - lam 4) * (theta - alpha))
  have hdunit : 0 < dunit := by
    dsimp only [dunit]
    have hprod :
        (theta - lam 0) * (theta - lam 1) *
            (theta - lam 4) * (theta - alpha) < 0 := by
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos h0 h1) h4) ha
    exact neg_pos.mpr hprod
  let c : ℝ := -(dunit / C0) *
    (P.eval theta / P.eval alpha + Q.eval theta / Q.eval alpha)
  have hc : 0 < c := by
    dsimp only [c]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos hdunit hC0)) hratio
  refine ⟨c, hc, ?_⟩
  have hD :
      (fiveNodeCompletedNodalPolynomial lam alpha).eval theta =
        (theta - lam 2) * (lam 3 - theta) * dunit := by
    simp [fiveNodeCompletedNodalPolynomial, dunit]
    ring
  unfold fiveNodeMissingRootCurvature
  rw [hD]
  dsimp only [c]
  ring

/-- The positive factor in the lower closed-gap identity has one
uniform positive lower bound. -/
theorem exists_fiveNodeMissingRootCurvature_lower_closed_uniform_factor
    {lam : Fin 5 → ℝ} {P Q : ℝ[X]} {C0 alpha : ℝ}
    (hord : FiveNodeStrictOrder lam)
    (hP : FiveNodeCubicLowerSecondKindInterlacing lam alpha P)
    (hQ : FiveNodeCubicLowerSecondKindInterlacing lam alpha Q)
    (hC0 : 0 < C0) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ theta ∈ Set.Icc (lam 1) (lam 2),
      c0 * ((theta - lam 1) * (lam 2 - theta)) ≤
        fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial lam alpha)
          C0 theta alpha := by
  let unit : ℝ → ℝ := fun theta ↦
    ((theta - lam 0) * (theta - lam 3) *
        (theta - lam 4) * (theta - alpha) / C0) *
      (P.eval theta / P.eval alpha + Q.eval theta / Q.eval alpha)
  have hcontinuous : Continuous unit := by
    dsimp only [unit]
    fun_prop
  have hpositive : ∀ theta ∈ Set.Icc (lam 1) (lam 2),
      0 < unit theta := by
    intro theta htheta
    have hPt : 0 < P.eval theta :=
      fiveNodeCubicLowerGapPattern_eval_pos_on_Icc
        (lowerSecondKindInterlacing.toGapPattern hP) theta htheta
    have hQt : 0 < Q.eval theta :=
      fiveNodeCubicLowerGapPattern_eval_pos_on_Icc
        (lowerSecondKindInterlacing.toGapPattern hQ) theta htheta
    have hPa : P.eval alpha < 0 :=
      cubic_neg_at_alpha_of_lowerSecondKindInterlacing hord hP
    have hQa : Q.eval alpha < 0 :=
      cubic_neg_at_alpha_of_lowerSecondKindInterlacing hord hQ
    have hratio :
        P.eval theta / P.eval alpha + Q.eval theta / Q.eval alpha < 0 :=
      add_neg (div_neg_of_pos_of_neg hPt hPa)
        (div_neg_of_pos_of_neg hQt hQa)
    have h0 : 0 < theta - lam 0 :=
      sub_pos.mpr (lt_of_lt_of_le hord.1 htheta.1)
    have h3 : theta - lam 3 < 0 :=
      sub_neg.mpr (lt_of_le_of_lt htheta.2 hord.2.2.1)
    have h4 : theta - lam 4 < 0 :=
      sub_neg.mpr (lt_of_le_of_lt htheta.2
        (lt_trans hord.2.2.1 hord.2.2.2))
    have halpha : lam 2 < alpha := by
      obtain ⟨a, b, d, hfac, ha, hb, hd, hba, had⟩ := hP
      exact hb.1.trans hba
    have ha : theta - alpha < 0 :=
      sub_neg.mpr (lt_of_le_of_lt htheta.2 halpha)
    have hprod :
        (theta - lam 0) * (theta - lam 3) *
            (theta - lam 4) * (theta - alpha) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h0 h3) h4) ha
    dsimp only [unit]
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hprod hC0) hratio
  obtain ⟨c0, hc0, hc0le⟩ :=
    isCompact_Icc.exists_forall_le'
      hcontinuous.continuousOn hpositive
  refine ⟨c0, hc0, ?_⟩
  intro theta htheta
  have hdist : 0 ≤ (theta - lam 1) * (lam 2 - theta) :=
    mul_nonneg (sub_nonneg.mpr htheta.1) (sub_nonneg.mpr htheta.2)
  have hfactor :
      fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial lam alpha)
          C0 theta alpha =
        (theta - lam 1) * (lam 2 - theta) * unit theta := by
    simp [fiveNodeMissingRootCurvature, fiveNodeCompletedNodalPolynomial,
      unit]
    ring
  rw [hfactor]
  nlinarith [hc0le theta htheta]

/-- Reflected uniform positive factor on the upper closed pivot gap. -/
theorem exists_fiveNodeMissingRootCurvature_upper_closed_uniform_factor
    {lam : Fin 5 → ℝ} {P Q : ℝ[X]} {C0 alpha : ℝ}
    (hord : FiveNodeStrictOrder lam)
    (hP : FiveNodeCubicUpperSecondKindInterlacing lam alpha P)
    (hQ : FiveNodeCubicUpperSecondKindInterlacing lam alpha Q)
    (hC0 : 0 < C0) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ theta ∈ Set.Icc (lam 2) (lam 3),
      c0 * ((theta - lam 2) * (lam 3 - theta)) ≤
        fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial lam alpha)
          C0 theta alpha := by
  let unit : ℝ → ℝ := fun theta ↦
    ((theta - lam 0) * (theta - lam 1) *
        (theta - lam 4) * (theta - alpha) / C0) *
      (P.eval theta / P.eval alpha + Q.eval theta / Q.eval alpha)
  have hcontinuous : Continuous unit := by
    dsimp only [unit]
    fun_prop
  have hpositive : ∀ theta ∈ Set.Icc (lam 2) (lam 3),
      0 < unit theta := by
    intro theta htheta
    have hPt : P.eval theta < 0 :=
      fiveNodeCubicUpperGapPattern_eval_neg_on_Icc
        (upperSecondKindInterlacing.toGapPattern hP) theta htheta
    have hQt : Q.eval theta < 0 :=
      fiveNodeCubicUpperGapPattern_eval_neg_on_Icc
        (upperSecondKindInterlacing.toGapPattern hQ) theta htheta
    have hPa : 0 < P.eval alpha :=
      cubic_pos_at_alpha_of_upperSecondKindInterlacing hord hP
    have hQa : 0 < Q.eval alpha :=
      cubic_pos_at_alpha_of_upperSecondKindInterlacing hord hQ
    have hratio :
        P.eval theta / P.eval alpha + Q.eval theta / Q.eval alpha < 0 :=
      add_neg (div_neg_of_neg_of_pos hPt hPa)
        (div_neg_of_neg_of_pos hQt hQa)
    have h0 : 0 < theta - lam 0 :=
      sub_pos.mpr (lt_of_lt_of_le (lt_trans hord.1 hord.2.1) htheta.1)
    have h1 : 0 < theta - lam 1 :=
      sub_pos.mpr (lt_of_lt_of_le hord.2.1 htheta.1)
    have h4 : theta - lam 4 < 0 :=
      sub_neg.mpr (lt_of_le_of_lt htheta.2 hord.2.2.2)
    have halpha : alpha < lam 2 := by
      obtain ⟨a, b, d, hfac, ha, hb, hd, hab, hab'⟩ := hP
      exact hab'.trans hb.2
    have ha : 0 < theta - alpha :=
      sub_pos.mpr (lt_of_lt_of_le halpha htheta.1)
    have hprod :
        (theta - lam 0) * (theta - lam 1) *
            (theta - lam 4) * (theta - alpha) < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos h0 h1) h4) ha
    dsimp only [unit]
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hprod hC0) hratio
  obtain ⟨c0, hc0, hc0le⟩ :=
    isCompact_Icc.exists_forall_le'
      hcontinuous.continuousOn hpositive
  refine ⟨c0, hc0, ?_⟩
  intro theta htheta
  have hdist : 0 ≤ (theta - lam 2) * (lam 3 - theta) :=
    mul_nonneg (sub_nonneg.mpr htheta.1) (sub_nonneg.mpr htheta.2)
  have hfactor :
      fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial lam alpha)
          C0 theta alpha =
        (theta - lam 2) * (lam 3 - theta) * unit theta := by
    simp [fiveNodeMissingRootCurvature, fiveNodeCompletedNodalPolynomial,
      unit]
    ring
  rw [hfactor]
  nlinarith [hc0le theta htheta]

/-- A positive actual completion omega point supplies the full strict
interlacing data, not merely the order of the two second-kind roots. This
is the actual-data input used below to continue endpoint factorization to every boundary
omega point. -/
theorem fiveNodeCompletion_positiveOmega_commonSecondKindInterlacing
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal Finset.univ
          (orderedCompletionSpectrum hlam data hcard) * (X - C alpha))
    {w : Fin 5 → ℝ}
    (hwCluster : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard))
    (hwpos : ∀ i, 0 < w i) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let P := threeStepLimitPolynomial data.cEven
    let Q := threeStepLimitPolynomial data.cOdd
    ∃ theta : ℝ,
      theta = fiveNodeCompletionRecoveryPivot hlam data hcard w ∧
      FiveNodeCommonSecondKindInterlacing mu theta alpha P Q ∧
      ∀ i, w i = fiveNodeNodalWeight mu i *
        (mu i - theta) * Q.eval (mu i) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  let H := data.energy
  let raw := threeStepUnnormalizedNextWeight mu w
  let wQ := threeStepNormalizedPartnerWeight mu w H
  let theta := fiveNodeCompletionRecoveryPivot hlam data hcard w
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  obtain ⟨_hw, hdet, hPcanonical, henergy, _hdetRaw,
      _hQcanonical, hprod⟩ :=
    fiveNodeCompletion_cluster_fixedPairRegularData
      hlam hblock hnonzero data hcard hwCluster
  have hfactor' : P * Q - C H =
      Lagrange.nodal Finset.univ mu * (X - C alpha) := by
    simpa [P, Q, H, threeStepCompletionPolynomial] using hfactor
  have hPne (i : Fin 5) : P.eval (mu i) ≠ 0 := by
    intro hz
    have hi := hprod i
    rw [hz, zero_mul] at hi
    exact data.energy_pos.ne' hi.symm
  have hQne (i : Fin 5) : Q.eval (mu i) ≠ 0 := by
    intro hz
    have hi := hprod i
    rw [hz, mul_zero] at hi
    exact data.energy_pos.ne' hi.symm
  have hrawRecovery : ∀ i,
      w i * P.eval (mu i) =
        H * fiveNodeNodalWeight mu i * (mu i - theta) := by
    intro i
    have hi := orderedCompletionRetraction_mapClusterPt_recovery
      hlam hblock data hcard hwCluster i
    simpa [P, H, theta, mu, threeStepLimitPolynomial_eval] using hi
  have hrecTheta : ∀ i,
      w i = fiveNodeNodalWeight mu i *
        (mu i - theta) * Q.eval (mu i) :=
    fiveNode_fixedPair_recovery_of_raw data.energy_pos
      hrawRecovery hprod
  have horth : ∀ j : Fin 3,
      ∑ i, w i * generalMonicEval 3
        (generalMonicCoefficients 3 mu w) (mu i) *
          mu i ^ (j : ℕ) = 0 :=
    generalMonicCoefficients_orthogonal 3 mu w hdet
  have hrecPivot : ∀ i,
      w i = fiveNodeNodalWeight mu i *
        (mu i - fiveNodePivot mu w) * Q.eval (mu i) := by
    apply fiveNode_canonical_fixedPair_recovery hmu hwpos horth
    · simpa [threeStepWeightEnergy, cubicMonicEnergy,
        generalMonicEnergy, H] using data.energy_pos.trans_eq henergy.symm
    · intro i
      have hi :
          (threeStepWeightPolynomial mu w).eval (mu i) * Q.eval (mu i) =
            threeStepWeightEnergy mu w := by
        rw [hPcanonical, henergy]
        exact hprod i
      simpa [Q, threeStepLimitPolynomial_eval, threeStepLimitEval,
        threeStepWeightPolynomial_eval, threeStepWeightEval,
        threeStepWeightEnergy, cubicMonicEnergy, generalMonicEnergy] using hi
  have hthetaPivot : theta = fiveNodePivot mu w := by
    have heq := (hrecTheta 0).symm.trans (hrecPivot 0)
    have hc : fiveNodeNodalWeight mu 0 * Q.eval (mu 0) ≠ 0 :=
      mul_ne_zero (fiveNode_nodalWeight_ne_zero hmu 0) (hQne 0)
    have hgap : mu 0 - theta = mu 0 - fiveNodePivot mu w := by
      apply mul_left_cancel₀ hc
      simpa only [mul_assoc, mul_left_comm, mul_comm] using heq
    linarith
  have hwQpos (i : Fin 5) : 0 < wQ i := by
    dsimp [wQ, threeStepNormalizedPartnerWeight]
    change 0 < raw i / H
    apply div_pos _ data.energy_pos
    dsimp [raw, threeStepUnnormalizedNextWeight]
    rw [hPcanonical]
    exact mul_pos (hwpos i) (sq_pos_of_ne_zero (hPne i))
  have hupdate (i : Fin 5) :
      wQ i = w i * P.eval (mu i) ^ 2 / H := by
    dsimp [wQ, threeStepNormalizedPartnerWeight]
    change raw i / H = _
    dsimp [raw, threeStepUnnormalizedNextWeight]
    rw [hPcanonical]
  have hgeom :=
    positiveFixedPair_commonSecondKindInterlacing_of_canonicalRecovery_update
      hmu hord
      (threeStepLimitPolynomial_isMonicOfDegree data.cEven)
      (threeStepLimitPolynomial_isMonicOfDegree data.cOdd)
      data.energy_pos hwpos hwQpos hfactor' hrecPivot hupdate
  refine ⟨theta, rfl, ?_, hrecTheta⟩
  rw [hthetaPivot]
  exact hgeom

/-- Actual completion form of the collision-safe curvature statement. A
single positive omega point fixes the branch and cubic gap pattern. At
every (possibly endpoint) completion cluster point, the curvature
is the closed pivot distance times a positive scalar, with no coprimality
or missing-root distinctness assumption. -/
theorem fiveNodeCompletion_cluster_missingRootCurvature_factorization_of_positiveOmega
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    {w₀ : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let P := threeStepLimitPolynomial data.cEven
    let Q := threeStepLimitPolynomial data.cOdd
    ∃ ell r c0 : ℝ,
      ((ell = mu 1 ∧ r = mu 2 ∧ r < alpha) ∨
        (ell = mu 2 ∧ r = mu 3 ∧ alpha < ell)) ∧ 0 < c0 ∧
      ∀ {w : Fin 5 → ℝ},
        MapClusterPt w atTop
            (orderedCompletionRetraction hlam data hcard) →
        c0 * ((fiveNodeCompletionRecoveryPivot hlam data hcard w - ell) *
              (r - fiveNodeCompletionRecoveryPivot hlam data hcard w)) ≤
          fiveNodeMissingRootCurvature P Q
            (fiveNodeCompletedNodalPolynomial mu alpha)
            data.energy
            (fiveNodeCompletionRecoveryPivot hlam data hcard w) alpha := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hnodal : Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ mu := by
    simpa [mu] using
      lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
        hlam data hcard
  have hfactorOrdered :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal Finset.univ mu * (X - C alpha) := by
    simpa [hnodal] using hfactor
  obtain ⟨theta₀, htheta₀, hgeom, hrec₀⟩ :=
    fiveNodeCompletion_positiveOmega_commonSecondKindInterlacing
      hlam hblock hnonzero data hcard hfactorOrdered hw₀Cluster hw₀pos
  subst theta₀
  have hw₀mass : ∑ i, w₀ i = 1 :=
    (fiveNodeCompletion_cluster_mem_stdSimplex
      hlam hnonzero data hcard hw₀Cluster).2
  cases hgeom with
  | lower hthetaLeft hthetaRight hP hQ =>
      have halpha : mu 2 < alpha := by
        obtain ⟨a, b, d, hfac, ha, hb, hd, hba, had⟩ := hP
        exact hb.1.trans hba
      obtain ⟨c0, hc0, hcurvature⟩ :=
        exists_fiveNodeMissingRootCurvature_lower_closed_uniform_factor
          hord hP hQ data.energy_pos
      refine ⟨mu 1, mu 2, c0, Or.inl ⟨rfl, rfl, halpha⟩, hc0, ?_⟩
      intro w hwCluster
      obtain ⟨hw, _hdetP, _hPcanonical, _henergy, _hdetRaw,
          _hQcanonical, hprod⟩ :=
        fiveNodeCompletion_cluster_fixedPairRegularData
          hlam hblock hnonzero data hcard hwCluster
      have hmass : ∑ i, w i = 1 :=
        (fiveNodeCompletion_cluster_mem_stdSimplex
          hlam hnonzero data hcard hwCluster).2
      let theta := fiveNodeCompletionRecoveryPivot hlam data hcard w
      have hrawRecovery : ∀ i,
          w i * P.eval (mu i) = data.energy *
            fiveNodeNodalWeight mu i * (mu i - theta) := by
        intro i
        simpa [P, mu, theta, threeStepLimitPolynomial_eval] using
          orderedCompletionRetraction_mapClusterPt_recovery
            hlam hblock data hcard hwCluster i
      have hrec : ∀ i,
          w i = fiveNodeNodalWeight mu i *
            (mu i - theta) * Q.eval (mu i) :=
        fiveNode_fixedPair_recovery_of_raw data.energy_pos
          hrawRecovery hprod
      have hthetaIcc : theta ∈ Set.Icc (mu 1) (mu 2) :=
        fiveNode_recoveredPivot_mem_lower_Icc_of_positive_reference
          hw hw₀pos ⟨hthetaLeft, hthetaRight⟩ hrec hrec₀
      simpa [theta] using
        hcurvature theta hthetaIcc
  | upper hthetaLeft hthetaRight hP hQ =>
      have halpha : alpha < mu 2 := by
        obtain ⟨a, b, d, hfac, ha, hb, hd, hab, hab'⟩ := hP
        exact hab'.trans hb.2
      obtain ⟨c0, hc0, hcurvature⟩ :=
        exists_fiveNodeMissingRootCurvature_upper_closed_uniform_factor
          hord hP hQ data.energy_pos
      refine ⟨mu 2, mu 3, c0, Or.inr ⟨rfl, rfl, halpha⟩, hc0, ?_⟩
      intro w hwCluster
      obtain ⟨hw, _hdetP, _hPcanonical, _henergy, _hdetRaw,
          _hQcanonical, hprod⟩ :=
        fiveNodeCompletion_cluster_fixedPairRegularData
          hlam hblock hnonzero data hcard hwCluster
      have hmass : ∑ i, w i = 1 :=
        (fiveNodeCompletion_cluster_mem_stdSimplex
          hlam hnonzero data hcard hwCluster).2
      let theta := fiveNodeCompletionRecoveryPivot hlam data hcard w
      have hrawRecovery : ∀ i,
          w i * P.eval (mu i) = data.energy *
            fiveNodeNodalWeight mu i * (mu i - theta) := by
        intro i
        simpa [P, mu, theta, threeStepLimitPolynomial_eval] using
          orderedCompletionRetraction_mapClusterPt_recovery
            hlam hblock data hcard hwCluster i
      have hrec : ∀ i,
          w i = fiveNodeNodalWeight mu i *
            (mu i - theta) * Q.eval (mu i) :=
        fiveNode_fixedPair_recovery_of_raw data.energy_pos
          hrawRecovery hprod
      have hthetaIcc : theta ∈ Set.Icc (mu 2) (mu 3) :=
        fiveNode_recoveredPivot_mem_upper_Icc_of_positive_reference
          hw hw₀pos ⟨hthetaLeft, hthetaRight⟩ hrec hrec₀
      simpa [theta] using
        hcurvature theta hthetaIcc

/-- At a regular clean fixed sheet, a pure affine-normal tangent preserves
every zero weight.  In particular the pure-normal Hessian direction at the
virtual sixth node is tangent to the five-node face. -/
theorem sixNode_regularPureNormalTangent_apply_eq_zero_of_weight_eq_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) {alpha : Fin 6} (hzero : w alpha = 0) :
    ((sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).symm
        (sixNodePureNormalCoordinateDirection u)).1 alpha = 0 := by
  let E :=
    sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  let z : SixNodeProbabilityTangent :=
    E.symm (sixNodePureNormalCoordinateDirection u)
  have hcoord : sixNodeExplicitFactorCoordinateTangentFDeriv lam w z =
      sixNodePureNormalCoordinateDirection u := by
    change E z = sixNodePureNormalCoordinateDirection u
    exact E.apply_symm_apply (sixNodePureNormalCoordinateDirection u)
  have hfull :
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) z.1 =
        sixNodePureNormalCoordinateDirection u := by
    simpa [sixNodeExplicitFactorCoordinateTangentFDeriv] using hcoord
  have htuple :=
    sixNodeExplicitFactorCoordinates_fderiv_apply_eq_of_regular
      (z := z.1) hlam hdet henergy hdetNext henergyNext
  rw [htuple] at hfull
  have hdKcoeff (j : Fin 2) :
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w) z.1 = 0 := by
    have hj := congrArg
      (fun c : SixNodeFactorCoordinateSpace ↦ c.2.1 j) hfull
    simpa [sixNodePureNormalCoordinateDirection] using hj
  have hdK : sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) w z.1 = 0 :=
    sixNodeMonicQuadraticDirectionalVariation_eq_zero hdKcoeff
  have hKroot :
      (sixNodeExplicitRecoveredQuadratic lam w).eval (lam alpha) = 0 := by
    have hrec := sixNode_explicit_recovery_identity_of_regular
      hlam hdet henergy alpha
    rw [hzero, zero_mul] at hrec
    have hc : threeStepWeightEnergy lam w *
        sixNodeNodalWeight lam alpha ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam alpha)
    exact (mul_eq_zero.mp (by simpa [mul_assoc] using hrec.symm)).resolve_left hc
  have hPne : (sixNodeCanonicalCubic lam w).eval (lam alpha) ≠ 0 := by
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed alpha
    intro hpzero
    rw [hpzero, zero_mul] at hp
    exact henergy hp.symm
  have hrecDir := sixNode_explicit_recovery_directional_identity_of_regular
    (z := z.1) hlam hdet henergy alpha
  rw [hzero, hKroot, hdK] at hrecDir
  simp only [zero_mul, Polynomial.eval_zero, add_zero] at hrecDir
  have hzprod : z.1 alpha *
      (sixNodeCanonicalCubic lam w).eval (lam alpha) = 0 := by
    simpa using hrecDir
  have hz : z.1 alpha = 0 :=
    (mul_eq_zero.mp hzprod).resolve_right hPne
  simpa [z, E] using hz

/-! ## Energy first jet on the virtual five-node face -/

/-- The product-mean identity only needs regularity of the current moment
system.  Strict positivity in the original six-node formulation was used
solely to obtain that regularity. -/
theorem sixNode_weightProduct_mean_of_regular
    {lam w : Fin 6 → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    ∑ i : Fin 6, w i *
        threeStepWeightEval lam w (lam i) *
        threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) =
      threeStepWeightEnergy lam w := by
  let a := generalMonicCoefficients 3 lam w
  let b := generalMonicCoefficients 3 lam (threeStepWeightMap lam w)
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0 := by
    intro j
    exact generalMonicCoefficients_orthogonal 3 lam w hdet j
  have hcross : ∑ i : Fin 6,
      w i * generalMonicEval 3 a (lam i) *
        lowerPolynomialEval (b - a) (lam i) = 0 :=
    generalMonic_orthogonal_lowerPolynomial horth (b - a)
  unfold threeStepWeightEnergy cubicMonicEnergy
  calc
    (∑ i : Fin 6, w i *
        threeStepWeightEval lam w (lam i) *
        threeStepWeightEval lam (threeStepWeightMap lam w) (lam i)) =
      (∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) ^ 2) +
        ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) *
          lowerPolynomialEval (b - a) (lam i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hd := generalMonicEval_sub b a (lam i)
      change generalMonicEval 3 b (lam i) -
          generalMonicEval 3 a (lam i) =
        lowerPolynomialEval (b - a) (lam i) at hd
      simp only [threeStepWeightEval, a, b]
      rw [← hd]
      ring
    _ = ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) ^ 2 := by
      rw [hcross, add_zero]

/-- Energy monotonicity at a regular nonnegative probability weight.  This
is the exact version needed on a virtual zero-weight face. -/
theorem sixNode_threeStepWeightEnergy_le_next_of_nonnegative_regular
    {lam w : Fin 6 → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w)) :
    threeStepWeightEnergy lam w ≤
      threeStepWeightEnergy lam (threeStepWeightMap lam w) := by
  let H := threeStepWeightEnergy lam w
  let J := threeStepWeightEnergy lam (threeStepWeightMap lam w)
  let q : Fin 6 → ℝ := fun i ↦
    threeStepWeightEval lam w (lam i) *
      threeStepWeightEval lam (threeStepWeightMap lam w) (lam i)
  have hmean : ∑ i : Fin 6, w i * q i = H := by
    calc
      ∑ i : Fin 6, w i * q i =
          ∑ i : Fin 6, w i *
            threeStepWeightEval lam w (lam i) *
            threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [q]
        ring
      _ = H := by
        simpa [H] using sixNode_weightProduct_mean_of_regular hdet
  have hsecond : ∑ i : Fin 6, w i * q i ^ 2 = H * J := by
    simpa [q, H, J] using
      sixNode_weightProduct_secondMoment (lam := lam) (w := w) hHpos.ne'
  have hvariance : ∑ i : Fin 6, w i * (q i - J) ^ 2 =
      J * (J - H) := by
    rw [weighted_centered_sq_sum, hsecond, hmean, hsum]
    ring
  have hnonneg : 0 ≤ ∑ i : Fin 6, w i * (q i - J) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hw i) (sq_nonneg _)
  rw [hvariance] at hnonneg
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hJpos).mp hnonneg)

/-- At a regular nonnegative fixed sheet, a tangent which preserves every
zero coordinate has the same energy first jet before and after one block.
This is the boundary replacement for the positive-chart local-minimum lemma,
and it also applies at intersections of several virtual-node faces. -/
theorem sixNode_energyVariation_step_eq_of_regular_nonnegativeFixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 ≤ w i)
    (hzeroTangent : ∀ i, w i = 0 → z i = 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    (fderiv ℝ
        (fun v ↦ threeStepWeightEnergy lam (threeStepWeightMap lam v)) w) z =
      (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z := by
  let line := sixNodeAffineWeightLine w z
  let g : ℝ → ℝ :=
    (fun s ↦ threeStepWeightEnergy lam
      (threeStepWeightMap lam (line s))) -
      fun s ↦ threeStepWeightEnergy lam (line s)
  have hmap : DifferentiableAt ℝ (threeStepWeightMap lam) w :=
    (contDiffAt_threeStepWeightMap lam hdet hHpos.ne').differentiableAt
      (by simp)
  have hH : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v) w :=
    (contDiffAt_threeStepWeightEnergy lam hdet).differentiableAt (by simp)
  have hH₁ : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v)
      (threeStepWeightMap lam w) :=
    (contDiffAt_threeStepWeightEnergy lam hdetNext).differentiableAt (by simp)
  have hnext : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam (threeStepWeightMap lam v)) w := by
    change DifferentiableAt ℝ
      ((fun v ↦ threeStepWeightEnergy lam v) ∘ threeStepWeightMap lam) w
    exact hH₁.comp w hmap
  have hnextLine :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hnext
  have hcurrentLine :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hH
  have hgderiv : HasDerivAt g
      ((fderiv ℝ
          (fun v ↦ threeStepWeightEnergy lam (threeStepWeightMap lam v)) w) z -
        (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z) 0 := by
    simpa [g, line] using hnextLine.sub hcurrentLine
  have hlineSum (s : ℝ) : ∑ i : Fin 6, line s i = 1 := by
    simp only [line, sixNodeAffineWeightLine, Finset.sum_add_distrib,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hsum, hzsum]
    ring
  let wpos : Fin 6 → ℝ := fun i ↦ if w i = 0 then 1 else w i
  have hwpos' : ∀ i, 0 < wpos i := by
    intro i
    by_cases hi : w i = 0
    · simp [wpos, hi]
    · simp only [wpos, hi, ↓reduceIte]
      exact lt_of_le_of_ne (hw i) (Ne.symm hi)
  have hlineNonneg : ∀ᶠ s in nhds (0 : ℝ),
      ∀ i, 0 ≤ line s i := by
    filter_upwards
      [eventually_sixNodeAffineWeightLine_positive (z := z) hwpos'] with s hs
    intro i
    by_cases hi : w i = 0
    · simp [line, sixNodeAffineWeightLine, hi, hzeroTangent i hi]
    · have hsi := hs i
      simpa [line, sixNodeAffineWeightLine, wpos, hi] using hsi.le
  have hlineTendsto : Filter.Tendsto line (nhds 0) (nhds w) := by
    simpa [line] using
      (hasDerivAt_sixNodeAffineWeightLine w z).continuousAt.tendsto
  have hmapTendsto : Filter.Tendsto
      (fun s ↦ threeStepWeightMap lam (line s)) (nhds 0)
      (nhds (threeStepWeightMap lam w)) :=
    hmap.continuousAt.tendsto.comp hlineTendsto
  have hdetLine : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (line s)).det ≠ 0 := by
    have ht :=
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hlineTendsto
    exact ht.eventually (eventually_ne_nhds hdet)
  have hHposLine : ∀ᶠ s in nhds (0 : ℝ),
      0 < threeStepWeightEnergy lam (line s) := by
    have ht :=
      (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp
        hlineTendsto
    exact ht.eventually (Ioi_mem_nhds hHpos)
  have hJposLine : ∀ᶠ s in nhds (0 : ℝ),
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam (line s)) := by
    have ht :=
      (contDiffAt_threeStepWeightEnergy lam hdetNext).continuousAt.tendsto.comp
        hmapTendsto
    exact ht.eventually (Ioi_mem_nhds hJpos)
  have hnonneg : ∀ᶠ s in nhds 0, 0 ≤ g s := by
    filter_upwards [hlineNonneg, hdetLine, hHposLine, hJposLine] with
      s hs hd hHp hJp
    exact sub_nonneg.mpr
      (sixNode_threeStepWeightEnergy_le_next_of_nonnegative_regular
        hs (hlineSum s) hd hHp hJp)
  have hgzero : g 0 = 0 := by
    obtain ⟨hHnext, -, -⟩ :=
      sixNode_explicit_fixedSheet_base_coordinates_of_regular
        (lam := lam) (w := w) hlam
        hdet hHpos.ne' hdetNext hJpos.ne' hfixed
    simp [g, line, hHnext]
  have hlocal : IsLocalMin g 0 := by
    show (fun _ ↦ g 0) ≤ᶠ[nhds 0] g
    filter_upwards [hnonneg] with s hs
    simpa [hgzero] using hs
  have hzero := hlocal.hasDerivAt_eq_zero hgderiv
  linarith

/-- One-zero specialization of
`sixNode_energyVariation_step_eq_of_regular_nonnegativeFixedSheet`. -/
theorem sixNode_energyVariation_step_eq_of_regular_oneZeroFixedSheet
    {lam w z : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hwzero : w alpha = 0)
    (hwpos : ∀ i, i ≠ alpha → 0 < w i)
    (hzzero : z alpha = 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    (fderiv ℝ
        (fun v ↦ threeStepWeightEnergy lam (threeStepWeightMap lam v)) w) z =
      (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z := by
  refine sixNode_energyVariation_step_eq_of_regular_nonnegativeFixedSheet
    hlam ?_ ?_ hsum hzsum hdet hHpos hdetNext hJpos hfixed
  · intro i
    by_cases hi : i = alpha
    · simpa [hi, hwzero]
    · exact (hwpos i hi).le
  · intro i hi
    by_cases hia : i = alpha
    · simpa [hia] using hzzero
    · exact False.elim ((hwpos i hia).ne' hi)

/-- Energy first jets at phases `0,1,2,3` remain equal on any regular
nonnegative fixed sheet, provided the tangent preserves its zero set. -/
theorem sixNodeTangentOrbitEnergyVariation_phases_eq_zeroPhase_of_regular_nonnegativeFixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 ≤ w i)
    (hzeroTangent : ∀ i, w i = 0 → z i = 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeTangentOrbitEnergyVariation lam w z 1 =
        sixNodeTangentOrbitEnergyVariation lam w z 0 ∧
      sixNodeTangentOrbitEnergyVariation lam w z 2 =
        sixNodeTangentOrbitEnergyVariation lam w z 0 ∧
      sixNodeTangentOrbitEnergyVariation lam w z 3 =
        sixNodeTangentOrbitEnergyVariation lam w z 0 := by
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let w₁ := T w
  let w₂ := T w₁
  let z₁ := (fderiv ℝ T w) z
  let z₂ := (fderiv ℝ T w₁) z₁
  have hreturnRaw := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hreturn : w₂ = w := by
    simpa [w₂, w₁, T, threeStepWeightReturn] using hreturnRaw
  have heval (i : Fin 6) : threeStepWeightEval lam w (lam i) ≠ 0 := by
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed i
    intro hi
    rw [show (sixNodeCanonicalCubic lam w).eval (lam i) =
        threeStepWeightEval lam w (lam i) by simp, hi, zero_mul] at hp
    exact hHpos.ne' hp.symm
  have hw₁ : ∀ i, 0 ≤ w₁ i := by
    intro i
    by_cases hi : w i = 0
    · simp [w₁, T, threeStepWeightMap, hi]
    · exact (threeStepWeightMap_pos
        (lt_of_le_of_ne (hw i) (Ne.symm hi)) (heval i) hHpos).le
  have hz₁zero : ∀ i, w₁ i = 0 → z₁ i = 0 := by
    intro i hw₁zero
    have hwi : w i = 0 := by
      by_contra hi
      exact (threeStepWeightMap_pos
        (lt_of_le_of_ne (hw i) (Ne.symm hi)) (heval i) hHpos).ne' hw₁zero
    have hformula := sixNode_threeStepWeightMap_fderiv_apply_of_regular
      (lam := lam) (w := w) (z := z) hdet hHpos.ne' i
    simpa [z₁, T, hwi, hzeroTangent i hwi] using hformula
  have hsum₁ : ∑ i : Fin 6, w₁ i = 1 := by
    simpa [w₁, T] using threeStepWeightMap_sum hHpos.ne'
  have hzsum₁ : ∑ i : Fin 6, z₁ i = 0 := by
    simpa [z₁, T] using
      sixNode_threeStepWeightMap_fderiv_sum_zero_of_regular
        (lam := lam) (w := w) (z := z) hdet hHpos.ne'
  have hfixed₁ := sixNode_reversed_fixedSheet_of_regular_fixedSheet
    hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hdet₂ : (finiteMomentGram 3 lam (T w₁)).det ≠ 0 := by
    rw [show T w₁ = w by simpa [w₂] using hreturn]
    exact hdet
  have hH₂pos : 0 < threeStepWeightEnergy lam (T w₁) := by
    rw [show T w₁ = w by simpa [w₂] using hreturn]
    exact hHpos
  have hz₂zero : ∀ i, w₂ i = 0 → z₂ i = 0 := by
    intro i hw₂zero
    have hwi : w i = 0 := by simpa [hreturn] using hw₂zero
    have hw₁zero : w₁ i = 0 := by
      simp [w₁, T, threeStepWeightMap, hwi]
    have hformula := sixNode_threeStepWeightMap_fderiv_apply_of_regular
      (lam := lam) (w := w₁) (z := z₁) hdetNext hJpos.ne' i
    simpa [z₂, T, hw₁zero, hz₁zero i hw₁zero] using hformula
  have hzsum₂ : ∑ i : Fin 6, z₂ i = 0 := by
    simpa [z₂, T] using
      sixNode_threeStepWeightMap_fderiv_sum_zero_of_regular
        (lam := lam) (w := w₁) (z := z₁) hdetNext hJpos.ne'
  have hsum₂ : ∑ i : Fin 6, w₂ i = 1 := by
    simpa [hreturn] using hsum
  have hw₂ : ∀ i, 0 ≤ w₂ i := by simpa [hreturn] using hw
  have hfixed₂ : sixNodeCanonicalCubic lam w₂ *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam w₂) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w₂) := by
    rw [hreturn]
    exact hfixed
  have hdet₃ :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w₂)).det ≠ 0 := by
    rw [hreturn]
    exact hdetNext
  have hH₃pos :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam w₂) := by
    rw [hreturn]
    exact hJpos
  have h₀₁ :=
    sixNode_energyVariation_step_eq_of_regular_nonnegativeFixedSheet
      (lam := lam) (w := w) (z := z)
      hlam hw hzeroTangent hsum hzsum hdet hHpos
        hdetNext hJpos hfixed
  have h₁₂ :=
    sixNode_energyVariation_step_eq_of_regular_nonnegativeFixedSheet
      (lam := lam) (w := w₁) (z := z₁)
      hlam hw₁ hz₁zero hsum₁ hzsum₁ hdetNext hJpos
        hdet₂ hH₂pos hfixed₁
  have h₂₃ :=
    sixNode_energyVariation_step_eq_of_regular_nonnegativeFixedSheet
      (lam := lam) (w := w₂) (z := z₂)
      hlam hw₂ hz₂zero hsum₂ hzsum₂
        (by simpa [hreturn] using hdet) (by simpa [hreturn] using hHpos)
        hdet₃ hH₃pos hfixed₂
  rw [sixNode_energyVariation_regular_tangentStep
      (lam := lam) (w := w) (z := z) hdet hHpos.ne' hdetNext] at h₀₁
  rw [sixNode_energyVariation_regular_tangentStep
      (lam := lam) (w := w₁) (z := z₁)
        hdetNext hJpos.ne' hdet₂] at h₁₂
  rw [sixNode_energyVariation_regular_tangentStep
      (lam := lam) (w := w₂) (z := z₂)
        (by simpa [hreturn] using hdet)
        (by simpa [hreturn] using hHpos.ne') hdet₃] at h₂₃
  have hphase₀₁ : sixNodeTangentOrbitEnergyVariation lam w z 1 =
      sixNodeTangentOrbitEnergyVariation lam w z 0 := by
    simpa [sixNodeTangentOrbitEnergyVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
      w₁, z₁, T] using h₀₁
  have hphase₁₂ : sixNodeTangentOrbitEnergyVariation lam w z 2 =
      sixNodeTangentOrbitEnergyVariation lam w z 1 := by
    simpa [sixNodeTangentOrbitEnergyVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
      w₁, w₂, z₁, z₂, T] using h₁₂
  have hphase₂₃ : sixNodeTangentOrbitEnergyVariation lam w z 3 =
      sixNodeTangentOrbitEnergyVariation lam w z 2 := by
    simpa [sixNodeTangentOrbitEnergyVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
      w₁, w₂, z₁, z₂, T] using h₂₃
  exact ⟨hphase₀₁, hphase₁₂.trans hphase₀₁,
    hphase₂₃.trans (hphase₁₂.trans hphase₀₁)⟩

/-- One-zero specialization of the nonnegative fixed-sheet phase identity. -/
theorem sixNodeTangentOrbitEnergyVariation_phases_eq_zeroPhase_of_regular_oneZeroFixedSheet
    {lam w z : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hwzero : w alpha = 0)
    (hwpos : ∀ i, i ≠ alpha → 0 < w i)
    (hzzero : z alpha = 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeTangentOrbitEnergyVariation lam w z 1 =
        sixNodeTangentOrbitEnergyVariation lam w z 0 ∧
      sixNodeTangentOrbitEnergyVariation lam w z 2 =
        sixNodeTangentOrbitEnergyVariation lam w z 0 ∧
      sixNodeTangentOrbitEnergyVariation lam w z 3 =
        sixNodeTangentOrbitEnergyVariation lam w z 0 := by
  refine
    sixNodeTangentOrbitEnergyVariation_phases_eq_zeroPhase_of_regular_nonnegativeFixedSheet
      hlam ?_ ?_ hsum hzsum hdet hHpos hdetNext hJpos hfixed
  · intro i
    by_cases hi : i = alpha
    · simpa [hi, hwzero]
    · exact (hwpos i hi).le
  · intro i hi
    by_cases hia : i = alpha
    · simpa [hia] using hzzero
    · exact False.elim ((hwpos i hia).ne' hi)

set_option maxHeartbeats 500000 in
/-- On a regular nonnegative fixed sheet, the affine factor normal has
identity linear return in every tangent direction preserving all zero
coordinates. -/
theorem sixNodeTangentOrbitNormalVariation_two_eq_zeroPhase_of_regular_nonnegativeFixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 ≤ w i)
    (hzeroTangent : ∀ i, w i = 0 → z i = 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeTangentOrbitNormalVariation lam w z 2 =
      sixNodeTangentOrbitNormalVariation lam w z 0 := by
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let w₁ := T w
  let w₂ := T w₁
  let z₁ := (fderiv ℝ T w) z
  let z₂ := (fderiv ℝ T w₁) z₁
  have hreturn : w₂ = w := by
    simpa [w₂, w₁, T, threeStepWeightReturn] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hphase₀ := sixNode_tangentOrbit_factorPhase_zero_identity_of_regular
    (z := z) hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hphase₂ := sixNode_tangentOrbit_factorPhase_zero_identity_of_regular
    (z := z₂) hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hp : sixNodeTangentOrbitCubicVariation lam w z₂ 0 =
      sixNodeTangentOrbitCubicVariation lam w z 0 := by
    have hpRaw := sixNodeTangentOrbitCubicVariation_two_eq_zeroPhase_of_regular
      (z := z) hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
    simpa [sixNodeTangentOrbitCubicVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
      z₂, z₁, w₂, w₁, T, hreturn] using hpRaw
  have hfixed₁ := sixNode_reversed_fixedSheet_of_regular_fixedSheet
    hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hq : sixNodeTangentOrbitCubicVariation lam w z₂ 1 =
      sixNodeTangentOrbitCubicVariation lam w z 1 := by
    have hodd :=
      sixNodeTangentOrbitCubicVariation_two_eq_zeroPhase_of_regular
        (lam := lam) (w := w₁) (z := z₁) hlam
        hdetNext hJpos.ne'
        (by change (finiteMomentGram 3 lam (T w₁)).det ≠ 0
            rw [show T w₁ = w₂ by rfl, hreturn]
            exact hdet)
        (by change threeStepWeightEnergy lam (T w₁) ≠ 0
            rw [show T w₁ = w₂ by rfl, hreturn]
            exact hHpos.ne') hfixed₁
    simpa [sixNodeTangentOrbitCubicVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
      z₂, z₁, w₂, w₁, T, hreturn] using hodd
  have heta : sixNodeTangentOrbitEnergyVariation lam w z₂ 1 =
      sixNodeTangentOrbitEnergyVariation lam w z 1 := by
    have hE :=
      sixNodeTangentOrbitEnergyVariation_phases_eq_zeroPhase_of_regular_nonnegativeFixedSheet
        (lam := lam) (w := w) (z := z)
        hlam hw hzeroTangent hsum hzsum hdet hHpos hdetNext hJpos hfixed
    have hE₃₁ : sixNodeTangentOrbitEnergyVariation lam w z 3 =
        sixNodeTangentOrbitEnergyVariation lam w z 1 :=
      hE.2.2.trans hE.1.symm
    simpa [sixNodeTangentOrbitEnergyVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
      z₂, z₁, w₂, w₁, T, hreturn] using hE₃₁
  rw [hp, hq, heta] at hphase₂
  have hDU : sixNodeNodalPolynomial lam *
        (sixNodeTangentOrbitNormalVariation lam w z₂ 0 -
          sixNodeTangentOrbitNormalVariation lam w z 0) =
      Polynomial.C (threeStepWeightEnergy lam w) *
        ((sixNodeTangentOrbitQuadraticVariation lam w z₂ 0 -
            sixNodeTangentOrbitQuadraticVariation lam w z₂ 1) -
          (sixNodeTangentOrbitQuadraticVariation lam w z 0 -
            sixNodeTangentOrbitQuadraticVariation lam w z 1)) := by
    linear_combination hphase₀ - hphase₂
  have huDiff :
      (sixNodeTangentOrbitNormalVariation lam w z₂ 0 -
        sixNodeTangentOrbitNormalVariation lam w z 0).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le
        (sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one _ _ _)
        (sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one _ _ _))
  have hkDiff (y : Fin 6 → ℝ) :
      (sixNodeTangentOrbitQuadraticVariation lam w y 0 -
        sixNodeTangentOrbitQuadraticVariation lam w y 1).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le
        (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
        (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _))
  have hright :
      (Polynomial.C (threeStepWeightEnergy lam w) *
        ((sixNodeTangentOrbitQuadraticVariation lam w z₂ 0 -
            sixNodeTangentOrbitQuadraticVariation lam w z₂ 1) -
          (sixNodeTangentOrbitQuadraticVariation lam w z 0 -
            sixNodeTangentOrbitQuadraticVariation lam w z 1))).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le (threeStepWeightEnergy lam w) _).trans
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (hkDiff z₂) (hkDiff z)))
  have hD := sixNodeNodalPolynomial_isMonicOfDegree lam
  have hzero : sixNodeTangentOrbitNormalVariation lam w z₂ 0 -
      sixNodeTangentOrbitNormalVariation lam w z 0 = 0 := by
    by_contra hne
    have hdegree : (sixNodeNodalPolynomial lam *
        (sixNodeTangentOrbitNormalVariation lam w z₂ 0 -
          sixNodeTangentOrbitNormalVariation lam w z 0)).natDegree =
        (sixNodeNodalPolynomial lam).natDegree +
          (sixNodeTangentOrbitNormalVariation lam w z₂ 0 -
            sixNodeTangentOrbitNormalVariation lam w z 0).natDegree :=
      Polynomial.natDegree_mul hD.monic.ne_zero hne
    have hge : 6 ≤ (sixNodeNodalPolynomial lam *
        (sixNodeTangentOrbitNormalVariation lam w z₂ 0 -
          sixNodeTangentOrbitNormalVariation lam w z 0)).natDegree := by
      rw [hdegree, hD.natDegree_eq]
      omega
    rw [hDU] at hge
    omega
  have huReturn : sixNodeTangentOrbitNormalVariation lam w z₂ 0 =
      sixNodeTangentOrbitNormalVariation lam w z 0 := sub_eq_zero.mp hzero
  simpa [z₂, z₁, w₂, w₁, T, hreturn,
    sixNodeTangentOrbitNormalVariation,
    sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit] using
      huReturn

/-- One-zero specialization of the nonnegative fixed-sheet normal-return
first-jet identity. -/
theorem sixNodeTangentOrbitNormalVariation_two_eq_zeroPhase_of_regular_oneZeroFixedSheet
    {lam w z : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hwzero : w alpha = 0)
    (hwpos : ∀ i, i ≠ alpha → 0 < w i)
    (hzzero : z alpha = 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeTangentOrbitNormalVariation lam w z 2 =
      sixNodeTangentOrbitNormalVariation lam w z 0 := by
  refine
    sixNodeTangentOrbitNormalVariation_two_eq_zeroPhase_of_regular_nonnegativeFixedSheet
      hlam ?_ ?_ hsum hzsum hdet hHpos hdetNext hJpos hfixed
  · intro i
    by_cases hi : i = alpha
    · simpa [hi, hwzero]
    · exact (hwpos i hi).le
  · intro i hi
    by_cases hia : i = alpha
    · simpa [hia] using hzzero
    · exact False.elim ((hwpos i hia).ne' hi)

/-- Weight-space form of the preceding boundary first-return identity.  On
a regular nonnegative fixed sheet, the coefficient vector of the returned
affine normal minus the incoming affine normal has zero derivative in every
tangent direction preserving the whole zero set. -/
theorem sixNode_factorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero_of_regular_nonnegativeFixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 ≤ w i)
    (hzeroTangent : ∀ i, w i = 0 → z i = 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    (fderiv ℝ (fun v ↦
      sixNodeExplicitFactorNormalCoefficients lam
          (threeStepWeightReturn lam v) -
        sixNodeExplicitFactorNormalCoefficients lam v) w) z = 0 := by
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let R : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightReturn lam
  let UC : (Fin 6 → ℝ) → (Fin 2 → ℝ) :=
    sixNodeExplicitFactorNormalCoefficients lam
  let z₂ := (fderiv ℝ T (T w)) ((fderiv ℝ T w) z)
  have hT₀ : DifferentiableAt ℝ T w :=
    (contDiffAt_threeStepWeightMap lam hdet hHpos.ne').differentiableAt
      (by simp)
  have hT₁ : DifferentiableAt ℝ T (T w) :=
    (contDiffAt_threeStepWeightMap lam hdetNext hJpos.ne').differentiableAt
      (by simp [T])
  have hRdiff : DifferentiableAt ℝ R w :=
    (contDiffAt_threeStepWeightReturn lam hdet hHpos.ne'
      hdetNext hJpos.ne').differentiableAt (by simp [R])
  have hreturn : R w = w := by
    simpa [R] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hreturnT : T (T w) = w := by
    simpa [R, T, threeStepWeightReturn] using hreturn
  have hRderiv : (fderiv ℝ R w) z = z₂ := by
    have hc := congrArg (fun L ↦ L z) (fderiv_comp w hT₁ hT₀)
    change (fderiv ℝ (T ∘ T) w) z = z₂
    simpa [R, T, z₂, threeStepWeightReturn] using hc
  have hUCdiff : DifferentiableAt ℝ UC w := by
    rw [differentiableAt_pi]
    intro j
    exact (contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet hHpos.ne' hdetNext j).differentiableAt (by simp [UC])
  have hUCreturnDiff : DifferentiableAt ℝ (UC ∘ R) w := by
    have houter : DifferentiableAt ℝ UC (R w) := by
      rw [hreturn]
      exact hUCdiff
    exact houter.comp w hRdiff
  have hnormal :=
    sixNodeTangentOrbitNormalVariation_two_eq_zeroPhase_of_regular_nonnegativeFixedSheet
      (lam := lam) (w := w) (z := z)
      hlam hw hzeroTangent hsum hzsum hdet hHpos hdetNext hJpos hfixed
  have hnormalCoeff (j : Fin 2) :
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z₂ =
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z := by
    fin_cases j
    · have hc := congrArg (fun F : Polynomial ℝ ↦ F.coeff 0) hnormal
      simpa [z₂, T, sixNodeTangentOrbitNormalVariation,
        sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
        sixNodeAffinePolynomialDirectionalVariation, hreturnT] using hc
    · have hc := congrArg (fun F : Polynomial ℝ ↦ F.coeff 1) hnormal
      simpa [z₂, T, sixNodeTangentOrbitNormalVariation,
        sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
        sixNodeAffinePolynomialDirectionalVariation, hreturnT] using hc
  have hscalar (j : Fin 2) :
      (fderiv ℝ (fun v ↦ (UC (R v)) j) w) z =
        (fderiv ℝ (fun v ↦ (UC v) j) w) z := by
    have houter : DifferentiableAt ℝ (fun v ↦ (UC v) j) (R w) := by
      rw [hreturn]
      change DifferentiableAt ℝ ((fun x : Fin 2 → ℝ ↦ x j) ∘ UC) w
      exact (differentiableAt_apply j _).comp w hUCdiff
    calc
      _ = (fderiv ℝ (fun v ↦ (UC v) j) (R w))
          ((fderiv ℝ R w) z) := by
        change (fderiv ℝ ((fun v ↦ (UC v) j) ∘ R) w) z = _
        exact fderiv_comp_apply_sixNode hRdiff houter
      _ = (fderiv ℝ (fun v ↦ (UC v) j) w) z₂ := by
        rw [hreturn, hRderiv]
      _ = _ := by
        simpa [UC, sixNodeExplicitFactorNormalCoefficients] using
          hnormalCoeff j
  have hvector : (fderiv ℝ (UC ∘ R) w) z =
      (fderiv ℝ UC w) z := by
    funext j
    have hleft := congrArg (fun L ↦ L z) (fderiv_apply hUCreturnDiff j)
    have hright := congrArg (fun L ↦ L z) (fderiv_apply hUCdiff j)
    exact hleft.symm.trans ((hscalar j).trans hright)
  change (fderiv ℝ (fun v ↦ (UC ∘ R) v - UC v) w) z = 0
  rw [fderiv_fun_sub hUCreturnDiff hUCdiff]
  simp only [ContinuousLinearMap.sub_apply]
  exact sub_eq_zero.mpr hvector

/-- One-zero specialization of the endpoint-safe weight-space first-jet
identity. -/
theorem sixNode_factorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero_of_regular_oneZeroFixedSheet
    {lam w z : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hwzero : w alpha = 0)
    (hwpos : ∀ i, i ≠ alpha → 0 < w i)
    (hzzero : z alpha = 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    (fderiv ℝ (fun v ↦
      sixNodeExplicitFactorNormalCoefficients lam
          (threeStepWeightReturn lam v) -
        sixNodeExplicitFactorNormalCoefficients lam v) w) z = 0 := by
  refine
    sixNode_factorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero_of_regular_nonnegativeFixedSheet
      hlam ?_ ?_ hsum hzsum hdet hHpos hdetNext hJpos hfixed
  · intro i
    by_cases hi : i = alpha
    · simpa [hi, hwzero]
    · exact (hwpos i hi).le
  · intro i hi
    by_cases hia : i = alpha
    · simpa [hia] using hzzero
    · exact False.elim ((hwpos i hia).ne' hi)

private theorem half_iteratedDeriv_two_mul_of_right_zero_first
    {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hg0 : g 0 = 0) (hgd : deriv g 0 = 0) :
    (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ f s * g s) 0 =
      f 0 * ((2 : ℝ)⁻¹ * iteratedDeriv 2 g 0) := by
  rw [half_iteratedDeriv_two_mul hf hg, hg0, hgd]
  ring

/-- The exact scalar reduction used for the virtual five-node transverse
coordinate.  If the incoming and returned normal values both vanish to first
order, changes in their two (possibly moving) root gaps do not contribute to
the half-second jet. -/
theorem half_iteratedDeriv_two_orientedTransverseIncrement
    {u₀ u₂ g₀ g₂ : ℝ → ℝ} {g c Gamma : ℝ}
    (hu₀ : ContDiffAt ℝ 2 u₀ 0) (hu₂ : ContDiffAt ℝ 2 u₂ 0)
    (hg₀ : ContDiffAt ℝ 2 g₀ 0) (hg₂ : ContDiffAt ℝ 2 g₂ 0)
    (hg₀base : g₀ 0 = g) (hg₂base : g₂ 0 = g) (hgne : g ≠ 0)
    (hu₀zero : u₀ 0 = 0) (hu₂zero : u₂ 0 = 0)
    (hu₀first : deriv u₀ 0 = 0) (hu₂first : deriv u₂ 0 = 0)
    (hGamma : (2 : ℝ)⁻¹ *
      iteratedDeriv 2 (fun s ↦ u₂ s - u₀ s) 0 = Gamma) :
    (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun s ↦ c * (-u₂ s / g₂ s) - c * (-u₀ s / g₀ s)) 0 =
      -(c / g) * Gamma := by
  have hg₀ne : g₀ 0 ≠ 0 := by simpa [hg₀base] using hgne
  have hg₂ne : g₂ 0 ≠ 0 := by simpa [hg₂base] using hgne
  let f₀ : ℝ → ℝ := fun s ↦ -c * (g₀ s)⁻¹
  let f₂ : ℝ → ℝ := fun s ↦ -c * (g₂ s)⁻¹
  have hf₀ : ContDiffAt ℝ 2 f₀ 0 := by
    dsimp [f₀]
    exact contDiffAt_const.mul (hg₀.inv hg₀ne)
  have hf₂ : ContDiffAt ℝ 2 f₂ 0 := by
    dsimp [f₂]
    exact contDiffAt_const.mul (hg₂.inv hg₂ne)
  have hprod₀ := half_iteratedDeriv_two_mul_of_right_zero_first
    hf₀ hu₀ hu₀zero hu₀first
  have hprod₂ := half_iteratedDeriv_two_mul_of_right_zero_first
    hf₂ hu₂ hu₂zero hu₂first
  have hsub : ContDiffAt ℝ 2 (fun s ↦ f₂ s * u₂ s) 0 := hf₂.mul hu₂
  have hsub₀ : ContDiffAt ℝ 2 (fun s ↦ f₀ s * u₀ s) 0 := hf₀.mul hu₀
  have hGamma' :
      (2 : ℝ)⁻¹ * iteratedDeriv 2 u₂ 0 -
        (2 : ℝ)⁻¹ * iteratedDeriv 2 u₀ 0 = Gamma := by
    rw [show (fun s ↦ u₂ s - u₀ s) = u₂ - u₀ by rfl,
      iteratedDeriv_sub hu₂ hu₀] at hGamma
    linarith
  rw [show (fun s ↦ c * (-u₂ s / g₂ s) - c * (-u₀ s / g₀ s)) =
      (fun s ↦ f₂ s * u₂ s - f₀ s * u₀ s) by
    funext s
    simp only [f₂, f₀, div_eq_mul_inv]
    ring]
  rw [show (fun s ↦ f₂ s * u₂ s - f₀ s * u₀ s) =
      (fun s ↦ f₂ s * u₂ s) - (fun s ↦ f₀ s * u₀ s) by rfl,
    iteratedDeriv_sub hsub hsub₀]
  rw [show (2 : ℝ)⁻¹ *
      (iteratedDeriv 2 (fun s ↦ f₂ s * u₂ s) 0 -
        iteratedDeriv 2 (fun s ↦ f₀ s * u₀ s) 0) =
      (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ f₂ s * u₂ s) 0 -
        (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ f₀ s * u₀ s) 0 by ring,
    hprod₂, hprod₀]
  simp only [f₂, f₀, hg₂base, hg₀base]
  rw [inv_eq_one_div]
  linear_combination -(c / g) * hGamma'

/-- Strict-sign form of the scalar reduction with the canonical orientation
`c = sign g`. -/
theorem half_iteratedDeriv_two_orientedTransverseIncrement_neg
    {u₀ u₂ g₀ g₂ : ℝ → ℝ} {g Gamma : ℝ}
    (hu₀ : ContDiffAt ℝ 2 u₀ 0) (hu₂ : ContDiffAt ℝ 2 u₂ 0)
    (hg₀ : ContDiffAt ℝ 2 g₀ 0) (hg₂ : ContDiffAt ℝ 2 g₂ 0)
    (hg₀base : g₀ 0 = g) (hg₂base : g₂ 0 = g) (hgne : g ≠ 0)
    (hu₀zero : u₀ 0 = 0) (hu₂zero : u₂ 0 = 0)
    (hu₀first : deriv u₀ 0 = 0) (hu₂first : deriv u₂ 0 = 0)
    (hGamma : (2 : ℝ)⁻¹ *
      iteratedDeriv 2 (fun s ↦ u₂ s - u₀ s) 0 = Gamma)
    (hGammaPos : 0 < Gamma) :
    (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun s ↦ Real.sign g * (-u₂ s / g₂ s) -
          Real.sign g * (-u₀ s / g₀ s)) 0 < 0 := by
  rw [half_iteratedDeriv_two_orientedTransverseIncrement
    hu₀ hu₂ hg₀ hg₂ hg₀base hg₂base hgne
      hu₀zero hu₂zero hu₀first hu₂first hGamma]
  have hratio : 0 < Real.sign g / g := by
    rcases lt_or_gt_of_ne hgne.symm with hgpos | hgneg
    · rw [Real.sign_of_pos hgpos]
      exact div_pos (by norm_num) hgpos
    · rw [Real.sign_of_neg hgneg]
      exact div_pos_of_neg_of_neg (by norm_num) hgneg
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hratio) hGammaPos

/-! ## The three raw half-second identities on the virtual face -/

/-- The three exact half-second factor identities needed by the curvature
calculation, specialized directly to the affine line whose tangent is the
inverse image of a pure factor-normal direction.  This endpoint-safe form
allows any nonnegative fixed sheet, including intersections of virtual-node
faces.  The curve is an affine ambient line, not a boundary inverse chart. -/
theorem sixNode_regularPureNormalAffine_three_factor_halfSecond_identities_of_tangent
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (u : Polynomial ℝ) (z : SixNodeProbabilityTangent)
    (hcoord : sixNodeExplicitFactorCoordinateTangentFDeriv lam w z =
      sixNodePureNormalCoordinateDirection u)
    (hzeroTangent : ∀ i, w i = 0 → z.1 i = 0) :
    let W₀ := sixNodeAffineWeightLine w z.1
    let W : ℕ → ℝ → Fin 6 → ℝ := fun n s ↦
      sixNodeCanonicalWeightOrbit lam (W₀ s) n
    let Kc : ℕ → ℝ → Polynomial ℝ := fun n s ↦
      sixNodeExplicitRecoveredQuadratic lam (W n s)
    let A : ℕ → ℝ → Polynomial ℝ := fun n s ↦
      sixNodeCanonicalCubic lam (W n s)
    let U : ℕ → ℝ → Polynomial ℝ := fun n s ↦
      sixNodeExplicitFactorNormal lam (W n s)
    let H : ℕ → ℝ → ℝ := fun n s ↦
      threeStepWeightEnergy lam (W n s)
    let raw : ℕ → Prop := fun n ↦
      sixNodeQuadraticHalfSecondJet (Kc n) * A n 0 * A (n + 1) 0 +
          Kc n 0 * sixNodeCubicHalfSecondJet (A n) * A (n + 1) 0 +
          Kc n 0 * A n 0 * sixNodeCubicHalfSecondJet (A (n + 1)) +
          sixNodeTangentOrbitQuadraticVariation lam w z.1 n *
            sixNodeTangentOrbitCubicVariation lam w z.1 n * A (n + 1) 0 +
          sixNodeTangentOrbitQuadraticVariation lam w z.1 n * A n 0 *
            sixNodeTangentOrbitCubicVariation lam w z.1 (n + 1) +
          Kc n 0 * sixNodeTangentOrbitCubicVariation lam w z.1 n *
            sixNodeTangentOrbitCubicVariation lam w z.1 (n + 1) =
        sixNodeNodalPolynomial lam *
            (sixNodeQuadraticHalfSecondJet (Kc n) +
              sixNodeAffineHalfSecondJet (U n)) +
          Polynomial.C ((2 : ℝ)⁻¹ * iteratedDeriv 2 (H (n + 1)) 0) *
            Kc n 0 +
          Polynomial.C (H (n + 1) 0) *
            sixNodeQuadraticHalfSecondJet (Kc (n + 1))
    raw 0 ∧ raw 1 ∧ raw 2 := by
  dsimp only
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let W₀ := sixNodeAffineWeightLine w z.1
  let W : ℕ → ℝ → Fin 6 → ℝ := fun n s ↦
    sixNodeCanonicalWeightOrbit lam (W₀ s) n
  let Kc : ℕ → ℝ → Polynomial ℝ := fun n s ↦
    sixNodeExplicitRecoveredQuadratic lam (W n s)
  let A : ℕ → ℝ → Polynomial ℝ := fun n s ↦
    sixNodeCanonicalCubic lam (W n s)
  let U : ℕ → ℝ → Polynomial ℝ := fun n s ↦
    sixNodeExplicitFactorNormal lam (W n s)
  let H : ℕ → ℝ → ℝ := fun n s ↦
    threeStepWeightEnergy lam (W n s)
  have hreturn : T (T w) = w := by
    simpa [T, threeStepWeightReturn] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  obtain ⟨hHnext, hKnext, _hUzero⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hW₀zero : W₀ 0 = w := by simp [W₀]
  have hWzero (m : Fin 4) :
      W (m : ℕ) 0 = sixNodeCanonicalWeightOrbit lam w (m : ℕ) := by
    dsimp [W]
    rw [hW₀zero]
  have hdetPhase (m : Fin 4) :
      (finiteMomentGram 3 lam (W (m : ℕ) 0)).det ≠ 0 := by
    rw [hWzero]
    fin_cases m
    · simpa [sixNodeCanonicalWeightOrbit] using hdet
    · simpa [sixNodeCanonicalWeightOrbit, T] using hdetNext
    · simpa [sixNodeCanonicalWeightOrbit, T, hreturn] using hdet
    · simpa [sixNodeCanonicalWeightOrbit, T, hreturn] using hdetNext
  have henergyPhase (m : Fin 4) :
      threeStepWeightEnergy lam (W (m : ℕ) 0) ≠ 0 := by
    rw [hWzero]
    fin_cases m
    · simpa [sixNodeCanonicalWeightOrbit] using hHpos.ne'
    · simpa [sixNodeCanonicalWeightOrbit, T] using hJpos.ne'
    · simpa [sixNodeCanonicalWeightOrbit, T, hreturn] using hHpos.ne'
    · simpa [sixNodeCanonicalWeightOrbit, T, hreturn] using hJpos.ne'
  have hW₀diff : ContDiffAt ℝ ⊤ W₀ 0 := by
    change ContDiffAt ℝ ⊤ (fun s : ℝ ↦ w + s • z.1) 0
    fun_prop
  have hT₀ : ContDiffAt ℝ ⊤ T w := by
    simpa [T] using contDiffAt_threeStepWeightMap lam hdet hHpos.ne'
  have hT₁ : ContDiffAt ℝ ⊤ T (T w) := by
    simpa [T] using contDiffAt_threeStepWeightMap lam hdetNext hJpos.ne'
  let W₁ : ℝ → Fin 6 → ℝ := fun s ↦ T (W₀ s)
  let W₂ : ℝ → Fin 6 → ℝ := fun s ↦ T (W₁ s)
  let W₃ : ℝ → Fin 6 → ℝ := fun s ↦ T (W₂ s)
  have hW₁diff : ContDiffAt ℝ ⊤ W₁ 0 := by
    have houter : ContDiffAt ℝ ⊤ T (W₀ 0) := by
      simpa [hW₀zero] using hT₀
    exact houter.comp 0 hW₀diff
  have hW₁zero : W₁ 0 = T w := by simp [W₁, hW₀zero]
  have hW₂diff : ContDiffAt ℝ ⊤ W₂ 0 := by
    have houter : ContDiffAt ℝ ⊤ T (W₁ 0) := by
      simpa [hW₁zero] using hT₁
    exact houter.comp 0 hW₁diff
  have hW₂zero : W₂ 0 = w := by simp [W₂, hW₁zero, hreturn]
  have hW₃diff : ContDiffAt ℝ ⊤ W₃ 0 := by
    have houter : ContDiffAt ℝ ⊤ T (W₂ 0) := by
      simpa [hW₂zero] using hT₀
    exact houter.comp 0 hW₂diff
  have hWdiff (m : Fin 4) : ContDiffAt ℝ ⊤ (W (m : ℕ)) 0 := by
    fin_cases m
    · simpa [W, W₁] using hW₀diff
    · simpa [W, W₁, sixNodeCanonicalWeightOrbit, T] using hW₁diff
    · simpa [W, W₁, W₂, sixNodeCanonicalWeightOrbit, T] using hW₂diff
    · simpa [W, W₁, W₂, W₃, sixNodeCanonicalWeightOrbit, T] using hW₃diff
  have hW₀deriv : HasDerivAt W₀ z.1 0 := by
    simpa [W₀] using hasDerivAt_sixNodeAffineWeightLine w z.1
  have hT₀deriv : HasFDerivAt T (fderiv ℝ T w) w :=
    hT₀.differentiableAt (by simp) |>.hasFDerivAt
  have hT₁deriv : HasFDerivAt T (fderiv ℝ T (T w)) (T w) :=
    hT₁.differentiableAt (by simp) |>.hasFDerivAt
  have hW₁deriv : HasDerivAt W₁ ((fderiv ℝ T w) z.1) 0 := by
    change HasDerivAt (T ∘ W₀) _ 0
    have houter : HasFDerivAt T (fderiv ℝ T w) (W₀ 0) := by
      simpa [hW₀zero] using hT₀deriv
    exact houter.comp_hasDerivAt 0 hW₀deriv
  have hW₂deriv : HasDerivAt W₂
      ((fderiv ℝ T (T w)) ((fderiv ℝ T w) z.1)) 0 := by
    change HasDerivAt (T ∘ W₁) _ 0
    have houter : HasFDerivAt T (fderiv ℝ T (T w)) (W₁ 0) := by
      simpa [hW₁zero] using hT₁deriv
    exact houter.comp_hasDerivAt 0 hW₁deriv
  have hW₃deriv : HasDerivAt W₃
      ((fderiv ℝ T w)
        ((fderiv ℝ T (T w)) ((fderiv ℝ T w) z.1))) 0 := by
    change HasDerivAt (T ∘ W₂) _ 0
    have houter : HasFDerivAt T (fderiv ℝ T w) (W₂ 0) := by
      simpa [hW₂zero] using hT₀deriv
    exact houter.comp_hasDerivAt 0 hW₂deriv
  have hWderiv (m : Fin 4) : HasDerivAt (W (m : ℕ))
      (sixNodeCanonicalWeightTangentOrbit lam w z.1 (m : ℕ)) 0 := by
    fin_cases m
    · simpa [W, W₁, sixNodeCanonicalWeightTangentOrbit] using hW₀deriv
    · simpa [W, W₁, T, sixNodeCanonicalWeightOrbit,
        sixNodeCanonicalWeightTangentOrbit] using hW₁deriv
    · simpa [W, W₁, W₂, T, sixNodeCanonicalWeightOrbit,
        sixNodeCanonicalWeightTangentOrbit] using hW₂deriv
    · simpa [W, W₁, W₂, W₃, T, hreturn,
        sixNodeCanonicalWeightOrbit,
        sixNodeCanonicalWeightTangentOrbit] using hW₃deriv
  have hdenom (m : Fin 4) : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (W (m : ℕ) s)).det ≠ 0 ∧
        threeStepWeightEnergy lam (W (m : ℕ) s) ≠ 0 := by
    have hWT := (hWdiff m).continuousAt.tendsto
    have hdT :=
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hWT
    have hHT :=
      (contDiffAt_threeStepWeightEnergy lam (hdetPhase m)).continuousAt.tendsto.comp
        hWT
    filter_upwards
      [hdT.eventually (eventually_ne_nhds (hdetPhase m)),
        hHT.eventually (eventually_ne_nhds (henergyPhase m))] with s hd hH
    exact ⟨hd, hH⟩
  have hKdiff (m : Fin 4) (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (Kc (m : ℕ) s).coeff (j : ℕ)) 0 := by
    have hout := contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam (hdetPhase m) (henergyPhase m) j
    change ContDiffAt ℝ 2
      ((fun v ↦ (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) ∘
        W (m : ℕ)) 0
    exact (hout.comp 0 (hWdiff m)).of_le (by simp)
  have hAdiff (m : Fin 4) (j : Fin 3) : ContDiffAt ℝ 2
      (fun s ↦ (A (m : ℕ) s).coeff (j : ℕ)) 0 := by
    have hout := contDiffAt_sixNodeCanonicalCubic_coeff (hdetPhase m) j
    change ContDiffAt ℝ 2
      ((fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) ∘
        W (m : ℕ)) 0
    exact (hout.comp 0 (hWdiff m)).of_le (by simp)
  have hUdiff (m : Fin 4) (hm : (m : ℕ) + 1 < 4) (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (U (m : ℕ) s).coeff (j : ℕ)) 0 := by
    let mn : Fin 4 := ⟨(m : ℕ) + 1, hm⟩
    have hout := contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam (hdetPhase m) (henergyPhase m) (hdetPhase mn) j
    change ContDiffAt ℝ 2
      ((fun v ↦ (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) ∘
        W (m : ℕ)) 0
    exact (hout.comp 0 (hWdiff m)).of_le (by simp)
  have hHdiff (m : Fin 4) : ContDiffAt ℝ 2 (H (m : ℕ)) 0 := by
    have hout := contDiffAt_threeStepWeightEnergy lam (hdetPhase m)
    change ContDiffAt ℝ 2
      ((fun v ↦ threeStepWeightEnergy lam v) ∘ W (m : ℕ)) 0
    exact (hout.comp 0 (hWdiff m)).of_le (by simp)
  have henergyZero : sixNodeTangentOrbitEnergyVariation lam w z.1 0 = 0 := by
    have hfull :
        (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) z.1 =
          sixNodePureNormalCoordinateDirection u := by
      simpa [sixNodeExplicitFactorCoordinateTangentFDeriv] using hcoord
    have htuple :=
      sixNodeExplicitFactorCoordinates_fderiv_apply_eq_of_regular
        (z := z.1) hlam hdet hHpos.ne' hdetNext hJpos.ne'
    rw [htuple] at hfull
    have hfirst := congrArg
      (fun c : SixNodeFactorCoordinateSpace ↦ c.1) hfull
    simpa [sixNodePureNormalCoordinateDirection,
      sixNodeTangentOrbitEnergyVariation,
      sixNodeCanonicalWeightOrbit,
      sixNodeCanonicalWeightTangentOrbit] using hfirst
  have hEphases :=
    sixNodeTangentOrbitEnergyVariation_phases_eq_zeroPhase_of_regular_nonnegativeFixedSheet
      (lam := lam) (w := w) (z := z.1)
      hlam hw hzeroTangent hsum z.2 hdet hHpos hdetNext hJpos hfixed
  have hE₁ : sixNodeTangentOrbitEnergyVariation lam w z.1 1 = 0 :=
    hEphases.1.trans henergyZero
  have hE₂ : sixNodeTangentOrbitEnergyVariation lam w z.1 2 = 0 :=
    hEphases.2.1.trans henergyZero
  have hE₃ : sixNodeTangentOrbitEnergyVariation lam w z.1 3 = 0 :=
    hEphases.2.2.trans henergyZero
  have hraw (n : ℕ) (hn : n + 1 < 4)
      (hEnergyFirst :
        sixNodeTangentOrbitEnergyVariation lam w z.1 (n + 1) = 0) :
      sixNodeQuadraticHalfSecondJet (Kc n) * A n 0 * A (n + 1) 0 +
          Kc n 0 * sixNodeCubicHalfSecondJet (A n) * A (n + 1) 0 +
          Kc n 0 * A n 0 * sixNodeCubicHalfSecondJet (A (n + 1)) +
          sixNodeTangentOrbitQuadraticVariation lam w z.1 n *
            sixNodeTangentOrbitCubicVariation lam w z.1 n * A (n + 1) 0 +
          sixNodeTangentOrbitQuadraticVariation lam w z.1 n * A n 0 *
            sixNodeTangentOrbitCubicVariation lam w z.1 (n + 1) +
          Kc n 0 * sixNodeTangentOrbitCubicVariation lam w z.1 n *
            sixNodeTangentOrbitCubicVariation lam w z.1 (n + 1) =
        sixNodeNodalPolynomial lam *
            (sixNodeQuadraticHalfSecondJet (Kc n) +
              sixNodeAffineHalfSecondJet (U n)) +
          Polynomial.C ((2 : ℝ)⁻¹ * iteratedDeriv 2 (H (n + 1)) 0) *
            Kc n 0 +
          Polynomial.C (H (n + 1) 0) *
            sixNodeQuadraticHalfSecondJet (Kc (n + 1)) := by
    let ni : Fin 4 := ⟨n, by omega⟩
    let mi : Fin 4 := ⟨n + 1, hn⟩
    have hKmono : ∀ᶠ s in nhds (0 : ℝ),
        Polynomial.IsMonicOfDegree (Kc n s) 2 := by
      filter_upwards [hdenom ni] with s hs
      exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hs.1 hs.2
    have hAmono : ∀ᶠ s in nhds (0 : ℝ),
        Polynomial.IsMonicOfDegree (A n s) 3 :=
      Filter.Eventually.of_forall fun s ↦
        sixNodeCanonicalCubic_isMonicOfDegree lam _
    have hBmono : ∀ᶠ s in nhds (0 : ℝ),
        Polynomial.IsMonicOfDegree (A (n + 1) s) 3 :=
      Filter.Eventually.of_forall fun s ↦
        sixNodeCanonicalCubic_isMonicOfDegree lam _
    have hUaffine : ∀ᶠ s in nhds (0 : ℝ), (U n s).natDegree ≤ 1 := by
      filter_upwards [hdenom ni, hdenom mi] with s hs ht
      exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hs.1 hs.2 ht.1 ht.2
    have hKnmono : ∀ᶠ s in nhds (0 : ℝ),
        Polynomial.IsMonicOfDegree (Kc (n + 1) s) 2 := by
      filter_upwards [hdenom mi] with s hs
      exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hs.1 hs.2
    have hKnzero : Kc (n + 1) 0 = Kc n 0 := by
      have hnle : n ≤ 2 := by omega
      interval_cases n <;>
        simp [Kc, W, W₀, sixNodeCanonicalWeightOrbit, T,
          hreturn, hKnext]
    have hKfirst (t : ℝ) : deriv (fun s ↦ (Kc n s).eval t) 0 =
        (sixNodeTangentOrbitQuadraticVariation lam w z.1 n).eval t := by
      have hh := hasDerivAt_monicQuadraticFamily_eval_comp_curve
        (F := sixNodeExplicitRecoveredQuadratic lam)
        (W := W n) (w := W n 0)
        (z := sixNodeCanonicalWeightTangentOrbit lam w z.1 n)
        (hWderiv ni) rfl hKmono
        (fun j ↦ (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
          hlam (hdetPhase ni) (henergyPhase ni) j).differentiableAt (by simp)) t
      have hbase : W n 0 = sixNodeCanonicalWeightOrbit lam w n := by
        simpa [ni] using hWzero ni
      simpa [Kc, sixNodeTangentOrbitQuadraticVariation, hbase] using hh.deriv
    have hAfirst (t : ℝ) : deriv (fun s ↦ (A n s).eval t) 0 =
        (sixNodeTangentOrbitCubicVariation lam w z.1 n).eval t := by
      have hh := hasDerivAt_monicCubicFamily_eval_comp_curve
        (F := sixNodeCanonicalCubic lam)
        (W := W n) (w := W n 0)
        (z := sixNodeCanonicalWeightTangentOrbit lam w z.1 n)
        (hWderiv ni) rfl
        (sixNodeCanonicalCubic_isMonicOfDegree lam)
        (fun j ↦ (contDiffAt_sixNodeCanonicalCubic_coeff
          (hdetPhase ni) j).differentiableAt (by simp)) t
      have hbase : W n 0 = sixNodeCanonicalWeightOrbit lam w n := by
        simpa [ni] using hWzero ni
      simpa [A, sixNodeTangentOrbitCubicVariation, hbase] using hh.deriv
    have hBfirst (t : ℝ) : deriv (fun s ↦ (A (n + 1) s).eval t) 0 =
        (sixNodeTangentOrbitCubicVariation lam w z.1 (n + 1)).eval t := by
      have hh := hasDerivAt_monicCubicFamily_eval_comp_curve
        (F := sixNodeCanonicalCubic lam)
        (W := W (n + 1)) (w := W (n + 1) 0)
        (z := sixNodeCanonicalWeightTangentOrbit lam w z.1 (n + 1))
        (hWderiv mi) rfl
        (sixNodeCanonicalCubic_isMonicOfDegree lam)
        (fun j ↦ (contDiffAt_sixNodeCanonicalCubic_coeff
          (hdetPhase mi) j).differentiableAt (by simp)) t
      have hbase : W (n + 1) 0 =
          sixNodeCanonicalWeightOrbit lam w (n + 1) := by
        simpa [mi] using hWzero mi
      simpa [A, sixNodeTangentOrbitCubicVariation, hbase] using hh.deriv
    have hHfirst : deriv (H (n + 1)) 0 = 0 := by
      have hout := (contDiffAt_threeStepWeightEnergy lam
        (hdetPhase mi)).differentiableAt (by simp)
      have hh := hout.hasFDerivAt.comp_hasDerivAt_of_eq 0
        (hWderiv mi) rfl
      have hderiv : deriv (H (n + 1)) 0 =
          sixNodeTangentOrbitEnergyVariation lam w z.1 (n + 1) := by
        have hbase := hWzero mi
        have hderivMi : deriv (H (mi : ℕ)) 0 =
            sixNodeTangentOrbitEnergyVariation lam w z.1 (mi : ℕ) := by
          change deriv
              ((fun v ↦ threeStepWeightEnergy lam v) ∘ W (mi : ℕ)) 0 =
            (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v)
              (sixNodeCanonicalWeightOrbit lam w (mi : ℕ)))
              (sixNodeCanonicalWeightTangentOrbit lam w z.1 (mi : ℕ))
          simpa [H, sixNodeTangentOrbitEnergyVariation, hbase] using hh.deriv
        simpa [mi] using hderivMi
      rw [hderiv, hEnergyFirst]
    have hfactor : ∀ᶠ s in nhds (0 : ℝ),
        Kc n s * A n s * A (n + 1) s =
          sixNodeNodalPolynomial lam * (Kc n s + U n s) +
            Polynomial.C (H (n + 1) s) * Kc (n + 1) s := by
      filter_upwards [hdenom ni, hdenom mi] with s hs ht
      simpa [Kc, A, U, H, W, sixNodeCanonicalWeightOrbit] using
        sixNode_explicit_factor_identity_of_regular
          hlam hs.1 hs.2 ht.1 ht.2
    exact sixNode_factor_halfSecond_identity
      hKmono hAmono hBmono hUaffine hKnmono
      (hKdiff ni) (hAdiff ni) (hAdiff mi)
      (hUdiff ni (by simpa [ni] using hn))
      (hKdiff mi) (hHdiff mi)
      rfl rfl rfl hKnzero rfl hKfirst hAfirst hBfirst hHfirst hfactor
  exact ⟨hraw 0 (by omega) hE₁,
    hraw 1 (by omega) hE₂,
    hraw 2 (by omega) hE₃⟩

/-- The inverse-coordinate specialization of
`sixNode_regularPureNormalAffine_three_factor_halfSecond_identities_of_tangent`.
Keeping this wrapper preserves the convenient clean-sheet interface, while
the core theorem can also be used at a common-factor collision once a
concrete supported tangent has been constructed. -/
theorem sixNode_regularPureNormalAffine_three_factor_halfSecond_identities_of_nonnegativeFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) :
    let E :=
      sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hsum hfixed hcoprime
    let z : SixNodeProbabilityTangent :=
      E.symm (sixNodePureNormalCoordinateDirection u)
    let W₀ := sixNodeAffineWeightLine w z.1
    let W : ℕ → ℝ → Fin 6 → ℝ := fun n s ↦
      sixNodeCanonicalWeightOrbit lam (W₀ s) n
    let Kc : ℕ → ℝ → Polynomial ℝ := fun n s ↦
      sixNodeExplicitRecoveredQuadratic lam (W n s)
    let A : ℕ → ℝ → Polynomial ℝ := fun n s ↦
      sixNodeCanonicalCubic lam (W n s)
    let U : ℕ → ℝ → Polynomial ℝ := fun n s ↦
      sixNodeExplicitFactorNormal lam (W n s)
    let H : ℕ → ℝ → ℝ := fun n s ↦
      threeStepWeightEnergy lam (W n s)
    let raw : ℕ → Prop := fun n ↦
      sixNodeQuadraticHalfSecondJet (Kc n) * A n 0 * A (n + 1) 0 +
          Kc n 0 * sixNodeCubicHalfSecondJet (A n) * A (n + 1) 0 +
          Kc n 0 * A n 0 * sixNodeCubicHalfSecondJet (A (n + 1)) +
          sixNodeTangentOrbitQuadraticVariation lam w z.1 n *
            sixNodeTangentOrbitCubicVariation lam w z.1 n * A (n + 1) 0 +
          sixNodeTangentOrbitQuadraticVariation lam w z.1 n * A n 0 *
            sixNodeTangentOrbitCubicVariation lam w z.1 (n + 1) +
          Kc n 0 * sixNodeTangentOrbitCubicVariation lam w z.1 n *
            sixNodeTangentOrbitCubicVariation lam w z.1 (n + 1) =
        sixNodeNodalPolynomial lam *
            (sixNodeQuadraticHalfSecondJet (Kc n) +
              sixNodeAffineHalfSecondJet (U n)) +
          Polynomial.C ((2 : ℝ)⁻¹ * iteratedDeriv 2 (H (n + 1)) 0) *
            Kc n 0 +
          Polynomial.C (H (n + 1) 0) *
            sixNodeQuadraticHalfSecondJet (Kc (n + 1))
    raw 0 ∧ raw 1 ∧ raw 2 := by
  dsimp only
  let E :=
    sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
      hlam hdet hHpos.ne' hdetNext hJpos.ne' hsum hfixed hcoprime
  let z : SixNodeProbabilityTangent :=
    E.symm (sixNodePureNormalCoordinateDirection u)
  apply
    sixNode_regularPureNormalAffine_three_factor_halfSecond_identities_of_tangent
      hlam hw hsum hdet hHpos hdetNext hJpos hfixed u z
  · change E z = sixNodePureNormalCoordinateDirection u
    exact E.apply_symm_apply (sixNodePureNormalCoordinateDirection u)
  · intro i hi
    simpa [z, E] using
      sixNode_regularPureNormalTangent_apply_eq_zero_of_weight_eq_zero
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hsum hfixed hcoprime u hi

/-! ## Curvature response without division by the root shear -/

set_option maxHeartbeats 2000000 in
/-- Polynomial form of the two-phase curvature response with the root-shear
coefficient left unscaled.  Unlike the normalized response lemma, this is
valid when `d = 0`; hence it includes nodal/end-point recovered roots. -/
theorem sixNode_twoPhase_unscaledCurvatureResponse_eval_first
    {P Q D a k b ell r s : Polynomial ℝ}
    {C d eta zeta rho sigma : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hPrho : P.eval rho ≠ 0) (hQrho : Q.eval rho ≠ 0)
    (hfixed : P * Q = D + Polynomial.C C)
    (ha : a.natDegree ≤ 1) (hk : k.natDegree ≤ 1)
    (hb : b.natDegree ≤ 1) (hell : ell.natDegree ≤ 1)
    (hphaseOne :
      ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * Q * r +
          Polynomial.C d * ((Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference D sigma) =
        D * a + Polynomial.C eta *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * k)
    (hphaseTwo :
      Polynomial.C C * k +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * r * Q +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * P * s +
          Polynomial.C (2 * d) * ((Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference D sigma) =
        D * b + Polynomial.C zeta *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * ell) :
    b.eval rho = d *
      (P.eval sigma / P.eval rho + Q.eval sigma / Q.eval rho) := by
  let u := Polynomial.X - Polynomial.C rho
  let K := (Polynomial.X - Polynomial.C rho) *
    (Polynomial.X - Polynomial.C sigma)
  let JP := sixNodeDividedDifference P sigma
  let JQ := sixNodeDividedDifference Q sigma
  let JD := sixNodeDividedDifference D sigma
  let g := sigma - rho
  let S := u * JP + Polynomial.C (P.eval sigma)
  let RQ := Polynomial.C (P.eval sigma) *
    (Polynomial.C g * JQ - Polynomial.C (Q.eval sigma))
  let SP := u * JQ + Polynomial.C (Q.eval sigma)
  let RP := Polynomial.C (Q.eval sigma) *
    (Polynomial.C g * JP - Polynomial.C (P.eval sigma))
  let A := -Polynomial.C C * a + Polynomial.C eta * K +
    Polynomial.C C * k
  let A₂ := -Polynomial.C C * a + Polynomial.C eta * K +
    Polynomial.C C * (k + k) + Polynomial.C d * RP
  let B₂ := -Polynomial.C C * b + Polynomial.C zeta * K +
    Polynomial.C C * ell
  have hphaseOne' : K * Q * r + Polynomial.C d * (u * JD) =
      D * a + Polynomial.C eta * K + Polynomial.C C * k := by
    simpa [K, u, JD] using hphaseOne
  have hphaseTwo' : Polynomial.C C * k + K * r * Q + K * P * s +
      Polynomial.C (2 * d) * (u * JD) =
        D * b + Polynomial.C zeta * K + Polynomial.C C * ell := by
    simpa [K, u, JD] using hphaseTwo
  have hfixedSwap : Q * P = D + Polynomial.C C := by
    simpa [mul_comm] using hfixed
  have hforceQ : u * JD = Q * S + RQ := by
    simpa [u, JP, JQ, JD, g, S, RQ] using
      (sixNode_pureRootNormal_forcing_decomposition
        (rho := rho) (sigma := sigma) hfixed)
  have hforceP : u * JD = P * SP + RP := by
    simpa [u, JP, JQ, JD, g, SP, RP] using
      (sixNode_pureRootNormal_forcing_decomposition
        (P := Q) (Q := P) (rho := rho) (sigma := sigma) hfixedSwap)
  have hD : D = P * Q - Polynomial.C C := by
    calc
      D = (D + Polynomial.C C) - Polynomial.C C := by ring
      _ = P * Q - Polynomial.C C := by rw [← hfixed]
  have hfactorOne : D.eval rho * a.eval rho + C * k.eval rho = 0 := by
    have he := congrArg (fun F : Polynomial ℝ ↦ F.eval rho) hphaseOne'
    simpa [K, u] using he.symm
  have hRQeq : Polynomial.C d * RQ =
      Q * (P * a - K * r - Polynomial.C d * S) + A := by
    calc
      Polynomial.C d * RQ =
          Polynomial.C d * (Q * S + RQ) - Polynomial.C d * (Q * S) := by
        ring
      _ = Polynomial.C d * (u * JD) -
          Polynomial.C d * (Q * S) := by rw [hforceQ]
      _ = (D * a + Polynomial.C eta * K + Polynomial.C C * k -
          K * Q * r) - Polynomial.C d * (Q * S) := by
        rw [← hphaseOne']
        ring
      _ = Q * (P * a - K * r - Polynomial.C d * S) + A := by
        rw [hD]
        dsimp [A]
        ring
  have hJQdeg : JQ.natDegree ≤ 2 := by
    dsimp [JQ]
    exact sixNodeDividedDifference_natDegree_le_two hQ.natDegree_eq.le sigma
  have hRQdeg : RQ.natDegree ≤ 2 := by
    dsimp [RQ]
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply (Polynomial.natDegree_sub_le _ _).trans
    exact max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans hJQdeg) (by simp)
  have hKdeg : K.natDegree = 2 := by
    dsimp [K]
    exact ((Polynomial.isMonicOfDegree_X_sub_one rho).mul
      (Polynomial.isMonicOfDegree_X_sub_one sigma)).natDegree_eq
  have ha2 : a.natDegree ≤ 2 := ha.trans (by omega)
  have hk2 : k.natDegree ≤ 2 := hk.trans (by omega)
  have hb2 : b.natDegree ≤ 2 := hb.trans (by omega)
  have hell2 : ell.natDegree ≤ 2 := hell.trans (by omega)
  have hCa : (Polynomial.C (-C) * a).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le (-C) a).trans ha2
  have hetaK : (Polynomial.C eta * K).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le eta K).trans hKdeg.le
  have hCk : (Polynomial.C C * k).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le C k).trans hk2
  have hAdeg : A.natDegree ≤ 2 := by
    dsimp [A]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_add_le _ _).trans
      exact max_le (by simpa using hCa) hetaK
    · exact hCk
  have hdRQdeg : (Polynomial.C d * RQ).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans hRQdeg
  have hRQlow : Polynomial.C d * RQ = A := by
    apply polynomial_eq_of_sub_dvd_monicCubic hQ hdRQdeg hAdeg
    refine ⟨P * a - K * r - Polynomial.C d * S, ?_⟩
    rw [hRQeq]
    ring
  have hRQeval : RQ.eval rho = -P.eval sigma * Q.eval rho := by
    dsimp [RQ, JQ, g]
    exact sixNode_pureRootNormal_forcing_representative_eval_first
      P Q rho sigma
  have hreducedOne : -(d * P.eval sigma) * Q.eval rho =
      -C * a.eval rho + C * k.eval rho := by
    have he := congrArg (fun F : Polynomial ℝ ↦ F.eval rho) hRQlow
    rw [show (Polynomial.C d * RQ).eval rho = d * RQ.eval rho by simp,
      hRQeval] at he
    simp only [A, K, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, add_zero] at he
    linear_combination he
  have hfactorTwo : C * k.eval rho =
      D.eval rho * b.eval rho + C * ell.eval rho := by
    have he := congrArg (fun F : Polynomial ℝ ↦ F.eval rho) hphaseTwo'
    simpa [K, u] using he
  have hleft : Polynomial.C C * k + K * r * Q + K * P * s +
      Polynomial.C (2 * d) * (u * JD) =
        P * (Q * a + K * s + Polynomial.C d * SP) + A₂ := by
    calc
      Polynomial.C C * k + K * r * Q + K * P * s +
          Polynomial.C (2 * d) * (u * JD) =
        (K * Q * r + Polynomial.C d * (u * JD)) + K * P * s +
          Polynomial.C d * (u * JD) + Polynomial.C C * k := by
        rw [show Polynomial.C (2 * d) =
          Polynomial.C d + Polynomial.C d by
            rw [show 2 * d = d + d by ring, map_add]]
        ring
      _ = (D * a + Polynomial.C eta * K + Polynomial.C C * k) +
          K * P * s + Polynomial.C d * (u * JD) +
            Polynomial.C C * k := by rw [hphaseOne']
      _ = (D * a + Polynomial.C eta * K + Polynomial.C C * k) +
          K * P * s + Polynomial.C d * (P * SP + RP) +
            Polynomial.C C * k := by rw [hforceP]
      _ = P * (Q * a + K * s + Polynomial.C d * SP) + A₂ := by
        rw [hD]
        dsimp [A₂]
        ring
  have hright : D * b + Polynomial.C zeta * K + Polynomial.C C * ell =
      P * (Q * b) + B₂ := by
    rw [hD]
    dsimp [B₂]
    ring
  have hA₂eq : A₂ = P *
      (Q * b - (Q * a + K * s + Polynomial.C d * SP)) + B₂ := by
    calc
      A₂ = (P * (Q * a + K * s + Polynomial.C d * SP) + A₂) -
          P * (Q * a + K * s + Polynomial.C d * SP) := by ring
      _ = (P * (Q * b) + B₂) -
          P * (Q * a + K * s + Polynomial.C d * SP) := by
        rw [← hright, ← hphaseTwo', hleft]
      _ = _ := by ring
  have hJPdeg : JP.natDegree ≤ 2 := by
    dsimp [JP]
    exact sixNodeDividedDifference_natDegree_le_two hP.natDegree_eq.le sigma
  have hRPdeg : RP.natDegree ≤ 2 := by
    dsimp [RP]
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply (Polynomial.natDegree_sub_le _ _).trans
    exact max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans hJPdeg) (by simp)
  have hA₂deg : A₂.natDegree ≤ 2 := by
    dsimp [A₂]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_add_le _ _).trans
        exact max_le (by simpa using hCa) hetaK
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_add_le _ _).trans
            ((max_le hk hk).trans (by omega)))
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hRPdeg
  have hB₂deg : B₂.natDegree ≤ 2 := by
    dsimp [B₂]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_add_le _ _).trans
      exact max_le
        (by simpa only [map_neg] using
          ((Polynomial.natDegree_C_mul_le (-C) b).trans hb2))
        ((Polynomial.natDegree_C_mul_le zeta K).trans hKdeg.le)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        hell2
  have hA₂low : A₂ = B₂ := by
    apply polynomial_eq_of_sub_dvd_monicCubic hP hA₂deg hB₂deg
    refine ⟨Q * b - (Q * a + K * s + Polynomial.C d * SP), ?_⟩
    rw [hA₂eq]
    ring
  have hRPeval : RP.eval rho = -Q.eval sigma * P.eval rho := by
    dsimp [RP, JP, g]
    exact sixNode_pureRootNormal_forcing_representative_eval_first
      Q P rho sigma
  have hreleasedTwo :
      -C * a.eval rho + 2 * C * k.eval rho -
          (d * Q.eval sigma) * P.eval rho =
        -C * b.eval rho + C * ell.eval rho := by
    have he := congrArg (fun F : Polynomial ℝ ↦ F.eval rho) hA₂low
    simp only [A₂, B₂, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_neg, Polynomial.eval_C] at he
    rw [hRPeval] at he
    simp [K] at he
    linear_combination he
  have hbEval := sixNode_phaseTwo_response_evaluation
    (Pbase := P.eval rho) (Qbase := Q.eval rho)
    (Dbase := D.eval rho) (C := C)
    (Pother := d * P.eval sigma) (Qother := d * Q.eval sigma)
    hPrho hQrho (sixNode_fixedSheet_eval (t := rho) hfixed)
      hreducedOne hreleasedTwo hfactorTwo
  calc
    b.eval rho =
        (d * P.eval sigma) / P.eval rho +
          (d * Q.eval sigma) / Q.eval rho := hbEval
    _ = d * (P.eval sigma / P.eval rho +
        Q.eval sigma / Q.eval rho) := by
      field_simp [hPrho, hQrho]

/-- The three-phase curvature cancellation with an arbitrary phase-zero
second jet.  Only the increment `a₂-a₀` survives, as required when the
weight curve is affine rather than a factor-coordinate line. -/
theorem sixNode_threePhase_halfJet_curvatureIncrement_eval_first
    {P Q D p q x₀ x₁ x₂ x₃ ell₀ ell₁ ell₂ ell₃
      a₀ a₁ a₂ : Polynomial ℝ}
    {C d eta₁ eta₂ eta₃ rho sigma : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hPrho : P.eval rho ≠ 0) (hQrho : Q.eval rho ≠ 0)
    (hd : d ≠ 0)
    (hdval : d = -D.eval sigma / C)
    (hfixed : P * Q = D + Polynomial.C C)
    (ha₀ : a₀.natDegree ≤ 1) (ha₁ : a₁.natDegree ≤ 1)
    (ha₂ : a₂.natDegree ≤ 1)
    (hell₀ : ell₀.natDegree ≤ 1) (hell₁ : ell₁.natDegree ≤ 1)
    (hell₂ : ell₂.natDegree ≤ 1) (hell₃ : ell₃.natDegree ≤ 1)
    (hphaseZero :
      Polynomial.C C * ell₀ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * Q * x₀ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * P * x₁ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * p * q =
        D * a₀ + Polynomial.C eta₁ *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * ell₁)
    (hphaseOne :
      Polynomial.C C * ell₁ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * P * x₁ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * Q * x₂ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * p * q +
          Polynomial.C d * ((Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference D sigma) =
        D * a₁ + Polynomial.C eta₂ *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * ell₂)
    (hphaseTwo :
      Polynomial.C C * ell₂ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * Q * x₂ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * P * x₃ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * p * q +
          Polynomial.C (2 * d) * ((Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference D sigma) =
        D * a₂ + Polynomial.C eta₃ *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * ell₃) :
    (a₂ - a₀).eval rho =
      sixNodeFirstRootCurvature P Q D C rho sigma := by
  let K := (Polynomial.X - Polynomial.C rho) *
    (Polynomial.X - Polynomial.C sigma)
  let u := Polynomial.X - Polynomial.C rho
  let J := sixNodeDividedDifference D sigma
  let r := Polynomial.C d⁻¹ * (x₂ - x₀)
  let s := Polynomial.C d⁻¹ * (x₃ - x₁)
  let a := Polynomial.C d⁻¹ * (a₁ - a₀)
  let b := Polynomial.C d⁻¹ * (a₂ - a₀)
  let k := Polynomial.C d⁻¹ *
    (ell₂ - Polynomial.C 2 * ell₁ + ell₀)
  let ell := Polynomial.C d⁻¹ *
    (ell₃ - Polynomial.C 3 * ell₁ + Polynomial.C 2 * ell₀)
  let eta := (eta₂ - eta₁) / d
  let zeta := (eta₃ - eta₁) / d
  have hrawOne :
      K * Q * (x₂ - x₀) + Polynomial.C d * (u * J) =
        D * (a₁ - a₀) + Polynomial.C (eta₂ - eta₁) * K +
          Polynomial.C C *
            (ell₂ - Polynomial.C 2 * ell₁ + ell₀) := by
    dsimp [K, u, J] at hphaseZero hphaseOne ⊢
    simp only [map_sub, map_ofNat] at hphaseZero hphaseOne ⊢
    linear_combination hphaseOne - hphaseZero
  have hrawTwo :
      Polynomial.C C *
            (ell₂ - Polynomial.C 2 * ell₁ + ell₀) +
          K * (x₂ - x₀) * Q + K * P * (x₃ - x₁) +
          Polynomial.C (2 * d) * (u * J) =
        D * (a₂ - a₀) + Polynomial.C (eta₃ - eta₁) * K +
          Polynomial.C C *
            (ell₃ - Polynomial.C 3 * ell₁ + Polynomial.C 2 * ell₀) := by
    dsimp [K, u, J] at hphaseZero hphaseTwo ⊢
    simp only [map_sub, map_ofNat] at hphaseZero hphaseTwo ⊢
    linear_combination hphaseTwo - hphaseZero
  have hcancel (F : Polynomial ℝ) :
      Polynomial.C d⁻¹ * (Polynomial.C d * F) = F := by
    rw [← mul_assoc, ← Polynomial.C_mul]
    simp [hd]
  have hCcancel : Polynomial.C d⁻¹ * Polynomial.C d = 1 := by
    rw [← Polynomial.C_mul]
    simp [hd]
  have hcancelTwo (F : Polynomial ℝ) :
      Polynomial.C d⁻¹ * (Polynomial.C (2 * d) * F) = F + F := by
    rw [show Polynomial.C (2 * d) =
        Polynomial.C 2 * Polynomial.C d by rw [← Polynomial.C_mul]]
    have hCtwo : Polynomial.C (2 : ℝ) = (2 : Polynomial ℝ) := rfl
    rw [hCtwo]
    calc
      Polynomial.C d⁻¹ * (2 * Polynomial.C d * F) =
          2 * (Polynomial.C d⁻¹ * Polynomial.C d) * F := by ring
      _ = F + F := by rw [hCcancel]; ring
  have hphaseOneScaled :
      K * Q * r + u * J =
        D * a + Polynomial.C eta * K + Polynomial.C C * k := by
    dsimp [r, a, k, eta]
    calc
      K * Q * (Polynomial.C d⁻¹ * (x₂ - x₀)) + u * J =
          Polynomial.C d⁻¹ *
            (K * Q * (x₂ - x₀) + Polynomial.C d * (u * J)) := by
        calc
          _ = Polynomial.C d⁻¹ * (K * Q * (x₂ - x₀)) + u * J := by ring
          _ = Polynomial.C d⁻¹ * (K * Q * (x₂ - x₀)) +
              Polynomial.C d⁻¹ * (Polynomial.C d * (u * J)) := by
            rw [hcancel]
          _ = _ := by ring
      _ = Polynomial.C d⁻¹ *
          (D * (a₁ - a₀) + Polynomial.C (eta₂ - eta₁) * K +
            Polynomial.C C *
              (ell₂ - Polynomial.C 2 * ell₁ + ell₀)) := by rw [hrawOne]
      _ = D * (Polynomial.C d⁻¹ * (a₁ - a₀)) +
          Polynomial.C ((eta₂ - eta₁) / d) * K +
          Polynomial.C C * (Polynomial.C d⁻¹ *
            (ell₂ - Polynomial.C 2 * ell₁ + ell₀)) := by
        rw [div_eq_mul_inv]
        simp only [map_mul, map_inv₀, map_eq_zero]
        ring
  have hphaseTwoScaled :
      Polynomial.C C * k + K * r * Q + K * P * s + (u * J + u * J) =
        D * b + Polynomial.C zeta * K + Polynomial.C C * ell := by
    dsimp [r, s, b, k, ell, zeta]
    calc
      Polynomial.C C * (Polynomial.C d⁻¹ *
            (ell₂ - Polynomial.C 2 * ell₁ + ell₀)) +
          K * (Polynomial.C d⁻¹ * (x₂ - x₀)) * Q +
          K * P * (Polynomial.C d⁻¹ * (x₃ - x₁)) +
          (u * J + u * J) =
        Polynomial.C d⁻¹ *
          (Polynomial.C C *
              (ell₂ - Polynomial.C 2 * ell₁ + ell₀) +
            K * (x₂ - x₀) * Q + K * P * (x₃ - x₁) +
            Polynomial.C (2 * d) * (u * J)) := by
        calc
          _ = Polynomial.C d⁻¹ * (Polynomial.C C *
                (ell₂ - Polynomial.C 2 * ell₁ + ell₀)) +
              Polynomial.C d⁻¹ * (K * (x₂ - x₀) * Q) +
              Polynomial.C d⁻¹ * (K * P * (x₃ - x₁)) +
              (u * J + u * J) := by ring
          _ = Polynomial.C d⁻¹ * (Polynomial.C C *
                (ell₂ - Polynomial.C 2 * ell₁ + ell₀)) +
              Polynomial.C d⁻¹ * (K * (x₂ - x₀) * Q) +
              Polynomial.C d⁻¹ * (K * P * (x₃ - x₁)) +
              Polynomial.C d⁻¹ *
                (Polynomial.C (2 * d) * (u * J)) := by rw [hcancelTwo]
          _ = _ := by ring
      _ = Polynomial.C d⁻¹ *
          (D * (a₂ - a₀) + Polynomial.C (eta₃ - eta₁) * K +
            Polynomial.C C *
              (ell₃ - Polynomial.C 3 * ell₁ + Polynomial.C 2 * ell₀)) := by
        rw [hrawTwo]
      _ = D * (Polynomial.C d⁻¹ * (a₂ - a₀)) +
          Polynomial.C ((eta₃ - eta₁) / d) * K +
          Polynomial.C C * (Polynomial.C d⁻¹ *
            (ell₃ - Polynomial.C 3 * ell₁ + Polynomial.C 2 * ell₀)) := by
        rw [div_eq_mul_inv]
        simp only [map_mul, map_inv₀, map_eq_zero]
        ring
  have ha : a.natDegree ≤ 1 := by
    dsimp [a]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le ha₁ ha₀))
  have hb : b.natDegree ≤ 1 := by
    dsimp [b]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le ha₂ ha₀))
  have hk : k.natDegree ≤ 1 := by
    dsimp [k]
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le hell₂ ((Polynomial.natDegree_C_mul_le _ _).trans hell₁)))
      hell₀)
  have hell : ell.natDegree ≤ 1 := by
    dsimp [ell]
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le hell₃ ((Polynomial.natDegree_C_mul_le _ _).trans hell₁)))
      ((Polynomial.natDegree_C_mul_le _ _).trans hell₀))
  have hresponse := sixNode_twoPhase_curvatureResponse_scaled_eval_first
    hP hQ hPrho hQrho hfixed ha hk hb hell
    (by simpa [K, u, J] using hphaseOneScaled)
    (by simpa [K, u, J] using hphaseTwoScaled)
  rw [← hdval] at hresponse
  have hbEval : b.eval rho = d⁻¹ * (a₂ - a₀).eval rho := by simp [b]
  rw [hbEval] at hresponse
  field_simp [hd] at hresponse
  exact hresponse

set_option maxHeartbeats 1000000 in
/-- Endpoint-safe form of the three-phase half-jet cancellation.  It keeps
the root shear unscaled, so the same curvature formula remains valid when
the complementary recovered root is nodal and `d = 0`. -/
theorem sixNode_threePhase_halfJet_curvatureIncrement_eval_first_unscaled
    {P Q D p q x₀ x₁ x₂ x₃ ell₀ ell₁ ell₂ ell₃
      a₀ a₁ a₂ : Polynomial ℝ}
    {C d eta₁ eta₂ eta₃ rho sigma : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hPrho : P.eval rho ≠ 0) (hQrho : Q.eval rho ≠ 0)
    (hdval : d = -D.eval sigma / C)
    (hfixed : P * Q = D + Polynomial.C C)
    (ha₀ : a₀.natDegree ≤ 1) (ha₁ : a₁.natDegree ≤ 1)
    (ha₂ : a₂.natDegree ≤ 1)
    (hell₀ : ell₀.natDegree ≤ 1) (hell₁ : ell₁.natDegree ≤ 1)
    (hell₂ : ell₂.natDegree ≤ 1) (hell₃ : ell₃.natDegree ≤ 1)
    (hphaseZero :
      Polynomial.C C * ell₀ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * Q * x₀ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * P * x₁ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * p * q =
        D * a₀ + Polynomial.C eta₁ *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * ell₁)
    (hphaseOne :
      Polynomial.C C * ell₁ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * P * x₁ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * Q * x₂ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * p * q +
          Polynomial.C d * ((Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference D sigma) =
        D * a₁ + Polynomial.C eta₂ *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * ell₂)
    (hphaseTwo :
      Polynomial.C C * ell₂ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * Q * x₂ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * P * x₃ +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * p * q +
          Polynomial.C (2 * d) * ((Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference D sigma) =
        D * a₂ + Polynomial.C eta₃ *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * ell₃) :
    (a₂ - a₀).eval rho =
      sixNodeFirstRootCurvature P Q D C rho sigma := by
  let K := (Polynomial.X - Polynomial.C rho) *
    (Polynomial.X - Polynomial.C sigma)
  let u := Polynomial.X - Polynomial.C rho
  let J := sixNodeDividedDifference D sigma
  let r := x₂ - x₀
  let s := x₃ - x₁
  let a := a₁ - a₀
  let b := a₂ - a₀
  let k := ell₂ - Polynomial.C 2 * ell₁ + ell₀
  let ell := ell₃ - Polynomial.C 3 * ell₁ + Polynomial.C 2 * ell₀
  let eta := eta₂ - eta₁
  let zeta := eta₃ - eta₁
  have hrawOne :
      K * Q * (x₂ - x₀) + Polynomial.C d * (u * J) =
        D * (a₁ - a₀) + Polynomial.C (eta₂ - eta₁) * K +
          Polynomial.C C *
            (ell₂ - Polynomial.C 2 * ell₁ + ell₀) := by
    dsimp [K, u, J] at hphaseZero hphaseOne ⊢
    simp only [map_sub, map_ofNat] at hphaseZero hphaseOne ⊢
    linear_combination hphaseOne - hphaseZero
  have hrawTwo :
      Polynomial.C C *
            (ell₂ - Polynomial.C 2 * ell₁ + ell₀) +
          K * (x₂ - x₀) * Q + K * P * (x₃ - x₁) +
          Polynomial.C (2 * d) * (u * J) =
        D * (a₂ - a₀) + Polynomial.C (eta₃ - eta₁) * K +
          Polynomial.C C *
            (ell₃ - Polynomial.C 3 * ell₁ + Polynomial.C 2 * ell₀) := by
    dsimp [K, u, J] at hphaseZero hphaseTwo ⊢
    simp only [map_sub, map_ofNat] at hphaseZero hphaseTwo ⊢
    linear_combination hphaseTwo - hphaseZero
  have ha : a.natDegree ≤ 1 := by
    dsimp [a]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le ha₁ ha₀)
  have hb : b.natDegree ≤ 1 := by
    dsimp [b]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le ha₂ ha₀)
  have hk : k.natDegree ≤ 1 := by
    dsimp [k]
    apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le hell₂ ((Polynomial.natDegree_C_mul_le _ _).trans hell₁)))
      hell₀
  have hell : ell.natDegree ≤ 1 := by
    dsimp [ell]
    apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le hell₃ ((Polynomial.natDegree_C_mul_le _ _).trans hell₁)))
      ((Polynomial.natDegree_C_mul_le _ _).trans hell₀)
  have hphaseOne' :
      K * Q * r + Polynomial.C d * (u * J) =
        D * a + Polynomial.C eta * K + Polynomial.C C * k := by
    simpa only [r, a, k, eta] using hrawOne
  have hphaseTwo' :
      Polynomial.C C * k + K * r * Q + K * P * s +
          Polynomial.C (2 * d) * (u * J) =
        D * b + Polynomial.C zeta * K + Polynomial.C C * ell := by
    simpa only [r, s, b, k, ell, zeta] using hrawTwo
  have hresponse := sixNode_twoPhase_unscaledCurvatureResponse_eval_first
    (P := P) (Q := Q) (D := D) (a := a) (k := k) (b := b)
    (ell := ell) (r := r) (s := s) (C := C) (d := d)
    (eta := eta) (zeta := zeta) (rho := rho) (sigma := sigma)
    hP hQ hPrho hQrho hfixed ha hk hb hell
    (by simpa only [K, u, J] using hphaseOne')
    (by simpa only [K, u, J] using hphaseTwo')
  rw [hdval] at hresponse
  simpa [b, sixNodeFirstRootCurvature] using hresponse

/-- On any regular nonnegative fixed sheet, including intersections of
virtual faces, the pure-normal half-second return increment at the first
recovered root is the explicit curvature coefficient. -/
theorem sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_first_of_tangent
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    {rho sigma : ℝ}
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hPrho : (sixNodeCanonicalCubic lam w).eval rho ≠ 0)
    (hQrho : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval rho ≠ 0)
    (z : SixNodeProbabilityTangent)
    (hcoord : sixNodeExplicitFactorCoordinateTangentFDeriv lam w z =
      sixNodePureNormalCoordinateDirection
        (Polynomial.X - Polynomial.C rho))
    (hzeroTangent : ∀ i, w i = 0 → z.1 i = 0) :
    let W₀ := sixNodeAffineWeightLine w z.1
    let U₀ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam (W₀ s)
    let U₂ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam
        (threeStepWeightReturn lam (W₀ s))
    (sixNodeAffineHalfSecondJet U₂ -
        sixNodeAffineHalfSecondJet U₀).eval rho =
      sixNodeFirstRootCurvature
        (sixNodeCanonicalCubic lam w)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
        (sixNodeNodalPolynomial lam)
        (threeStepWeightEnergy lam w) rho sigma := by
  dsimp only
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let u := Polynomial.X - Polynomial.C rho
  let J := sixNodeDividedDifference D sigma
  let d := -D.eval sigma / C
  let W₀ := sixNodeAffineWeightLine w z.1
  let W : ℕ → ℝ → Fin 6 → ℝ := fun n s ↦
    sixNodeCanonicalWeightOrbit lam (W₀ s) n
  let A : ℕ → ℝ → Polynomial ℝ := fun n s ↦
    sixNodeCanonicalCubic lam (W n s)
  let L : ℕ → ℝ → Polynomial ℝ := fun n s ↦
    sixNodeExplicitRecoveredQuadratic lam (W n s)
  let U : ℕ → ℝ → Polynomial ℝ := fun n s ↦
    sixNodeExplicitFactorNormal lam (W n s)
  let H : ℕ → ℝ → ℝ := fun n s ↦
    threeStepWeightEnergy lam (W n s)
  let p := sixNodeTangentOrbitCubicVariation lam w z.1 0
  let q := sixNodeTangentOrbitCubicVariation lam w z.1 1
  let k₀ := sixNodeTangentOrbitQuadraticVariation lam w z.1 0
  let k₁ := sixNodeTangentOrbitQuadraticVariation lam w z.1 1
  let k₂ := sixNodeTangentOrbitQuadraticVariation lam w z.1 2
  let x₀ := sixNodeCubicHalfSecondJet (A 0)
  let x₁ := sixNodeCubicHalfSecondJet (A 1)
  let x₂ := sixNodeCubicHalfSecondJet (A 2)
  let x₃ := sixNodeCubicHalfSecondJet (A 3)
  let ell₀ := sixNodeQuadraticHalfSecondJet (L 0)
  let ell₁ := sixNodeQuadraticHalfSecondJet (L 1)
  let ell₂ := sixNodeQuadraticHalfSecondJet (L 2)
  let ell₃ := sixNodeQuadraticHalfSecondJet (L 3)
  let a₀ := sixNodeAffineHalfSecondJet (U 0)
  let a₁ := sixNodeAffineHalfSecondJet (U 1)
  let a₂ := sixNodeAffineHalfSecondJet (U 2)
  let eta₁ := (2 : ℝ)⁻¹ * iteratedDeriv 2 (H 1) 0
  let eta₂ := (2 : ℝ)⁻¹ * iteratedDeriv 2 (H 2) 0
  let eta₃ := (2 : ℝ)⁻¹ * iteratedDeriv 2 (H 3) 0
  have hu : u.natDegree ≤ 1 := by
    simpa [u] using Polynomial.natDegree_X_sub_C_le rho
  have hCne : C ≠ 0 := by simpa [C] using hHpos.ne'
  have hreturn : threeStepWeightMap lam (threeStepWeightMap lam w) = w := by
    simpa [threeStepWeightReturn] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  obtain ⟨hHnext, hKnext, _hUbase⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hbaseA₀ : A 0 0 = P := by simp [A, W, W₀, P]
  have hbaseA₁ : A 1 0 = Q := by
    simp [A, W, W₀, Q, sixNodeCanonicalWeightOrbit]
  have hbaseA₂ : A 2 0 = P := by
    simp [A, W, W₀, P, sixNodeCanonicalWeightOrbit, hreturn]
  have hbaseA₃ : A 3 0 = Q := by
    simp [A, W, W₀, Q, sixNodeCanonicalWeightOrbit, hreturn]
  have hbaseL₀ : L 0 0 = K := by simp [L, W, W₀, K]
  have hbaseL₁ : L 1 0 = K := by
    simp [L, W, W₀, K, sixNodeCanonicalWeightOrbit, hKnext]
  have hbaseL₂ : L 2 0 = K := by
    simp [L, W, W₀, K, sixNodeCanonicalWeightOrbit, hreturn]
  have hbaseL₃ : L 3 0 = K := by
    simp [L, W, W₀, K, sixNodeCanonicalWeightOrbit, hreturn, hKnext]
  have hbaseH₁ : H 1 0 = C := by
    simp [H, W, W₀, C, sixNodeCanonicalWeightOrbit, hHnext]
  have hbaseH₂ : H 2 0 = C := by
    simp [H, W, W₀, C, sixNodeCanonicalWeightOrbit, hreturn]
  have hbaseH₃ : H 3 0 = C := by
    simp [H, W, W₀, C, sixNodeCanonicalWeightOrbit, hreturn, hHnext]
  have hfull : (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) z.1 =
      sixNodePureNormalCoordinateDirection u := by
    simpa [sixNodeExplicitFactorCoordinateTangentFDeriv] using hcoord
  have htuple := sixNodeExplicitFactorCoordinates_fderiv_apply_eq_of_regular
    (z := z.1) hlam hdet hHpos.ne' hdetNext hJpos.ne'
  rw [htuple] at hfull
  have hkcoeff (j : Fin 2) :
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w) z.1 = 0 := by
    have hj := congrArg (fun c : SixNodeFactorCoordinateSpace ↦ c.2.1 j) hfull
    simpa [sixNodePureNormalCoordinateDirection] using hj
  have hucoeff (j : Fin 2) :
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z.1 =
        u.coeff (j : ℕ) := by
    have hj := congrArg (fun c : SixNodeFactorCoordinateSpace ↦ c.2.2 j) hfull
    simpa [sixNodePureNormalCoordinateDirection] using hj
  have hk₀ : k₀ = 0 := by
    simpa [k₀, sixNodeTangentOrbitQuadraticVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit] using
        sixNodeMonicQuadraticDirectionalVariation_eq_zero hkcoeff
  have hu₀ : sixNodeTangentOrbitNormalVariation lam w z.1 0 = u := by
    change sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w z.1 = u
    have h₀ := hucoeff (0 : Fin 2)
    have h₁ := hucoeff (1 : Fin 2)
    simp [sixNodeAffinePolynomialDirectionalVariation, u] at h₀ h₁ ⊢
    rw [h₀, h₁]
    simp [sub_eq_add_neg]
  have hp₂ : sixNodeTangentOrbitCubicVariation lam w z.1 2 = p := by
    simpa [p] using
      sixNodeTangentOrbitCubicVariation_two_eq_zeroPhase_of_regular
        (z := z.1) hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hfixed₁ := sixNode_reversed_fixedSheet_of_regular_fixedSheet
    hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hp₃ : sixNodeTangentOrbitCubicVariation lam w z.1 3 = q := by
    have hodd :=
      sixNodeTangentOrbitCubicVariation_two_eq_zeroPhase_of_regular
        (lam := lam) (w := threeStepWeightMap lam w)
        (z := (fderiv ℝ (threeStepWeightMap lam) w) z.1)
        hlam hdetNext hJpos.ne'
        (by simpa [hreturn] using hdet)
        (by simpa [hreturn] using hHpos.ne') hfixed₁
    simpa [q, sixNodeTangentOrbitCubicVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
      hreturn] using hodd
  have hshear := sixNode_quadraticVariation_tangentPhase_relations_of_regular
    (z := z.1) hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  change sixNodeFactorRemainder K
      (D * sixNodeTangentOrbitNormalVariation lam w z.1 0) =
        Polynomial.C C * (k₀ - k₁) ∧
      k₂ - k₁ = k₁ - k₀ at hshear
  have hKroots' : K =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma) := by simpa [K] using hKroots
  rw [hk₀, hu₀, hKroots', sixNodeFactorRemainder_pureRootNormal] at hshear
  have hCd : C * d = -D.eval sigma := by
    dsimp [d]
    field_simp [hCne]
  have hk₁ : k₁ = Polynomial.C d * u := by
    apply Polynomial.funext
    intro t
    have ht : D.eval sigma * (t - rho) = C * (-k₁.eval t) := by
      simpa only [Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_zero,
        Polynomial.eval_neg, zero_sub] using
        congrArg (fun F : Polynomial ℝ ↦ F.eval t) hshear.1
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [show u.eval t = t - rho by simp [u]]
    apply mul_left_cancel₀ hCne
    rw [← mul_assoc, hCd]
    linear_combination ht
  have hk₂ : k₂ = Polynomial.C (2 * d) * u := by
    have hr := hshear.2
    rw [hk₁] at hr
    calc
      k₂ = Polynomial.C d * u + Polynomial.C d * u := by
        linear_combination hr
      _ = Polynomial.C (2 * d) * u := by
        simp only [map_mul, map_ofNat]
        ring
  have hfirstPhase := sixNode_tangentOrbit_factorPhase_zero_identity_of_regular
    (z := z.1) hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  change Polynomial.C C * k₀ + K * (p * Q + P * q) =
      D * sixNodeTangentOrbitNormalVariation lam w z.1 0 +
        Polynomial.C (sixNodeTangentOrbitEnergyVariation lam w z.1 1) * K +
          Polynomial.C C * k₁ at hfirstPhase
  have henergyZero : sixNodeTangentOrbitEnergyVariation lam w z.1 0 = 0 := by
    have hh := congrArg (fun c : SixNodeFactorCoordinateSpace ↦ c.1) hfull
    simpa [sixNodePureNormalCoordinateDirection,
      sixNodeTangentOrbitEnergyVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit] using hh
  have hEphases :=
    sixNodeTangentOrbitEnergyVariation_phases_eq_zeroPhase_of_regular_nonnegativeFixedSheet
      (lam := lam) (w := w) (z := z.1)
      hlam hw hzeroTangent hsum z.2 hdet hHpos hdetNext hJpos hfixed
  have hE₁ : sixNodeTangentOrbitEnergyVariation lam w z.1 1 = 0 :=
    hEphases.1.trans henergyZero
  rw [hk₀, hu₀, hE₁, hk₁] at hfirstPhase
  have hcubic : p * Q + P * q = J := by
    apply (mul_left_cancel₀ (show K ≠ 0 by
      rw [hKroots']
      exact ((Polynomial.monic_X_sub_C rho).mul
        (Polynomial.monic_X_sub_C sigma)).ne_zero))
    have hpure := sixNode_pureRootNormal_division D rho sigma
    dsimp [P, Q, K, C, D, p, q, J] at hfirstPhase ⊢
    rw [hKroots] at hfirstPhase ⊢
    calc
      ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * (p * Q + P * q) =
          D * u + Polynomial.C C * (Polynomial.C d * u) := by
        simpa [u] using hfirstPhase
      _ = ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * J := by
        rw [hpure, ← mul_assoc, ← Polynomial.C_mul, hCd, map_neg]
        ring
  obtain ⟨hraw₀, hraw₁, hraw₂⟩ :=
    sixNode_regularPureNormalAffine_three_factor_halfSecond_identities_of_tangent
      (lam := lam) (w := w)
      hlam hw hsum hdet hHpos hdetNext hJpos hfixed u z hcoord hzeroTangent
  change ell₀ * A 0 0 * A 1 0 + L 0 0 * x₀ * A 1 0 +
      L 0 0 * A 0 0 * x₁ + k₀ * p * A 1 0 +
      k₀ * A 0 0 * q + L 0 0 * p * q =
    D * (ell₀ + a₀) + Polynomial.C eta₁ * L 0 0 +
      Polynomial.C (H 1 0) * ell₁ at hraw₀
  change ell₁ * A 1 0 * A 2 0 + L 1 0 * x₁ * A 2 0 +
      L 1 0 * A 1 0 * x₂ + k₁ * q * A 2 0 +
      k₁ * A 1 0 * sixNodeTangentOrbitCubicVariation lam w z.1 2 +
      L 1 0 * q * sixNodeTangentOrbitCubicVariation lam w z.1 2 =
    D * (ell₁ + a₁) + Polynomial.C eta₂ * L 1 0 +
      Polynomial.C (H 2 0) * ell₂ at hraw₁
  change ell₂ * A 2 0 * A 3 0 + L 2 0 * x₂ * A 3 0 +
      L 2 0 * A 2 0 * x₃ + k₂ *
        sixNodeTangentOrbitCubicVariation lam w z.1 2 * A 3 0 +
      k₂ * A 2 0 * sixNodeTangentOrbitCubicVariation lam w z.1 3 +
      L 2 0 * sixNodeTangentOrbitCubicVariation lam w z.1 2 *
        sixNodeTangentOrbitCubicVariation lam w z.1 3 =
    D * (ell₂ + a₂) + Polynomial.C eta₃ * L 2 0 +
      Polynomial.C (H 3 0) * ell₃ at hraw₂
  rw [hbaseA₀, hbaseA₁, hbaseL₀, hbaseH₁, hk₀] at hraw₀
  rw [hbaseA₁, hbaseA₂, hbaseL₁, hbaseH₂, hp₂, hk₁] at hraw₁
  rw [hbaseA₂, hbaseA₃, hbaseL₂, hbaseH₃, hp₂, hp₃, hk₂] at hraw₂
  have hcross₁ : (Polynomial.C d * u) * q * P +
      (Polynomial.C d * u) * Q * p = Polynomial.C d * (u * J) := by
    calc
      _ = Polynomial.C d * u * (p * Q + P * q) := by ring
      _ = _ := by rw [hcubic]; ring
  have hcross₂ : (Polynomial.C (2 * d) * u) * p * Q +
      (Polynomial.C (2 * d) * u) * P * q =
        Polynomial.C (2 * d) * (u * J) := by
    calc
      _ = Polynomial.C (2 * d) * u * (p * Q + P * q) := by ring
      _ = _ := by rw [hcubic]; ring
  have hphase₀ : Polynomial.C C * ell₀ + K * Q * x₀ +
      K * P * x₁ + K * p * q =
        D * a₀ + Polynomial.C eta₁ * K + Polynomial.C C * ell₁ := by
    linear_combination hraw₀ - ell₀ * hfixed
  have hphase₁ : Polynomial.C C * ell₁ + K * P * x₁ +
      K * Q * x₂ + K * p * q + Polynomial.C d * (u * J) =
        D * a₁ + Polynomial.C eta₂ * K + Polynomial.C C * ell₂ := by
    rw [← hcross₁]
    linear_combination hraw₁ - ell₁ * hfixed
  have hphase₂ : Polynomial.C C * ell₂ + K * Q * x₂ +
      K * P * x₃ + K * p * q + Polynomial.C (2 * d) * (u * J) =
        D * a₂ + Polynomial.C eta₃ * K + Polynomial.C C * ell₃ := by
    rw [← hcross₂]
    linear_combination hraw₂ - ell₂ * hfixed
  have hresponse :=
    sixNode_threePhase_halfJet_curvatureIncrement_eval_first_unscaled
    (by simpa [P] using (sixNodeCanonicalCubic_isMonicOfDegree lam w))
    (by simpa [Q] using
      (sixNodeCanonicalCubic_isMonicOfDegree lam (threeStepWeightMap lam w)))
    (by simpa [P] using hPrho) (by simpa [Q] using hQrho)
    rfl (by simpa [P, Q, D, C] using hfixed)
    (sixNodeAffineHalfSecondJet_natDegree_le_one (U 0))
    (sixNodeAffineHalfSecondJet_natDegree_le_one (U 1))
    (sixNodeAffineHalfSecondJet_natDegree_le_one (U 2))
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one (L 0))
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one (L 1))
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one (L 2))
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one (L 3))
    (by simpa [K, u, J, hKroots] using hphase₀)
    (by simpa [K, u, J, hKroots] using hphase₁)
    (by simpa [K, u, J, hKroots] using hphase₂)
  simpa [a₂, a₀, U, W, W₀, P, Q, D, C,
    sixNodeCanonicalWeightOrbit, threeStepWeightReturn] using hresponse

/-- Clean-sheet wrapper for the tangent-level collision-safe curvature
identity. -/
theorem sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_first_of_nonnegativeFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hPrho : (sixNodeCanonicalCubic lam w).eval rho ≠ 0)
    (hQrho : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval rho ≠ 0) :
    let E :=
      sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hsum hfixed hcoprime
    let z : SixNodeProbabilityTangent :=
      E.symm (sixNodePureNormalCoordinateDirection
        (Polynomial.X - Polynomial.C rho))
    let W₀ := sixNodeAffineWeightLine w z.1
    let U₀ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam (W₀ s)
    let U₂ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam
        (threeStepWeightReturn lam (W₀ s))
    (sixNodeAffineHalfSecondJet U₂ -
        sixNodeAffineHalfSecondJet U₀).eval rho =
      sixNodeFirstRootCurvature
        (sixNodeCanonicalCubic lam w)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
        (sixNodeNodalPolynomial lam)
        (threeStepWeightEnergy lam w) rho sigma := by
  dsimp only
  let E :=
    sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
      hlam hdet hHpos.ne' hdetNext hJpos.ne' hsum hfixed hcoprime
  let z : SixNodeProbabilityTangent :=
    E.symm (sixNodePureNormalCoordinateDirection
      (Polynomial.X - Polynomial.C rho))
  apply
    sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_first_of_tangent
      hlam hw hsum hdet hHpos hdetNext hJpos hfixed hKroots hPrho hQrho z
  · change E z = sixNodePureNormalCoordinateDirection
        (Polynomial.X - Polynomial.C rho)
    exact E.apply_symm_apply
      (sixNodePureNormalCoordinateDirection
        (Polynomial.X - Polynomial.C rho))
  · intro i hi
    simpa [z, E] using
      sixNode_regularPureNormalTangent_apply_eq_zero_of_weight_eq_zero
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hsum hfixed hcoprime
          (Polynomial.X - Polynomial.C rho) hi

/-- The endpoint-safe nonnegative fixed-sheet curvature identity at the
second recovered root. Unlike the one-zero specialization below,
this remains available when the complementary recovered root is itself
nodal (the tied/deleted-face endpoint). -/
theorem sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_second_of_nonnegativeFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hPsigma : (sixNodeCanonicalCubic lam w).eval sigma ≠ 0)
    (hQsigma : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval sigma ≠ 0) :
    let E :=
      sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hsum hfixed hcoprime
    let z : SixNodeProbabilityTangent :=
      E.symm (sixNodePureNormalCoordinateDirection
        (Polynomial.X - Polynomial.C sigma))
    let W₀ := sixNodeAffineWeightLine w z.1
    let U₀ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam (W₀ s)
    let U₂ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam
        (threeStepWeightReturn lam (W₀ s))
    (sixNodeAffineHalfSecondJet U₂ -
        sixNodeAffineHalfSecondJet U₀).eval sigma =
      sixNodeSecondRootCurvature
        (sixNodeCanonicalCubic lam w)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
        (sixNodeNodalPolynomial lam)
        (threeStepWeightEnergy lam w) rho sigma := by
  dsimp only
  have hKswap : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C sigma) *
        (Polynomial.X - Polynomial.C rho) := by
    rw [hKroots]
    ring
  have h :=
    sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_first_of_nonnegativeFixedSheet
      (lam := lam) (w := w) hlam hw hsum hdet hHpos hdetNext hJpos
        hfixed hcoprime hKswap hPsigma hQsigma
  simpa [sixNodeFirstRootCurvature, sixNodeSecondRootCurvature] using h

/-- One-zero specialization of the endpoint-safe nonnegative fixed-sheet
curvature identity. -/
theorem sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_first
    {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hwzero : w alpha = 0)
    (hwpos : ∀ i, i ≠ alpha → 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hPrho : (sixNodeCanonicalCubic lam w).eval rho ≠ 0)
    (hQrho : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval rho ≠ 0)
    (_hDsigma : (sixNodeNodalPolynomial lam).eval sigma ≠ 0) :
    let E :=
      sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hsum hfixed hcoprime
    let z : SixNodeProbabilityTangent :=
      E.symm (sixNodePureNormalCoordinateDirection
        (Polynomial.X - Polynomial.C rho))
    let W₀ := sixNodeAffineWeightLine w z.1
    let U₀ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam (W₀ s)
    let U₂ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam
        (threeStepWeightReturn lam (W₀ s))
    (sixNodeAffineHalfSecondJet U₂ -
        sixNodeAffineHalfSecondJet U₀).eval rho =
      sixNodeFirstRootCurvature
        (sixNodeCanonicalCubic lam w)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
        (sixNodeNodalPolynomial lam)
        (threeStepWeightEnergy lam w) rho sigma := by
  refine
    sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_first_of_nonnegativeFixedSheet
      hlam ?_ hsum hdet hHpos hdetNext hJpos hfixed hcoprime
        hKroots hPrho hQrho
  · intro i
    by_cases hi : i = alpha
    · simpa [hi, hwzero]
    · exact (hwpos i hi).le

/-- The same virtual-face curvature identity at the second recovered root. -/
theorem sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_second
    {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hwzero : w alpha = 0)
    (hwpos : ∀ i, i ≠ alpha → 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hPsigma : (sixNodeCanonicalCubic lam w).eval sigma ≠ 0)
    (hQsigma : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval sigma ≠ 0)
    (hDrho : (sixNodeNodalPolynomial lam).eval rho ≠ 0) :
    let E :=
      sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hsum hfixed hcoprime
    let z : SixNodeProbabilityTangent :=
      E.symm (sixNodePureNormalCoordinateDirection
        (Polynomial.X - Polynomial.C sigma))
    let W₀ := sixNodeAffineWeightLine w z.1
    let U₀ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam (W₀ s)
    let U₂ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam
        (threeStepWeightReturn lam (W₀ s))
    (sixNodeAffineHalfSecondJet U₂ -
        sixNodeAffineHalfSecondJet U₀).eval sigma =
      sixNodeSecondRootCurvature
        (sixNodeCanonicalCubic lam w)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
        (sixNodeNodalPolynomial lam)
        (threeStepWeightEnergy lam w) rho sigma := by
  dsimp only
  have hKswap : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C sigma) *
        (Polynomial.X - Polynomial.C rho) := by
    rw [hKroots]
    ring
  have h := sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_first
    (lam := lam) (w := w) (alpha := alpha)
    hlam hwzero hwpos hsum hdet hHpos hdetNext hJpos hfixed hcoprime
      hKswap hPsigma hQsigma hDrho
  simpa [sixNodeFirstRootCurvature, sixNodeSecondRootCurvature] using h

/-- On the separated-root sign chart, the first-root pure-normal return
increment has strictly positive half-second value. -/
theorem sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_first_pos
    {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hwzero : w alpha = 0)
    (hwpos : ∀ i, i ≠ alpha → 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hPrho : 0 < (sixNodeCanonicalCubic lam w).eval rho)
    (hQrho : 0 < (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval rho)
    (hPsigma : (sixNodeCanonicalCubic lam w).eval sigma < 0)
    (hQsigma : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval sigma < 0)
    (hDsigma : 0 < (sixNodeNodalPolynomial lam).eval sigma) :
    let E :=
      sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hsum hfixed hcoprime
    let z : SixNodeProbabilityTangent :=
      E.symm (sixNodePureNormalCoordinateDirection
        (Polynomial.X - Polynomial.C rho))
    let W₀ := sixNodeAffineWeightLine w z.1
    let U₀ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam (W₀ s)
    let U₂ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam
        (threeStepWeightReturn lam (W₀ s))
    0 < (sixNodeAffineHalfSecondJet U₂ -
        sixNodeAffineHalfSecondJet U₀).eval rho := by
  dsimp only
  rw [sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_first
    (lam := lam) (w := w) (alpha := alpha)
    hlam hwzero hwpos hsum hdet hHpos hdetNext hJpos hfixed hcoprime
      hKroots hPrho.ne' hQrho.ne' hDsigma.ne']
  exact sixNodeFirstRootCurvature_pos hHpos hDsigma
    hPrho hQrho hPsigma hQsigma

/-- On the same sign chart, the reflected second-root pure-normal return
increment has strictly positive half-second value. -/
theorem sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_second_pos
    {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hwzero : w alpha = 0)
    (hwpos : ∀ i, i ≠ alpha → 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hPrho : 0 < (sixNodeCanonicalCubic lam w).eval rho)
    (hQrho : 0 < (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval rho)
    (hPsigma : (sixNodeCanonicalCubic lam w).eval sigma < 0)
    (hQsigma : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval sigma < 0)
    (hDrho : 0 < (sixNodeNodalPolynomial lam).eval rho) :
    let E :=
      sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hsum hfixed hcoprime
    let z : SixNodeProbabilityTangent :=
      E.symm (sixNodePureNormalCoordinateDirection
        (Polynomial.X - Polynomial.C sigma))
    let W₀ := sixNodeAffineWeightLine w z.1
    let U₀ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam (W₀ s)
    let U₂ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam
        (threeStepWeightReturn lam (W₀ s))
    0 < (sixNodeAffineHalfSecondJet U₂ -
        sixNodeAffineHalfSecondJet U₀).eval sigma := by
  dsimp only
  rw [sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_second
    (lam := lam) (w := w) (alpha := alpha)
    hlam hwzero hwpos hsum hdet hHpos hdetNext hJpos hfixed hcoprime
      hKroots hPsigma.ne hQsigma.ne hDrho.ne']
  exact sixNodeSecondRootCurvature_pos hHpos hDrho
    hPrho hQrho hPsigma hQsigma

/-! ## Joint smooth continuation of the actual transverse coordinate -/

/-- The returned continued transverse coordinate, viewed jointly in the
moving five-node core and all finite external squared masses. -/
def fiveNodeExternalReturnedContinuedTransverseQJoint
    {κ : Type*} [Fintype κ]
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (C0 alpha : ℝ)
    (p : FiveNodeExternalReturnPoint κ) : ℝ :=
  fiveNodeContinuedTransverseQ lam alpha
    (fiveNodeExternalReturnedCoreRescaledJoint lam eta C0 p)

/-- The additional regularity clauses needed by the continued transverse
coordinate after the external return.  In contrast with a factor chart,
these are only moment determinants, an energy denominator, and the fixed
missing-root gap; no resultant occurs. -/
def FiveNodeExternalReturnedTransverseJointRegular
    {κ : Type*} [Fintype κ]
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (C0 alpha : ℝ)
    (p : FiveNodeExternalReturnPoint κ) : Prop :=
  let v := fiveNodeExternalReturnedCoreRescaledJoint lam eta C0 p
  FiveNodeExternalReturnedJointRegular lam eta C0 p ∧
    threeStepWeightEnergy lam v ≠ 0 ∧
    (finiteMomentGram 3 lam (threeStepWeightMap lam v)).det ≠ 0 ∧
    alpha ≠ fiveNodeCurrentRecoveryPivot lam v

/-- A lower coefficient of the canonical monic cubic is smooth on the
moment-regular locus. -/
theorem contDiffAt_threeStepWeightPolynomial_coeff
    {κ : Type*} [Fintype κ]
    (lam : κ → ℝ) {w : κ → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (j : Fin 3) :
    ContDiffAt ℝ ⊤
      (fun v : κ → ℝ ↦
        (threeStepWeightPolynomial lam v).coeff (j : ℕ)) w := by
  have ha : ContDiffAt ℝ ⊤
      (fun v : κ → ℝ ↦ generalMonicCoefficients 3 lam v) w :=
    contDiffAt_generalMonicCoefficients_three lam hdet
  have haj (k : Fin 3) : ContDiffAt ℝ ⊤
      (fun v : κ → ℝ ↦ generalMonicCoefficients 3 lam v k) w :=
    (contDiffAt_apply ℝ (fun _ ↦ ℝ) k _).comp w ha
  fin_cases j
  · simpa [threeStepWeightPolynomial, threeStepLimitPolynomial] using haj (0 : Fin 3)
  · simpa [threeStepWeightPolynomial, threeStepLimitPolynomial] using haj (1 : Fin 3)
  · simpa [threeStepWeightPolynomial, threeStepLimitPolynomial] using haj (2 : Fin 3)

/-- The ordinary-power continuation of `U(alpha)` is smooth wherever the
two successive five-node moment systems are regular.  The proof uses only
the top two coefficients of the cubic product, so it is unchanged at a
common-factor collision. -/
theorem contDiffAt_fiveNodeContinuedFactorNormalAtMissingRoot
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (alpha : ℝ)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0) :
    ContDiffAt ℝ ⊤
      (fiveNodeContinuedFactorNormalAtMissingRoot lam alpha) w := by
  let T : (Fin 5 → ℝ) → Fin 5 → ℝ := threeStepWeightMap lam
  let P : (Fin 5 → ℝ) → ℝ[X] := threeStepWeightPolynomial lam
  let Q : (Fin 5 → ℝ) → ℝ[X] := fun v ↦
    threeStepWeightPolynomial lam (T v)
  let D := fiveNodeCompletedNodalPolynomial lam alpha
  let pivot : (Fin 5 → ℝ) → ℝ := fiveNodeCurrentRecoveryPivot lam
  let explicit : (Fin 5 → ℝ) → ℝ := fun v ↦
    ((P v).coeff 1 + (P v).coeff 2 * (Q v).coeff 2 +
          (Q v).coeff 1 - D.coeff 4) +
      (-pivot v - D.coeff 5) *
        ((P v).coeff 2 + (Q v).coeff 2 - D.coeff 5)
  have hT : ContDiffAt ℝ ⊤ T w := by
    simpa [T] using contDiffAt_threeStepWeightMap lam hdet henergy
  have hP (j : Fin 3) : ContDiffAt ℝ ⊤
      (fun v ↦ (P v).coeff (j : ℕ)) w := by
    simpa [P] using contDiffAt_threeStepWeightPolynomial_coeff lam hdet j
  have hQ (j : Fin 3) : ContDiffAt ℝ ⊤
      (fun v ↦ (Q v).coeff (j : ℕ)) w := by
    have houter :=
      contDiffAt_threeStepWeightPolynomial_coeff lam hdetNext j
    simpa [Q, T, Function.comp_def] using houter.comp w hT
  have hpivot : ContDiffAt ℝ ⊤ pivot w := by
    simpa [pivot] using
      contDiffAt_fiveNodeCurrentRecoveryPivot hlam hdet henergy
  have hexplicit : ContDiffAt ℝ ⊤ explicit w := by
    dsimp only [explicit]
    have hfirst : ContDiffAt ℝ ⊤
        (fun v ↦ (P v).coeff 1 + (P v).coeff 2 * (Q v).coeff 2 +
          (Q v).coeff 1 - D.coeff 4) w :=
      (((hP (1 : Fin 3)).add
        ((hP (2 : Fin 3)).mul (hQ (2 : Fin 3)))).add
        (hQ (1 : Fin 3))).sub contDiffAt_const
    have hleft : ContDiffAt ℝ ⊤
        (fun v ↦ -pivot v - D.coeff 5) w :=
      hpivot.neg.sub contDiffAt_const
    have hright : ContDiffAt ℝ ⊤
        (fun v ↦ (P v).coeff 2 + (Q v).coeff 2 - D.coeff 5) w :=
      ((hP (2 : Fin 3)).add (hQ (2 : Fin 3))).sub contDiffAt_const
    exact hfirst.add (hleft.mul hright)
  have heq :
      fiveNodeContinuedFactorNormalAtMissingRoot lam alpha = explicit := by
    funext v
    let Pv := P v
    let Qv := Q v
    have hPv : Pv.IsMonicOfDegree 3 := by
      simpa [Pv, P] using threeStepWeightPolynomial_isMonicOfDegree lam v
    have hQv : Qv.IsMonicOfDegree 3 := by
      simpa [Qv, Q, T] using
        threeStepWeightPolynomial_isMonicOfDegree lam (T v)
    dsimp only [fiveNodeContinuedFactorNormalAtMissingRoot,
      fiveNodeVirtualCubicProductDefect]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub,
      monicCubic_mul_monicCubic_coeff_four hPv hQv,
      fiveNode_monicCubic_mul_monicCubic_coeff_five hPv hQv]
  rw [heq]
  exact hexplicit

/-- Collision-safe smoothness of the continued adapted coordinate on one
fixed pivot side.  Local constancy of `sign (alpha-theta)` is the only
extra step beyond the ordinary-power normal. -/
theorem contDiffAt_fiveNodeContinuedTransverseQ
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {alpha : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot lam w) :
    ContDiffAt ℝ ⊤ (fiveNodeContinuedTransverseQ lam alpha) w := by
  let U := fiveNodeContinuedFactorNormalAtMissingRoot lam alpha
  let g : (Fin 5 → ℝ) → ℝ := fun v ↦
    alpha - fiveNodeCurrentRecoveryPivot lam v
  have hU : ContDiffAt ℝ ⊤ U w := by
    simpa [U] using
      contDiffAt_fiveNodeContinuedFactorNormalAtMissingRoot
        hlam alpha hdet henergy hdetNext
  have hg : ContDiffAt ℝ ⊤ g w := by
    exact contDiffAt_const.sub
      (contDiffAt_fiveNodeCurrentRecoveryPivot hlam hdet henergy)
  have hgw : g w ≠ 0 := sub_ne_zero.mpr hgap
  let explicit : (Fin 5 → ℝ) → ℝ := fun v ↦
    Real.sign (g w) * (-U v / g v)
  have hexplicit : ContDiffAt ℝ ⊤ explicit w := by
    dsimp only [explicit]
    exact contDiffAt_const.mul (hU.neg.div hg hgw)
  have hsign : ∀ᶠ v in nhds w, Real.sign (g v) = Real.sign (g w) := by
    rcases lt_or_gt_of_ne hgw with hneg | hpos
    · have hevent : ∀ᶠ v in nhds w, g v < 0 :=
        hg.continuousAt.tendsto.eventually (eventually_lt_nhds hneg)
      filter_upwards [hevent] with v hv
      rw [Real.sign_of_neg hv, Real.sign_of_neg hneg]
    · have hevent : ∀ᶠ v in nhds w, 0 < g v :=
        hg.continuousAt.tendsto.eventually (eventually_gt_nhds hpos)
      filter_upwards [hevent] with v hv
      rw [Real.sign_of_pos hv, Real.sign_of_pos hpos]
  have heq : fiveNodeContinuedTransverseQ lam alpha =ᶠ[nhds w]
      explicit := by
    filter_upwards [hsign] with v hv
    unfold fiveNodeContinuedTransverseQ fiveNodeContinuedTransverseE
    rw [hv]
  exact hexplicit.congr_of_eventuallyEq heq

/-- Joint smoothness of the actual returned continued transverse
coordinate, including missing-root/node and cubic-factor collisions. -/
theorem contDiffAt_fiveNodeExternalReturnedContinuedTransverseQJoint
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (eta : κ → ℝ) (C0 alpha : ℝ)
    {p : FiveNodeExternalReturnPoint κ}
    (hregular : FiveNodeExternalReturnedTransverseJointRegular
      lam eta C0 alpha p) :
    ContDiffAt ℝ ⊤
      (fiveNodeExternalReturnedContinuedTransverseQJoint
        lam eta C0 alpha) p := by
  let v := fiveNodeExternalReturnedCoreRescaledJoint lam eta C0 p
  have hcore : ContDiffAt ℝ ⊤
      (fiveNodeExternalReturnedCoreRescaledJoint lam eta C0) p :=
    contDiffAt_fiveNodeExternalReturnedCoreRescaledJoint
      lam eta C0 hregular.1
  have houter : ContDiffAt ℝ ⊤
      (fiveNodeContinuedTransverseQ lam alpha) v :=
    contDiffAt_fiveNodeContinuedTransverseQ hlam
      hregular.1.2.2.1 hregular.2.1 hregular.2.2.1 hregular.2.2.2
  exact houter.comp p hcore

/-- Fixed-core smoothness of the returned continued transverse coordinate,
obtained by restricting the joint map to the external-mass slice. -/
theorem contDiffAt_fiveNodeExternalReturnedContinuedTransverseQ_of_jointRegular
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (eta : κ → ℝ) (w : Fin 5 → ℝ) (C0 alpha : ℝ) {E : κ → ℝ}
    (hregular : FiveNodeExternalReturnedTransverseJointRegular
      lam eta C0 alpha (w, E)) :
    ContDiffAt ℝ ⊤
      (fun Z ↦ fiveNodeContinuedTransverseQ lam alpha
        (fiveNodeExternalReturnedCoreRescaled lam eta w C0 Z)) E := by
  let inclusion : (κ → ℝ) → FiveNodeExternalReturnPoint κ :=
    fun Z ↦ (w, Z)
  have hinclusion : ContDiffAt ℝ ⊤ inclusion E := by fun_prop
  change ContDiffAt ℝ ⊤
    (fiveNodeExternalReturnedContinuedTransverseQJoint
      lam eta C0 alpha ∘ inclusion) E
  exact (contDiffAt_fiveNodeExternalReturnedContinuedTransverseQJoint
    hlam eta C0 alpha hregular).comp E hinclusion

/-- Every joint external partial of the returned continued transverse
coordinate is continuous on a common regular set. -/
theorem continuousOn_fiveNodeExternalReturnedContinuedTransverseQJoint_fderiv_apply
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (eta : κ → ℝ) (C0 alpha : ℝ)
    {U : Set (FiveNodeExternalReturnPoint κ)}
    (hregular : ∀ p ∈ U,
      FiveNodeExternalReturnedTransverseJointRegular
        lam eta C0 alpha p) (k : κ) :
    ContinuousOn
      (fun p ↦
        (fderiv ℝ
          (fiveNodeExternalReturnedContinuedTransverseQJoint
            lam eta C0 alpha) p) (fiveNodeExternalJointDirection k)) U := by
  intro p hp
  have hC :=
    contDiffAt_fiveNodeExternalReturnedContinuedTransverseQJoint
      hlam eta C0 alpha (hregular p hp)
  exact (hC.continuousAt_fderiv (by simp)).clm_apply
    (by fun_prop : ContinuousAt
      (fun _ : FiveNodeExternalReturnPoint κ ↦
        fiveNodeExternalJointDirection k) p)
    |>.continuousWithinAt

/-- The collision-safe transverse joint regularity locus is open. -/
theorem isOpen_fiveNodeExternalReturnedTransverseJointRegular
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (eta : κ → ℝ) (C0 alpha : ℝ) :
    IsOpen {p : FiveNodeExternalReturnPoint κ |
      FiveNodeExternalReturnedTransverseJointRegular
        lam eta C0 alpha p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let v : FiveNodeExternalReturnPoint κ → Fin 5 → ℝ :=
    fiveNodeExternalReturnedCoreRescaledJoint lam eta C0
  have hbase : ∀ᶠ q in nhds p,
      FiveNodeExternalReturnedJointRegular lam eta C0 q :=
    (isOpen_fiveNodeExternalReturnedJointRegular lam eta C0).mem_nhds hp.1
  have hv : ContDiffAt ℝ ⊤ v p := by
    simpa only [v] using
      contDiffAt_fiveNodeExternalReturnedCoreRescaledJoint
        lam eta C0 hp.1
  have henergyC : ContDiffAt ℝ ⊤
      (fun q ↦ threeStepWeightEnergy lam (v q)) p := by
    have houter := contDiffAt_threeStepWeightEnergy
      (lam := lam) (w := v p) hp.1.2.2.1
    change ContDiffAt ℝ ⊤
      ((fun z ↦ threeStepWeightEnergy lam z) ∘ v) p
    exact houter.comp p hv
  have henergy : ∀ᶠ q in nhds p,
      threeStepWeightEnergy lam (v q) ≠ 0 :=
    henergyC.continuousAt.eventually_ne hp.2.1
  have hmap : ContDiffAt ℝ ⊤
      (fun q ↦ threeStepWeightMap lam (v q)) p := by
    have houter := contDiffAt_threeStepWeightMap
      (lam := lam) (w := v p) hp.1.2.2.1 hp.2.1
    change ContDiffAt ℝ ⊤
      ((fun z ↦ threeStepWeightMap lam z) ∘ v) p
    exact houter.comp p hv
  have hdetMapC : ContinuousAt
      (fun q ↦ (finiteMomentGram 3 lam
        (threeStepWeightMap lam (v q))).det) p :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.comp
      hmap.continuousAt
  have hdetMap : ∀ᶠ q in nhds p,
      (finiteMomentGram 3 lam
        (threeStepWeightMap lam (v q))).det ≠ 0 :=
    hdetMapC.eventually_ne hp.2.2.1
  have hpivot : ContDiffAt ℝ ⊤
      (fun q ↦ fiveNodeCurrentRecoveryPivot lam (v q)) p := by
    have houter := contDiffAt_fiveNodeCurrentRecoveryPivot
      (w := v p) hlam hp.1.2.2.1 hp.2.1
    change ContDiffAt ℝ ⊤
      (fiveNodeCurrentRecoveryPivot lam ∘ v) p
    exact houter.comp p hv
  have hgapC : ContinuousAt
      (fun q ↦ alpha - fiveNodeCurrentRecoveryPivot lam (v q)) p :=
    (contDiffAt_const.sub hpivot).continuousAt
  have hgap : ∀ᶠ q in nhds p,
      alpha ≠ fiveNodeCurrentRecoveryPivot lam (v q) := by
    have hne : alpha - fiveNodeCurrentRecoveryPivot lam (v p) ≠ 0 :=
      sub_ne_zero.mpr hp.2.2.2
    exact (hgapC.eventually_ne hne).mono fun q hq ↦
      sub_ne_zero.mp hq
  change ∀ᶠ q in nhds p,
    FiveNodeExternalReturnedTransverseJointRegular
      lam eta C0 alpha q
  filter_upwards [hbase, henergy, hdetMap, hgap] with q hq hH hD hg
  simpa only [FiveNodeExternalReturnedTransverseJointRegular, v] using
    And.intro hq (And.intro hH (And.intro hD hg))

/-- Compact quantitative continuation of strict negative transverse
external partials.  It supplies exactly the selected negative margin and
the all-coordinate upper bound used by the finite barrier. -/
theorem IsCompact.exists_cthickening_fiveNodeTransverseQ_joint_derivative_bounds
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (eta : κ → ℝ) (C0 alpha : ℝ)
    {selected : Finset κ}
    {K U : Set (FiveNodeExternalReturnPoint κ)}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hselected : selected.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hregular : ∀ p ∈ U,
      FiveNodeExternalReturnedTransverseJointRegular
        lam eta C0 alpha p)
    (hneg : ∀ p ∈ K, ∀ k ∈ selected,
      (fderiv ℝ
        (fiveNodeExternalReturnedContinuedTransverseQJoint
          lam eta C0 alpha) p) (fiveNodeExternalJointDirection k) < 0) :
    ∃ delta k0 L : ℝ,
      0 < delta ∧ 0 < k0 ∧ 0 ≤ L ∧
      Metric.cthickening delta K ⊆ U ∧
      (∀ p ∈ Metric.cthickening delta K, ∀ k ∈ selected,
        (fderiv ℝ
          (fiveNodeExternalReturnedContinuedTransverseQJoint
            lam eta C0 alpha) p) (fiveNodeExternalJointDirection k) ≤
              -k0) ∧
      (∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
        (fderiv ℝ
          (fiveNodeExternalReturnedContinuedTransverseQJoint
            lam eta C0 alpha) p) (fiveNodeExternalJointDirection k) ≤ L) := by
  let F := fiveNodeExternalReturnedContinuedTransverseQJoint
    lam eta C0 alpha
  let g : κ → FiveNodeExternalReturnPoint κ → ℝ := fun k p ↦
    -((fderiv ℝ F p) (fiveNodeExternalJointDirection k))
  have hgU : ∀ k, ContinuousOn (g k) U := by
    intro k
    exact
      (continuousOn_fiveNodeExternalReturnedContinuedTransverseQJoint_fderiv_apply
        hlam eta C0 alpha hregular k).neg
  obtain ⟨delta0, hdelta0, htubeU, htubePos⟩ :=
    IsCompact.exists_thickening_subset_forall_pos_of_continuousOn_open
      (ι := {k // k ∈ selected}) hK hU hKU
      (fun k ↦ hgU k.1)
      (fun p hp k ↦ by
        dsimp only [g]
        exact neg_pos.mpr (hneg p hp k.1 k.2))
  let delta := delta0 / 2
  let Cset : Set (FiveNodeExternalReturnPoint κ) :=
    Metric.cthickening delta K
  have hdelta : 0 < delta := by
    dsimp only [delta]
    linarith
  have hdeltaLt : delta < delta0 := by
    dsimp only [delta]
    linarith
  have hCU : Cset ⊆ U :=
    (Metric.cthickening_subset_thickening'
      hdelta0 hdeltaLt K).trans htubeU
  have hCcompact : IsCompact Cset := hK.cthickening
  have hCne : Cset.Nonempty := by
    obtain ⟨p, hp⟩ := hKne
    exact ⟨p, Metric.self_subset_cthickening K hp⟩
  have hgC : ∀ k, ContinuousOn (g k) Cset := fun k ↦
    (hgU k).mono hCU
  have hCpos : ∀ p ∈ Cset, ∀ k ∈ selected, 0 < g k p := by
    intro p hp k hk
    exact htubePos p
      (Metric.cthickening_subset_thickening'
        hdelta0 hdeltaLt K hp) ⟨k, hk⟩
  have hselectedMin (k : {k // k ∈ selected}) :
      ∃ p ∈ Cset, IsMinOn (g k.1) Cset p :=
    hCcompact.exists_isMinOn hCne (hgC k.1)
  choose selectedPoint hselectedPoint hselectedIsMin using hselectedMin
  let m : {k // k ∈ selected} → ℝ := fun k ↦
    g k.1 (selectedPoint k)
  have hmpos (k : {k // k ∈ selected}) : 0 < m k :=
    hCpos (selectedPoint k) (hselectedPoint k) k.1 k.2
  have hmLower (k : {k // k ∈ selected})
      (p : FiveNodeExternalReturnPoint κ) (hp : p ∈ Cset) :
      m k ≤ g k.1 p :=
    hselectedIsMin k hp
  let k0 : ℝ := (∑ k : {k // k ∈ selected}, (m k)⁻¹)⁻¹
  have hsubtypeNonempty :
      (Finset.univ : Finset {k // k ∈ selected}).Nonempty := by
    obtain ⟨k, hk⟩ := hselected
    exact ⟨⟨k, hk⟩, Finset.mem_univ _⟩
  have hsumInvPos : 0 <
      ∑ k : {k // k ∈ selected}, (m k)⁻¹ :=
    Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hmpos k))
      hsubtypeNonempty
  have hk0pos : 0 < k0 := inv_pos.mpr hsumInvPos
  have hk0le (k : {k // k ∈ selected}) : k0 ≤ m k := by
    have hterm : (m k)⁻¹ ≤
        ∑ j : {j // j ∈ selected}, (m j)⁻¹ :=
      Finset.single_le_sum (fun j _ ↦ (inv_pos.mpr (hmpos j)).le)
        (Finset.mem_univ k)
    exact inv_le_of_inv_le₀ (hmpos k) hterm
  have hallMin (k : κ) : ∃ p ∈ Cset, IsMinOn (g k) Cset p :=
    hCcompact.exists_isMinOn hCne (hgC k)
  choose allPoint hallPoint hallIsMin using hallMin
  let ell : κ → ℝ := fun k ↦ g k (allPoint k)
  have hellLower (k : κ) (p : FiveNodeExternalReturnPoint κ)
      (hp : p ∈ Cset) : ell k ≤ g k p :=
    hallIsMin k hp
  let L : ℝ := ∑ k, |ell k|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hminusL (k : κ) : -L ≤ ell k := by
    have habs : |ell k| ≤ L :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (ell j))
        (Finset.mem_univ k)
    exact (neg_le_neg habs).trans (neg_abs_le (ell k))
  refine ⟨delta, k0, L, hdelta, hk0pos, hL, hCU, ?_, ?_⟩
  · intro p hp k hk
    have hs := (hk0le ⟨k, hk⟩).trans
      (hmLower ⟨k, hk⟩ p hp)
    dsimp only [g, F] at hs
    linarith
  · intro p hp k
    have hs := (hminusL k).trans (hellLower k p hp)
    dsimp only [g, F] at hs
    linarith

/-- A joint external partial agrees with the corresponding partial of the
fixed-core external-mass slice. -/
theorem fderiv_fiveNodeExternalReturnedContinuedTransverseQJoint_apply_external_eq_fixed
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (eta : κ → ℝ) (C0 alpha : ℝ)
    (w : Fin 5 → ℝ) (E : κ → ℝ)
    (hregular : FiveNodeExternalReturnedTransverseJointRegular
      lam eta C0 alpha (w, E)) (k : κ) :
    (fderiv ℝ
      (fiveNodeExternalReturnedContinuedTransverseQJoint
        lam eta C0 alpha) (w, E)) (fiveNodeExternalJointDirection k) =
      (fderiv ℝ
        (fun Z ↦ fiveNodeContinuedTransverseQ lam alpha
          (fiveNodeExternalReturnedCoreRescaled lam eta w C0 Z)) E)
          (Pi.single k 1) := by
  let embed : (κ → ℝ) → FiveNodeExternalReturnPoint κ :=
    fun Z ↦ (w, id Z)
  have hembed : HasFDerivAt embed fiveNodeExternalJointInclusion E := by
    simpa only [embed, fiveNodeExternalJointInclusion] using
      ((hasFDerivAt_const (x := E) w).prodMk (hasFDerivAt_id E))
  have hjoint : DifferentiableAt ℝ
      (fiveNodeExternalReturnedContinuedTransverseQJoint
        lam eta C0 alpha) (w, E) :=
    (contDiffAt_fiveNodeExternalReturnedContinuedTransverseQJoint
      hlam eta C0 alpha hregular).differentiableAt (by simp)
  have hchain : HasFDerivAt
      (fiveNodeExternalReturnedContinuedTransverseQJoint
        lam eta C0 alpha ∘ embed)
      ((fderiv ℝ
        (fiveNodeExternalReturnedContinuedTransverseQJoint
          lam eta C0 alpha) (w, E)).comp
            fiveNodeExternalJointInclusion) E :=
    hjoint.hasFDerivAt.comp E hembed
  have hfixed : DifferentiableAt ℝ
      (fun Z ↦ fiveNodeContinuedTransverseQ lam alpha
        (fiveNodeExternalReturnedCoreRescaled lam eta w C0 Z)) E :=
    (contDiffAt_fiveNodeExternalReturnedContinuedTransverseQ_of_jointRegular
      hlam eta w C0 alpha hregular).differentiableAt (by simp)
  have heq :
      (fun Z ↦ fiveNodeContinuedTransverseQ lam alpha
        (fiveNodeExternalReturnedCoreRescaled lam eta w C0 Z)) =
        fiveNodeExternalReturnedContinuedTransverseQJoint
          lam eta C0 alpha ∘ embed := by
    rfl
  have hchainFixed : HasFDerivAt
      (fun Z ↦ fiveNodeContinuedTransverseQ lam alpha
        (fiveNodeExternalReturnedCoreRescaled lam eta w C0 Z))
      ((fderiv ℝ
        (fiveNodeExternalReturnedContinuedTransverseQJoint
          lam eta C0 alpha) (w, E)).comp
            fiveNodeExternalJointInclusion) E := by
    rw [heq]
    exact hchain
  have hlinear := hchainFixed.unique hfixed.hasFDerivAt
  have happ := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦
    L (Pi.single k 1)) hlinear
  simpa only [ContinuousLinearMap.comp_apply,
    fiveNodeExternalJointDirection] using happ

/-- At a positive exact fixed pair and zero external mass, the joint
external partial is exactly the signed response coefficient. -/
theorem fderiv_fiveNodeExternalReturnedContinuedTransverseQJoint_zero_apply_external
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam w : Fin 5 → ℝ} (eta : κ → ℝ) (C0 alpha theta : ℝ) (k : κ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hC0 : 0 < C0)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (eta k) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0)
    (hfactor :
      threeStepWeightPolynomial lam w *
          threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha))
    (htheta : fiveNodeCurrentRecoveryPivot lam w = theta)
    (halphaTheta : alpha ≠ theta)
    (hregularZero : FiveNodeExternalReturnedTransverseJointRegular
      lam eta C0 alpha (w, 0)) :
    (fderiv ℝ
      (fiveNodeExternalReturnedContinuedTransverseQJoint
        lam eta C0 alpha) (w, 0)) (fiveNodeExternalJointDirection k) =
      fiveNodeTransverseExternalCoefficient theta alpha
        (fiveNodeExternalCompletionResponse lam eta w C0 theta k) := by
  let F := fiveNodeExternalReturnedContinuedTransverseQJoint
    lam eta C0 alpha
  have hF : DifferentiableAt ℝ F (w, 0) :=
    (contDiffAt_fiveNodeExternalReturnedContinuedTransverseQJoint
      hlam eta C0 alpha hregularZero).differentiableAt (by simp)
  let line : ℝ → FiveNodeExternalReturnPoint κ := fun s ↦
    (w, fiveNodeExternalSingleMass k s)
  have hline : HasDerivAt line (fiveNodeExternalJointDirection k) 0 := by
    change HasDerivAt line (0, Pi.single k 1) 0
    have hleft : HasDerivAt (fun _ : ℝ ↦ w) 0 0 :=
      hasDerivAt_const (x := (0 : ℝ)) w
    have hright : HasDerivAt (fiveNodeExternalSingleMass k)
        (Pi.single k 1) 0 := by
      apply hasDerivAt_pi.2
      intro j
      by_cases hj : j = k
      · subst j
        simpa [fiveNodeExternalSingleMass, Pi.single_apply] using
          hasDerivAt_id' (0 : ℝ)
      · simpa [fiveNodeExternalSingleMass, Pi.single_apply, hj] using
          (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
    simpa [line] using hleft.prodMk hright
  have hchain : HasDerivAt (F ∘ line)
      ((fderiv ℝ F (w, 0)) (fiveNodeExternalJointDirection k)) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by
      apply Prod.ext
      · rfl
      · funext j
        simp [line, fiveNodeExternalSingleMass])
  have hresponse :=
    hasDerivAt_fiveNodeContinuedTransverseQ_externalSingleMass
      (lam := lam) (w := w) (eta := eta) k hlam hw hC0 hproduct
      hneutral hfactor htheta halphaTheta
  have hfun : F ∘ line = fun s ↦
      fiveNodeContinuedTransverseQ lam alpha
        (fiveNodeExternalReturnedCoreRescaled lam eta w C0
          (fiveNodeExternalSingleMass k s)) := by
    rfl
  rw [hfun] at hchain
  exact hchain.unique hresponse

/-- The endpoint-uniform response estimate, converted directly to the
absolute size of the lower-branch transverse external coefficient. -/
theorem fiveNode_positive_recoveredFixedPair_lower_transverseExternalCoefficient_abs_lower
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {eta : κ → ℝ} (k : κ)
    {theta alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0) (hthetaAlpha : theta < alpha)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -C0)
    (hetaAlpha : eta k ≠ alpha) :
    (4 * C0 / (|eta k - alpha| * |Q.eval alpha|)) /
        |alpha - theta| ≤
      |fiveNodeTransverseExternalCoefficient theta alpha
        (fiveNodeExternalCompletionResponse lam eta w C0 theta k)| := by
  obtain ⟨hPcanonical, _, hQcanonical, _, _, _, _⟩ :=
    fiveNode_positive_recoveredFixedPair_data hlam hw hP hQ hC0
      hfactor hrec
  obtain ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
      hPchart, hQchart, hresponse⟩ :=
    fiveNode_positive_recoveredFixedPair_lower_externalResponse_chart
      hlam k hw hmass hP hQ hC0 hthetaAlpha hfactor hrec
  have hneutralChart :
      (fiveNodeAffinePhaseCubic theta alpha a b c).eval (eta k) *
        (fiveNodeAffinePhaseCubic theta alpha A B f).eval (eta k) = -C0 := by
    rw [← hPchart, ← hQchart, hPcanonical, hQcanonical]
    exact hneutral
  have hbound :=
    fiveNodeAffineExternalResponse_eval_sigma_abs_lower_bound
      hthetaAlpha hb hc hc1 hB hf hf1 hC0 hetaAlpha hneutralChart
  have hQfixed : Q = fiveNodeAffinePhaseCubic theta alpha A B f :=
    hQcanonical.symm.trans hQchart
  rw [← hresponse, ← hQfixed] at hbound
  unfold fiveNodeTransverseExternalCoefficient
  rw [Real.sign_of_pos (sub_pos.mpr hthetaAlpha), one_mul,
    abs_neg, abs_div]
  exact (div_le_div_iff_of_pos_right
    (abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hthetaAlpha)))).2 hbound

/-- Reflected upper-branch endpoint-uniform absolute estimate. -/
theorem fiveNode_positive_recoveredFixedPair_upper_transverseExternalCoefficient_abs_lower
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {eta : κ → ℝ} (k : κ)
    {theta alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0) (halphaTheta : alpha < theta)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -C0)
    (hetaAlpha : eta k ≠ alpha) :
    (4 * C0 / (|eta k - alpha| * |Q.eval alpha|)) /
        |alpha - theta| ≤
      |fiveNodeTransverseExternalCoefficient theta alpha
        (fiveNodeExternalCompletionResponse lam eta w C0 theta k)| := by
  obtain ⟨hPcanonical, _, hQcanonical, _, _, _, _⟩ :=
    fiveNode_positive_recoveredFixedPair_data hlam hw hP hQ hC0
      hfactor hrec
  obtain ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
      hPchart, hQchart, hresponse⟩ :=
    fiveNode_positive_recoveredFixedPair_upper_externalResponse_chart
      hlam k hw hmass hP hQ hC0 halphaTheta hfactor hrec
  have hneutralChart :
      (fiveNodeAffinePhaseCubic alpha theta a b c).eval (eta k) *
        (fiveNodeAffinePhaseCubic alpha theta A B f).eval (eta k) = -C0 := by
    rw [← hPchart, ← hQchart, hPcanonical, hQcanonical]
    exact hneutral
  have hbound :=
    fiveNodeAffineExternalResponse_eval_rho_abs_lower_bound
      halphaTheta hb hc hc1 hB hf hf1 hC0 hetaAlpha hneutralChart
  have hQfixed : Q = fiveNodeAffinePhaseCubic alpha theta A B f :=
    hQcanonical.symm.trans hQchart
  rw [← hresponse, ← hQfixed] at hbound
  unfold fiveNodeTransverseExternalCoefficient
  rw [Real.sign_of_neg (sub_neg.mpr halphaTheta), abs_neg, abs_div,
    abs_mul, abs_neg, abs_one, one_mul]
  exact (div_le_div_iff_of_pos_right
    (abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt halphaTheta)))).2 hbound

/-- On a positive recovered fixed sheet, the recovery parameter is exactly
the endpoint-safe current pivot.  This is immediate from the zeroth-node
recovery identity and avoids reciprocal-weight coordinates. -/
theorem fiveNode_positive_recoveredFixedPair_currentRecoveryPivot_eq
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i)) :
    fiveNodeCurrentRecoveryPivot lam w = theta := by
  obtain ⟨hPcanonical, henergy, _, hproduct, _, _, _⟩ :=
    fiveNode_positive_recoveredFixedPair_data hlam hw hP hQ hC0
      hfactor hrec
  have hN : fiveNodeNodalWeight lam 0 ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam 0
  unfold fiveNodeCurrentRecoveryPivot
  rw [hrec 0, henergy]
  have hEval : threeStepWeightEval lam w (lam 0) = P.eval (lam 0) := by
    simpa [threeStepWeightPolynomial_eval] using
      congrArg (fun R : ℝ[X] ↦ R.eval (lam 0)) hPcanonical
  rw [hEval]
  have hQP : Q.eval (lam 0) * P.eval (lam 0) = C0 := by
    rw [mul_comm]
    exact hproduct 0
  rw [show fiveNodeNodalWeight lam 0 * (lam 0 - theta) *
      Q.eval (lam 0) * P.eval (lam 0) =
        fiveNodeNodalWeight lam 0 * (lam 0 - theta) *
          (Q.eval (lam 0) * P.eval (lam 0)) by ring, hQP]
  field_simp [hC0.ne', hN]
  ring

/-- A positive point on an exact recovered fixed sheet is in the
collision-safe transverse joint domain, and its zero-mass joint partial is
the exact coefficient. -/
theorem fiveNode_positive_recoveredFixedPair_transverseJointRegular_zero_and_slope_eq
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (eta : κ → ℝ) (k : κ)
    {theta alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -C0)
    (halphaTheta : alpha ≠ theta) :
    FiveNodeExternalReturnedTransverseJointRegular
        lam eta C0 alpha (w, 0) ∧
      (fderiv ℝ
        (fiveNodeExternalReturnedContinuedTransverseQJoint
          lam eta C0 alpha) (w, 0))
          (fiveNodeExternalJointDirection k) =
        fiveNodeTransverseExternalCoefficient theta alpha
          (fiveNodeExternalCompletionResponse lam eta w C0 theta k) := by
  obtain ⟨hPcanonical, henergy, hQcanonical, hproduct, _, _, _⟩ :=
    fiveNode_positive_recoveredFixedPair_data hlam hw hP hQ hC0
      hfactor hrec
  have hPne (i : Fin 5) : P.eval (lam i) ≠ 0 := by
    intro hz
    have hi := hproduct i
    rw [hz, zero_mul] at hi
    exact hC0.ne' hi.symm
  have hdetP : (finiteMomentGram 3 lam w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have hrawPos (i : Fin 5) :
      0 < threeStepUnnormalizedNextWeight lam w i := by
    dsimp [threeStepUnnormalizedNextWeight]
    rw [hPcanonical]
    exact mul_pos (hw i) (sq_pos_of_ne_zero (hPne i))
  have hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hrawPos
  have hproductActual : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0 := by
    intro i
    rw [hPcanonical, hQcanonical]
    exact hproduct i
  have hneutralActual :
      (threeStepWeightPolynomial lam w).eval (eta k) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0 := by
    rw [hPcanonical, hQcanonical]
    exact hneutral
  have hfactorActual :
      threeStepWeightPolynomial lam w *
          threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha) := by
    rw [hPcanonical, hQcanonical]
    exact hfactor
  have hv : fiveNodeExternalReturnedCoreRescaled
      lam eta w C0 0 = w :=
    fiveNodeExternalReturnedCoreRescaled_zero_of_product
      hC0.ne' hproductActual
  have hmapPos (i : Fin 5) : 0 < threeStepWeightMap lam w i := by
    apply threeStepWeightMap_pos (hw i)
    · rw [← threeStepWeightPolynomial_eval, hPcanonical]
      exact hPne i
    · rw [henergy]
      exact hC0
  have hdetMap :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hmapPos
  have htheta :=
    fiveNode_positive_recoveredFixedPair_currentRecoveryPivot_eq
      hlam hw hP hQ hC0 hfactor hrec
  have hvJoint : fiveNodeExternalReturnedCoreRescaledJoint
      lam eta C0 (w, 0) = w := by
    simpa [fiveNodeExternalReturnedCoreRescaledJoint] using hv
  have hregular : FiveNodeExternalReturnedTransverseJointRegular
      lam eta C0 alpha (w, 0) := by
    dsimp only [FiveNodeExternalReturnedTransverseJointRegular]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simpa [finiteMomentGram_fiveNodeExternalAmbientWeight_zero] using hdetP
    · simpa [finiteMomentGram_raw_fiveNodeExternalAmbientWeight_zero]
        using hdetRaw
    · simpa [hv] using hdetP
    · intro i
      simpa [hv, hPcanonical] using hPne i
    · rw [hvJoint, henergy]
      exact hC0.ne'
    · rw [hvJoint]
      exact hdetMap
    · rw [hvJoint, htheta]
      exact halphaTheta
  refine ⟨hregular, ?_⟩
  exact
    fderiv_fiveNodeExternalReturnedContinuedTransverseQJoint_zero_apply_external
      eta C0 alpha theta k hlam hw hC0 hproductActual hneutralActual
      hfactorActual htheta halphaTheta hregular

/-- Every zero-external completion cluster point whose selected pivot gap
avoids `alpha` lies in the collision-safe transverse joint domain. -/
theorem fiveNodeCompletion_cluster_zeroExternal_transverseJointRegular
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam : κ → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → κ → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ} {w : Fin 5 → ℝ}
    (hwCluster : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard))
    (hgap : alpha ≠
      fiveNodeCompletionRecoveryPivot hlam data hcard w) :
    FiveNodeExternalReturnedTransverseJointRegular
      (orderedCompletionSpectrum hlam data hcard) lam data.energy alpha
        (w, 0) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  let raw := threeStepUnnormalizedNextWeight mu w
  obtain ⟨hw, hdetP, hPcanonical, henergy, hdetRaw,
      hQcanonical, hprod⟩ :=
    fiveNodeCompletion_cluster_fixedPairRegularData
      hlam hblock hnonzero data hcard hwCluster
  have hproductActual : ∀ i,
      (threeStepWeightPolynomial mu w).eval (mu i) *
        (threeStepWeightPolynomial mu raw).eval (mu i) = data.energy := by
    intro i
    simpa [P, Q, mu, raw, hPcanonical, hQcanonical] using hprod i
  have hv : fiveNodeExternalReturnedCoreRescaled
      mu lam w data.energy 0 = w :=
    fiveNodeExternalReturnedCoreRescaled_zero_of_product
      data.energy_pos.ne' hproductActual
  have hvJoint : fiveNodeExternalReturnedCoreRescaledJoint
      mu lam data.energy (w, 0) = w := by
    simpa [fiveNodeExternalReturnedCoreRescaledJoint] using hv
  have hmapEq : threeStepWeightMap mu w =
      fun i ↦ data.energy⁻¹ * raw i := by
    funext i
    dsimp [raw, threeStepUnnormalizedNextWeight, threeStepWeightMap]
    rw [← threeStepWeightPolynomial_eval]
    rw [henergy]
    field_simp [data.energy_pos.ne']
  have hgramEq :
      finiteMomentGram 3 mu (fun i ↦ data.energy⁻¹ * raw i) =
        data.energy⁻¹ • finiteMomentGram 3 mu raw := by
    ext j k
    unfold finiteMomentGram
    change (∑ i, data.energy⁻¹ * raw i *
      mu i ^ ((j : ℕ) + (k : ℕ))) =
        data.energy⁻¹ * ∑ i, raw i *
          mu i ^ ((j : ℕ) + (k : ℕ))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdetMap :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0 := by
    rw [hmapEq, hgramEq, Matrix.det_smul]
    exact mul_ne_zero
      (pow_ne_zero _ (inv_ne_zero data.energy_pos.ne')) hdetRaw
  have hpivotEq : fiveNodeCurrentRecoveryPivot mu w =
      fiveNodeCompletionRecoveryPivot hlam data hcard w := by
    unfold fiveNodeCurrentRecoveryPivot fiveNodeCompletionRecoveryPivot
    dsimp only [mu]
    rw [← threeStepWeightPolynomial_eval,
      hPcanonical, threeStepLimitPolynomial_eval, henergy]
  have hbase := fiveNodeCompletion_cluster_zeroExternal_jointRegular
    hlam hblock hnonzero data hcard hwCluster
  dsimp only [FiveNodeExternalReturnedTransverseJointRegular]
  refine ⟨hbase, ?_, ?_, ?_⟩
  · rw [hvJoint, henergy]
    exact data.energy_pos.ne'
  · rw [hvJoint]
    exact hdetMap
  · rw [hvJoint, hpivotEq]
    exact hgap

/-- Lower-branch endpoint continuation of the strict transverse external
slope.  The quantitative response-at-`alpha` estimate supplies one common
margin along the positive approximation, so the margin survives at a
possibly vanishing retained weight. -/
theorem fiveNode_recoveredFixedPair_lower_transverseJointSlope_neg_at_boundary
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam w w₀ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (eta : κ → ℝ) (k : κ)
    {theta theta₀ alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1)
    (hw₀ : ∀ i, 0 < w₀ i) (hmass₀ : ∑ i, w₀ i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0)
    (htheta₀ : theta₀ ∈ Set.Ioo (lam 1) (lam 2))
    (halpha : lam 2 < alpha)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hrec₀ : ∀ i, w₀ i = fiveNodeNodalWeight lam i *
      (lam i - theta₀) * Q.eval (lam i))
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -C0)
    (hetaSide : eta k < alpha)
    (hwRegular : FiveNodeExternalReturnedTransverseJointRegular
      lam eta C0 alpha (w, 0)) :
    (fderiv ℝ
      (fiveNodeExternalReturnedContinuedTransverseQJoint
        lam eta C0 alpha) (w, 0))
        (fiveNodeExternalJointDirection k) < 0 := by
  obtain ⟨u, pivot, huTendsto, _, hu, humass, hurec⟩ :=
    fiveNode_recoveredFixedPair_exists_positive_approximation
      hw hmass hw₀ hmass₀ hrec hrec₀
  have hpivotIcc (n : ℕ) : pivot n ∈ Set.Icc (lam 1) (lam 2) :=
    fiveNode_recoveredPivot_mem_lower_Icc_of_positive_reference
      (fun i ↦ (hu n i).le) hw₀ htheta₀ (hurec n) hrec₀
  have hpivotIoo (n : ℕ) : pivot n ∈ Set.Ioo (lam 1) (lam 2) := by
    have hne := fiveNode_positive_recovery_parameter_ne_nodes
      (hu n) (hurec n)
    exact ⟨lt_of_le_of_ne (hpivotIcc n).1 (Ne.symm (hne 1)),
      lt_of_le_of_ne (hpivotIcc n).2 (hne 2)⟩
  have hfactorAlpha : P.eval alpha * Q.eval alpha = C0 := by
    have h := congrArg (fun R : ℝ[X] ↦ R.eval alpha) hfactor
    have h' : P.eval alpha * Q.eval alpha - C0 = 0 := by
      simpa using h
    exact sub_eq_zero.mp h'
  have hQalpha : Q.eval alpha ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hfactorAlpha
    exact hC0.ne' hfactorAlpha.symm
  let b0 := 4 * C0 / (|eta k - alpha| * |Q.eval alpha|)
  have hb0 : 0 < b0 := by
    dsimp only [b0]
    exact div_pos (mul_pos (by norm_num) hC0)
      (mul_pos (abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt hetaSide)))
        (abs_pos.mpr hQalpha))
  obtain ⟨M, hM, hMbound⟩ :=
    exists_pos_harmless_bound_on_Icc (C 1) alpha (lam 1) (lam 2)
  have hgapBound (n : ℕ) : |alpha - pivot n| ≤ M := by
    simpa using hMbound (pivot n) (hpivotIcc n)
  let c := b0 / M
  have hc : 0 < c := div_pos hb0 hM
  have hregSlope (n : ℕ) :=
    fiveNode_positive_recoveredFixedPair_transverseJointRegular_zero_and_slope_eq
      hlam eta k (theta := pivot n) (alpha := alpha) (C0 := C0)
      (P := P) (Q := Q) (hu n) hP hQ hC0 hfactor (hurec n)
      hneutral (ne_of_gt ((hpivotIoo n).2.trans halpha))
  have hupper (n : ℕ) :
      (fderiv ℝ
        (fiveNodeExternalReturnedContinuedTransverseQJoint
          lam eta C0 alpha) (u n, 0))
          (fiveNodeExternalJointDirection k) ≤ -c := by
    let response := fiveNodeExternalCompletionResponse
      lam eta (u n) C0 (pivot n) k
    let coeff := fiveNodeTransverseExternalCoefficient
      (pivot n) alpha response
    have hneg : coeff < 0 := by
      dsimp only [coeff, response]
      exact
        fiveNode_positive_recoveredFixedPair_lower_transverseExternalCoefficient_neg
          hlam k (hu n) (humass n) hP hQ hC0
          ((hpivotIoo n).2.trans halpha) hfactor (hurec n) hneutral
          hetaSide
    have habs : b0 / |alpha - pivot n| ≤ |coeff| := by
      dsimp only [b0, coeff, response]
      exact
        fiveNode_positive_recoveredFixedPair_lower_transverseExternalCoefficient_abs_lower
          hlam k (hu n) (humass n) hP hQ hC0
          ((hpivotIoo n).2.trans halpha) hfactor (hurec n) hneutral
          (ne_of_lt hetaSide)
    have hgapPos : 0 < |alpha - pivot n| :=
      abs_pos.mpr (sub_ne_zero.mpr
        (ne_of_gt ((hpivotIoo n).2.trans halpha)))
    have hcabs : c ≤ |coeff| := by
      apply le_trans (show b0 / M ≤ b0 / |alpha - pivot n| from ?_) habs
      exact (div_le_div_iff₀ hM hgapPos).2
        (mul_le_mul_of_nonneg_left (hgapBound n) hb0.le)
    rw [abs_of_neg hneg] at hcabs
    rw [(hregSlope n).2]
    linarith
  let U : Set (FiveNodeExternalReturnPoint κ) :=
    {p | FiveNodeExternalReturnedTransverseJointRegular
      lam eta C0 alpha p}
  let F : FiveNodeExternalReturnPoint κ → ℝ := fun p ↦
    (fderiv ℝ
      (fiveNodeExternalReturnedContinuedTransverseQJoint
        lam eta C0 alpha) p) (fiveNodeExternalJointDirection k)
  have hcont : ContinuousOn F U := by
    apply
      continuousOn_fiveNodeExternalReturnedContinuedTransverseQJoint_fderiv_apply
        hlam eta C0 alpha
    intro p hp
    exact hp
  have hpair : Tendsto (fun n ↦ (u n, (0 : κ → ℝ))) atTop
      (nhds (w, (0 : κ → ℝ))) := by
    rw [nhds_prod_eq]
    exact huTendsto.prodMk tendsto_const_nhds
  have hwithin : Tendsto (fun n ↦ (u n, (0 : κ → ℝ))) atTop
      (nhdsWithin (w, (0 : κ → ℝ)) U) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hpair, Filter.Eventually.of_forall fun n ↦ (hregSlope n).1⟩
  have hF : Tendsto (fun n ↦ F (u n, 0)) atTop
      (nhds (F (w, 0))) :=
    (hcont (w, 0) hwRegular).tendsto.comp hwithin
  have hlimit : F (w, 0) ≤ -c := by
    apply le_of_tendsto' hF
    exact hupper
  dsimp only [F] at hlimit ⊢
  linarith

/-- Upper-branch reflection of the endpoint-continuation theorem for the
strict transverse external slope. -/
theorem fiveNode_recoveredFixedPair_upper_transverseJointSlope_neg_at_boundary
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam w w₀ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (eta : κ → ℝ) (k : κ)
    {theta theta₀ alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1)
    (hw₀ : ∀ i, 0 < w₀ i) (hmass₀ : ∑ i, w₀ i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0)
    (htheta₀ : theta₀ ∈ Set.Ioo (lam 2) (lam 3))
    (halpha : alpha < lam 2)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hrec₀ : ∀ i, w₀ i = fiveNodeNodalWeight lam i *
      (lam i - theta₀) * Q.eval (lam i))
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -C0)
    (hetaSide : alpha < eta k)
    (hwRegular : FiveNodeExternalReturnedTransverseJointRegular
      lam eta C0 alpha (w, 0)) :
    (fderiv ℝ
      (fiveNodeExternalReturnedContinuedTransverseQJoint
        lam eta C0 alpha) (w, 0))
        (fiveNodeExternalJointDirection k) < 0 := by
  obtain ⟨u, pivot, huTendsto, _, hu, humass, hurec⟩ :=
    fiveNode_recoveredFixedPair_exists_positive_approximation
      hw hmass hw₀ hmass₀ hrec hrec₀
  have hpivotIcc (n : ℕ) : pivot n ∈ Set.Icc (lam 2) (lam 3) :=
    fiveNode_recoveredPivot_mem_upper_Icc_of_positive_reference
      (fun i ↦ (hu n i).le) hw₀ htheta₀ (hurec n) hrec₀
  have hpivotIoo (n : ℕ) : pivot n ∈ Set.Ioo (lam 2) (lam 3) := by
    have hne := fiveNode_positive_recovery_parameter_ne_nodes
      (hu n) (hurec n)
    exact ⟨lt_of_le_of_ne (hpivotIcc n).1 (Ne.symm (hne 2)),
      lt_of_le_of_ne (hpivotIcc n).2 (hne 3)⟩
  have hfactorAlpha : P.eval alpha * Q.eval alpha = C0 := by
    have h := congrArg (fun R : ℝ[X] ↦ R.eval alpha) hfactor
    have h' : P.eval alpha * Q.eval alpha - C0 = 0 := by
      simpa using h
    exact sub_eq_zero.mp h'
  have hQalpha : Q.eval alpha ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hfactorAlpha
    exact hC0.ne' hfactorAlpha.symm
  let b0 := 4 * C0 / (|eta k - alpha| * |Q.eval alpha|)
  have hb0 : 0 < b0 := by
    dsimp only [b0]
    exact div_pos (mul_pos (by norm_num) hC0)
      (mul_pos (abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hetaSide)))
        (abs_pos.mpr hQalpha))
  obtain ⟨M, hM, hMbound⟩ :=
    exists_pos_harmless_bound_on_Icc (C 1) alpha (lam 2) (lam 3)
  have hgapBound (n : ℕ) : |alpha - pivot n| ≤ M := by
    simpa using hMbound (pivot n) (hpivotIcc n)
  let c := b0 / M
  have hc : 0 < c := div_pos hb0 hM
  have hregSlope (n : ℕ) :=
    fiveNode_positive_recoveredFixedPair_transverseJointRegular_zero_and_slope_eq
      hlam eta k (theta := pivot n) (alpha := alpha) (C0 := C0)
      (P := P) (Q := Q) (hu n) hP hQ hC0 hfactor (hurec n)
      hneutral (ne_of_lt (halpha.trans (hpivotIoo n).1))
  have hupper (n : ℕ) :
      (fderiv ℝ
        (fiveNodeExternalReturnedContinuedTransverseQJoint
          lam eta C0 alpha) (u n, 0))
          (fiveNodeExternalJointDirection k) ≤ -c := by
    let response := fiveNodeExternalCompletionResponse
      lam eta (u n) C0 (pivot n) k
    let coeff := fiveNodeTransverseExternalCoefficient
      (pivot n) alpha response
    have hneg : coeff < 0 := by
      dsimp only [coeff, response]
      exact
        fiveNode_positive_recoveredFixedPair_upper_transverseExternalCoefficient_neg
          hlam k (hu n) (humass n) hP hQ hC0
          (halpha.trans (hpivotIoo n).1) hfactor (hurec n) hneutral
          hetaSide
    have habs : b0 / |alpha - pivot n| ≤ |coeff| := by
      dsimp only [b0, coeff, response]
      exact
        fiveNode_positive_recoveredFixedPair_upper_transverseExternalCoefficient_abs_lower
          hlam k (hu n) (humass n) hP hQ hC0
          (halpha.trans (hpivotIoo n).1) hfactor (hurec n) hneutral
          (ne_of_gt hetaSide)
    have hgapPos : 0 < |alpha - pivot n| :=
      abs_pos.mpr (sub_ne_zero.mpr
        (ne_of_lt (halpha.trans (hpivotIoo n).1)))
    have hcabs : c ≤ |coeff| := by
      apply le_trans (show b0 / M ≤ b0 / |alpha - pivot n| from ?_) habs
      exact (div_le_div_iff₀ hM hgapPos).2
        (mul_le_mul_of_nonneg_left (hgapBound n) hb0.le)
    rw [abs_of_neg hneg] at hcabs
    rw [(hregSlope n).2]
    linarith
  let U : Set (FiveNodeExternalReturnPoint κ) :=
    {p | FiveNodeExternalReturnedTransverseJointRegular
      lam eta C0 alpha p}
  let F : FiveNodeExternalReturnPoint κ → ℝ := fun p ↦
    (fderiv ℝ
      (fiveNodeExternalReturnedContinuedTransverseQJoint
        lam eta C0 alpha) p) (fiveNodeExternalJointDirection k)
  have hcont : ContinuousOn F U := by
    apply
      continuousOn_fiveNodeExternalReturnedContinuedTransverseQJoint_fderiv_apply
        hlam eta C0 alpha
    intro p hp
    exact hp
  have hpair : Tendsto (fun n ↦ (u n, (0 : κ → ℝ))) atTop
      (nhds (w, (0 : κ → ℝ))) := by
    rw [nhds_prod_eq]
    exact huTendsto.prodMk tendsto_const_nhds
  have hwithin : Tendsto (fun n ↦ (u n, (0 : κ → ℝ))) atTop
      (nhdsWithin (w, (0 : κ → ℝ)) U) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hpair, Filter.Eventually.of_forall fun n ↦ (hregSlope n).1⟩
  have hF : Tendsto (fun n ↦ F (u n, 0)) atTop
      (nhds (F (w, 0))) :=
    (hcont (w, 0) hwRegular).tendsto.comp hwithin
  have hlimit : F (w, 0) ≤ -c := by
    apply le_of_tendsto' hF
    exact hupper
  dsimp only [F] at hlimit ⊢
  linarith

/-- On the lower completion branch, a positive omega point and the
pivot-side one-sided neutral condition give collision-safe regularity and a
strictly negative transverse external partial at every zero-mass cluster
point. -/
theorem fiveNodeCompletion_lower_cluster_transverseSlopeLaw_of_positiveOmega
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam : κ → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → κ → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    {w₀ : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i)
    (halpha : orderedCompletionSpectrum hlam data hcard 2 < alpha)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices data,
      lam k < alpha) :
    (∀ w : Fin 5 → ℝ,
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        FiveNodeExternalReturnedTransverseJointRegular
          (orderedCompletionSpectrum hlam data hcard) lam data.energy
            alpha (w, 0)) ∧
      ∀ w : Fin 5 → ℝ,
        MapClusterPt w atTop
            (orderedCompletionRetraction hlam data hcard) →
          ∀ k ∈ threeStepCompletionNeutralIndices data,
            (fderiv ℝ
              (fiveNodeExternalReturnedContinuedTransverseQJoint
                (orderedCompletionSpectrum hlam data hcard)
                lam data.energy alpha) (w, 0))
                (fiveNodeExternalJointDirection k) < 0 := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hnodal : Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ mu := by
    simpa [mu] using
      lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
        hlam data hcard
  have hfactorOrdered : P * Q - C data.energy =
      Lagrange.nodal Finset.univ mu * (X - C alpha) := by
    simpa [P, Q, threeStepCompletionPolynomial, hnodal] using hfactor
  have hP : P.IsMonicOfDegree 3 :=
    threeStepLimitPolynomial_isMonicOfDegree data.cEven
  have hQ : Q.IsMonicOfDegree 3 :=
    threeStepLimitPolynomial_isMonicOfDegree data.cOdd
  have hw₀mass : ∑ i, w₀ i = 1 :=
    (fiveNodeCompletion_cluster_mem_stdSimplex
      hlam hnonzero data hcard hw₀Cluster).2
  obtain ⟨theta₀, htheta₀, horder, hrec₀⟩ :=
    fiveNodeCompletion_positiveOmega_fixedPairOrder
      hlam hblock hnonzero data hcard hfactorOrdered hw₀Cluster hw₀pos
  subst theta₀
  cases horder with
  | lower hthetaLeft hthetaRight _ _ =>
      have hslope (w : Fin 5 → ℝ)
          (hwCluster : MapClusterPt w atTop
            (orderedCompletionRetraction hlam data hcard)) :
          FiveNodeExternalReturnedTransverseJointRegular
              mu lam data.energy alpha (w, 0) ∧
            ∀ k ∈ threeStepCompletionNeutralIndices data,
              (fderiv ℝ
                (fiveNodeExternalReturnedContinuedTransverseQJoint
                  mu lam data.energy alpha) (w, 0))
                  (fiveNodeExternalJointDirection k) < 0 := by
        let theta := fiveNodeCompletionRecoveryPivot hlam data hcard w
        obtain ⟨hw, _, _, _, _, _, hprod⟩ :=
          fiveNodeCompletion_cluster_fixedPairRegularData
            hlam hblock hnonzero data hcard hwCluster
        have hmass : ∑ i, w i = 1 :=
          (fiveNodeCompletion_cluster_mem_stdSimplex
            hlam hnonzero data hcard hwCluster).2
        have hrawRecovery : ∀ i,
            w i * P.eval (mu i) = data.energy *
              fiveNodeNodalWeight mu i * (mu i - theta) := by
          intro i
          simpa [P, mu, theta, threeStepLimitPolynomial_eval] using
            orderedCompletionRetraction_mapClusterPt_recovery
              hlam hblock data hcard hwCluster i
        have hrec : ∀ i, w i = fiveNodeNodalWeight mu i *
            (mu i - theta) * Q.eval (mu i) :=
          fiveNode_fixedPair_recovery_of_raw data.energy_pos
            hrawRecovery hprod
        have hthetaIcc : theta ∈ Set.Icc (mu 1) (mu 2) :=
          fiveNode_recoveredPivot_mem_lower_Icc_of_positive_reference
            hw hw₀pos ⟨hthetaLeft, hthetaRight⟩ hrec hrec₀
        have hgap : alpha ≠ theta :=
          ne_of_gt (lt_of_le_of_lt hthetaIcc.2
            (by simpa [mu] using halpha))
        have hregular : FiveNodeExternalReturnedTransverseJointRegular
            mu lam data.energy alpha (w, 0) := by
          exact fiveNodeCompletion_cluster_zeroExternal_transverseJointRegular
            hlam hblock hnonzero data hcard hwCluster (by
              simpa [theta] using hgap)
        refine ⟨hregular, ?_⟩
        intro k hk
        have hneutral : P.eval (lam k) * Q.eval (lam k) =
            -data.energy := by
          simpa [P, Q, threeStepLimitPolynomial_eval,
            ThreeStepCompletionNeutralIndex] using
            (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
        exact
          fiveNode_recoveredFixedPair_lower_transverseJointSlope_neg_at_boundary
            hmu lam k (w := w) (w₀ := w₀) (theta := theta)
            (theta₀ := fiveNodeCompletionRecoveryPivot
              hlam data hcard w₀)
            (alpha := alpha) (C0 := data.energy) (P := P) (Q := Q)
            hw hmass hw₀pos hw₀mass hP hQ data.energy_pos
            ⟨hthetaLeft, hthetaRight⟩ (by simpa [mu] using halpha)
            hfactorOrdered hrec hrec₀ hneutral (hside k hk) hregular
      constructor
      · intro w hw
        exact (hslope w hw).1
      · intro w hw k hk
        exact (hslope w hw).2 k hk
  | upper _ _ _ halphaUpper =>
      exfalso
      exact (not_lt_of_ge halpha.le) (by simpa [mu] using halphaUpper)

/-- Upper-branch reflection of the actual zero-mass cluster transverse
slope law. -/
theorem fiveNodeCompletion_upper_cluster_transverseSlopeLaw_of_positiveOmega
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam : κ → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → κ → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    {w₀ : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i)
    (halpha : alpha < orderedCompletionSpectrum hlam data hcard 2)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices data,
      alpha < lam k) :
    (∀ w : Fin 5 → ℝ,
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        FiveNodeExternalReturnedTransverseJointRegular
          (orderedCompletionSpectrum hlam data hcard) lam data.energy
            alpha (w, 0)) ∧
      ∀ w : Fin 5 → ℝ,
        MapClusterPt w atTop
            (orderedCompletionRetraction hlam data hcard) →
          ∀ k ∈ threeStepCompletionNeutralIndices data,
            (fderiv ℝ
              (fiveNodeExternalReturnedContinuedTransverseQJoint
                (orderedCompletionSpectrum hlam data hcard)
                lam data.energy alpha) (w, 0))
                (fiveNodeExternalJointDirection k) < 0 := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hnodal : Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ mu := by
    simpa [mu] using
      lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
        hlam data hcard
  have hfactorOrdered : P * Q - C data.energy =
      Lagrange.nodal Finset.univ mu * (X - C alpha) := by
    simpa [P, Q, threeStepCompletionPolynomial, hnodal] using hfactor
  have hP : P.IsMonicOfDegree 3 :=
    threeStepLimitPolynomial_isMonicOfDegree data.cEven
  have hQ : Q.IsMonicOfDegree 3 :=
    threeStepLimitPolynomial_isMonicOfDegree data.cOdd
  have hw₀mass : ∑ i, w₀ i = 1 :=
    (fiveNodeCompletion_cluster_mem_stdSimplex
      hlam hnonzero data hcard hw₀Cluster).2
  obtain ⟨theta₀, htheta₀, horder, hrec₀⟩ :=
    fiveNodeCompletion_positiveOmega_fixedPairOrder
      hlam hblock hnonzero data hcard hfactorOrdered hw₀Cluster hw₀pos
  subst theta₀
  cases horder with
  | upper hthetaLeft hthetaRight _ _ =>
      have hslope (w : Fin 5 → ℝ)
          (hwCluster : MapClusterPt w atTop
            (orderedCompletionRetraction hlam data hcard)) :
          FiveNodeExternalReturnedTransverseJointRegular
              mu lam data.energy alpha (w, 0) ∧
            ∀ k ∈ threeStepCompletionNeutralIndices data,
              (fderiv ℝ
                (fiveNodeExternalReturnedContinuedTransverseQJoint
                  mu lam data.energy alpha) (w, 0))
                  (fiveNodeExternalJointDirection k) < 0 := by
        let theta := fiveNodeCompletionRecoveryPivot hlam data hcard w
        obtain ⟨hw, _, _, _, _, _, hprod⟩ :=
          fiveNodeCompletion_cluster_fixedPairRegularData
            hlam hblock hnonzero data hcard hwCluster
        have hmass : ∑ i, w i = 1 :=
          (fiveNodeCompletion_cluster_mem_stdSimplex
            hlam hnonzero data hcard hwCluster).2
        have hrawRecovery : ∀ i,
            w i * P.eval (mu i) = data.energy *
              fiveNodeNodalWeight mu i * (mu i - theta) := by
          intro i
          simpa [P, mu, theta, threeStepLimitPolynomial_eval] using
            orderedCompletionRetraction_mapClusterPt_recovery
              hlam hblock data hcard hwCluster i
        have hrec : ∀ i, w i = fiveNodeNodalWeight mu i *
            (mu i - theta) * Q.eval (mu i) :=
          fiveNode_fixedPair_recovery_of_raw data.energy_pos
            hrawRecovery hprod
        have hthetaIcc : theta ∈ Set.Icc (mu 2) (mu 3) :=
          fiveNode_recoveredPivot_mem_upper_Icc_of_positive_reference
            hw hw₀pos ⟨hthetaLeft, hthetaRight⟩ hrec hrec₀
        have hgap : alpha ≠ theta :=
          ne_of_lt (lt_of_lt_of_le (by simpa [mu] using halpha)
            hthetaIcc.1)
        have hregular : FiveNodeExternalReturnedTransverseJointRegular
            mu lam data.energy alpha (w, 0) := by
          exact fiveNodeCompletion_cluster_zeroExternal_transverseJointRegular
            hlam hblock hnonzero data hcard hwCluster (by
              simpa [theta] using hgap)
        refine ⟨hregular, ?_⟩
        intro k hk
        have hneutral : P.eval (lam k) * Q.eval (lam k) =
            -data.energy := by
          simpa [P, Q, threeStepLimitPolynomial_eval,
            ThreeStepCompletionNeutralIndex] using
            (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
        exact
          fiveNode_recoveredFixedPair_upper_transverseJointSlope_neg_at_boundary
            hmu lam k (w := w) (w₀ := w₀) (theta := theta)
            (theta₀ := fiveNodeCompletionRecoveryPivot
              hlam data hcard w₀)
            (alpha := alpha) (C0 := data.energy) (P := P) (Q := Q)
            hw hmass hw₀pos hw₀mass hP hQ data.energy_pos
            ⟨hthetaLeft, hthetaRight⟩ (by simpa [mu] using halpha)
            hfactorOrdered hrec hrec₀ hneutral (hside k hk) hregular
      constructor
      · intro w hw
        exact (hslope w hw).1
      · intro w hw k hk
        exact (hslope w hw).2 k hk
  | lower _ _ halphaLower _ =>
      exfalso
      exact (not_lt_of_ge halpha.le) (by simpa [mu] using halphaLower)

/-- The actual finite-coordinate barrier, specialized to the compact
zero-external cluster set. The endpoint response estimates supply all
external first-derivative bounds, so the hypothesis is
the collision-safe zero-external (unforced) decrement. -/
theorem eventually_nonneg_fiveNodeCompletionActualContinuedTransverseQ_of_positiveOmega_and_unforced
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam : κ → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → κ → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {w₀ : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i)
    (hbranchSide :
      (orderedCompletionSpectrum hlam data hcard 2 < alpha ∧
        ∀ k ∈ threeStepCompletionNeutralIndices data, lam k < alpha) ∨
      (alpha < orderedCompletionSpectrum hlam data hcard 2 ∧
        ∀ k ∈ threeStepCompletionNeutralIndices data, alpha < lam k))
    (hunforced : ∀ᶠ n in atTop,
      fiveNodeContinuedTransverseQ
          (orderedCompletionSpectrum hlam data hcard) alpha
          (fiveNodeExternalReturnedCoreRescaled
            (orderedCompletionSpectrum hlam data hcard) lam
            (orderedCompletionRetraction hlam data hcard n)
            data.energy 0) ≤
        fiveNodeCompletionActualContinuedTransverseQ
          hlam data hcard alpha n) :
    ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard alpha n := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let K : Set (FiveNodeExternalReturnPoint κ) :=
    fiveNodeCompletionZeroExternalClusterSet hlam data hcard
  let U : Set (FiveNodeExternalReturnPoint κ) :=
    {p | FiveNodeExternalReturnedTransverseJointRegular
      mu lam data.energy alpha p}
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hcluster :
      (∀ w : Fin 5 → ℝ,
        MapClusterPt w atTop
            (orderedCompletionRetraction hlam data hcard) →
          FiveNodeExternalReturnedTransverseJointRegular
            mu lam data.energy alpha (w, 0)) ∧
        ∀ w : Fin 5 → ℝ,
          MapClusterPt w atTop
              (orderedCompletionRetraction hlam data hcard) →
            ∀ k ∈ threeStepCompletionNeutralIndices data,
              (fderiv ℝ
                (fiveNodeExternalReturnedContinuedTransverseQJoint
                  mu lam data.energy alpha) (w, 0))
                  (fiveNodeExternalJointDirection k) < 0 := by
    rcases hbranchSide with hLower | hUpper
    · simpa only [mu] using
        fiveNodeCompletion_lower_cluster_transverseSlopeLaw_of_positiveOmega
          hlam hblock hnonzero data hcard hfactor hw₀Cluster hw₀pos
            hLower.1 hLower.2
    · simpa only [mu] using
        fiveNodeCompletion_upper_cluster_transverseSlopeLaw_of_positiveOmega
          hlam hblock hnonzero data hcard hfactor hw₀Cluster hw₀pos
            hUpper.1 hUpper.2
  have hKcompact : IsCompact K := by
    simpa only [K] using
      isCompact_fiveNodeCompletionZeroExternalClusterSet
        hlam hnonzero data hcard
  have hKne : K.Nonempty := by
    simpa only [K] using
      fiveNodeCompletionZeroExternalClusterSet_nonempty
        hlam hnonzero data hcard
  have hUopen : IsOpen U := by
    simpa only [U, mu] using
      isOpen_fiveNodeExternalReturnedTransverseJointRegular
        hmu lam data.energy alpha
  have hKU : K ⊆ U := by
    intro p hp
    rcases hp with ⟨w, hw, rfl⟩
    exact hcluster.1 w hw
  have hneg : ∀ p ∈ K,
      ∀ k ∈ threeStepCompletionNeutralIndices data,
        (fderiv ℝ
          (fiveNodeExternalReturnedContinuedTransverseQJoint
            mu lam data.energy alpha) p)
              (fiveNodeExternalJointDirection k) < 0 := by
    intro p hp k hk
    rcases hp with ⟨w, hw, rfl⟩
    exact hcluster.2 w hw k hk
  obtain ⟨delta, k0, L, hdelta, hk0, hL, htubeU,
      htubeNeutral, htubeAll⟩ :=
    ProofProject.IsCompact.exists_cthickening_fiveNodeTransverseQ_joint_derivative_bounds
      hmu lam data.energy alpha hKcompact hKne hneutral hUopen hKU
        (fun p hp ↦ hp) hneg
  have hbox : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Set.Icc 0
        (fiveNodeCompletionActualExternalMass data n k)) →
      (orderedCompletionRetraction hlam data hcard n, Z) ∈
        Metric.cthickening delta K := by
    simpa only [fiveNodeCompletionActualExternalMass, K] using
      data.eventually_externalBox_mem_cluster_cthickening
        hlam hblock hnonzero hcard hdelta
  have hsmooth : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Set.Icc 0
        (fiveNodeCompletionActualExternalMass data n k)) →
      ContDiffAt ℝ 1
        (fun E ↦ fiveNodeContinuedTransverseQ mu alpha
          (fiveNodeExternalReturnedCoreRescaled
            mu lam (orderedCompletionRetraction hlam data hcard n)
              data.energy E)) Z := by
    filter_upwards [hbox] with n hn
    intro Z hZ
    exact
      (contDiffAt_fiveNodeExternalReturnedContinuedTransverseQ_of_jointRegular
        hmu lam (orderedCompletionRetraction hlam data hcard n)
          data.energy alpha (htubeU (hn Z hZ))).of_le (by norm_num)
  have hneutralSlope : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Set.Icc 0
        (fiveNodeCompletionActualExternalMass data n k)) →
      ∀ k ∈ threeStepCompletionNeutralIndices data,
        (fderiv ℝ
          (fun E ↦ fiveNodeContinuedTransverseQ mu alpha
            (fiveNodeExternalReturnedCoreRescaled
              mu lam (orderedCompletionRetraction hlam data hcard n)
                data.energy E)) Z) (Pi.single k 1) ≤ -k0 := by
    filter_upwards [hbox] with n hn
    intro Z hZ k hk
    let p : FiveNodeExternalReturnPoint κ :=
      (orderedCompletionRetraction hlam data hcard n, Z)
    have hp : p ∈ Metric.cthickening delta K := hn Z hZ
    have hreg : FiveNodeExternalReturnedTransverseJointRegular
        mu lam data.energy alpha p := htubeU hp
    rw [← fderiv_fiveNodeExternalReturnedContinuedTransverseQJoint_apply_external_eq_fixed
      hmu lam data.energy alpha (orderedCompletionRetraction hlam data hcard n)
        Z hreg k]
    exact htubeNeutral p hp k hk
  have hallSlope : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Set.Icc 0
        (fiveNodeCompletionActualExternalMass data n k)) →
      ∀ k : κ,
        (fderiv ℝ
          (fun E ↦ fiveNodeContinuedTransverseQ mu alpha
            (fiveNodeExternalReturnedCoreRescaled
              mu lam (orderedCompletionRetraction hlam data hcard n)
                data.energy E)) Z) (Pi.single k 1) ≤ L := by
    filter_upwards [hbox] with n hn
    intro Z hZ k
    let p : FiveNodeExternalReturnPoint κ :=
      (orderedCompletionRetraction hlam data hcard n, Z)
    have hp : p ∈ Metric.cthickening delta K := hn Z hZ
    have hreg : FiveNodeExternalReturnedTransverseJointRegular
        mu lam data.energy alpha p := htubeU hp
    rw [← fderiv_fiveNodeExternalReturnedContinuedTransverseQJoint_apply_external_eq_fixed
      hmu lam data.energy alpha (orderedCompletionRetraction hlam data hcard n)
        Z hreg k]
    exact htubeAll p hp k
  obtain ⟨ell, r, hgap, hpivotIcc, _⟩ :=
    fiveNodeCompletion_exists_selectedCocycleGap_of_positiveOmega
      hlam hblock hnonzero data hcard hfactor hw₀Cluster hw₀pos
  have hside : r < alpha ∨ alpha < ell := by
    rcases hgap with hLower | hUpper
    · exact Or.inl hLower.2.2
    · exact Or.inr hUpper.2.2
  exact
    eventually_nonneg_fiveNodeCompletionActualContinuedTransverseQ_of_finiteBarrier
      hlam hblock hnonzero data hcard hfactor hpivotIcc hside hneutral
        hk0 hL hunforced (by simpa only [mu] using hsmooth)
          (by simpa only [mu] using hneutralSlope)
            (by simpa only [mu] using hallSlope)

/-! ## Collision-safe defining function for the zero-normal sheet -/

/-- The value of the affine factor normal at the current recovered root,
written only in terms of the top two coefficients of the product defect.
Although the formula contains the auxiliary completion root `alpha`, the
next lemma shows that the value itself is independent of that root. -/
def fiveNodeContinuedFactorNormalAtCurrentPivot
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) : ℝ :=
  let R := fiveNodeVirtualCubicProductDefect mu alpha w
  R.coeff 4 +
    (-alpha - (fiveNodeCompletedNodalPolynomial mu alpha).coeff 5) *
      R.coeff 5

/-- The top-coefficient current normal is independent of the auxiliary
sixth root.  This is the ordinary-power continuation through a collision of
that root with either a retained node or a common factor root. -/
theorem fiveNodeContinuedFactorNormalAtCurrentPivot_independent_missingRoot
    (mu w : Fin 5 → ℝ) (alpha beta : ℝ) :
    fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w =
      fiveNodeContinuedFactorNormalAtCurrentPivot mu beta w := by
  let D := Lagrange.nodal Finset.univ mu
  let S := threeStepWeightPolynomial mu w *
    threeStepWeightPolynomial mu (threeStepWeightMap mu w)
  have hD : D.IsMonicOfDegree 5 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simp [D, Lagrange.natDegree_nodal]
  have hDlead : D.coeff 5 = 1 :=
    (Polynomial.isMonicOfDegree_iff D 5).mp hD |>.2
  have hcoeff5 (gamma : ℝ) :
      (fiveNodeCompletedNodalPolynomial mu gamma).coeff 5 =
        D.coeff 4 - gamma := by
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
    have hc := Polynomial.coeff_mul_X_sub_C
      (p := D) (r := gamma) (a := 4)
    simpa [hDlead] using hc
  have hcoeff4 (gamma : ℝ) :
      (fiveNodeCompletedNodalPolynomial mu gamma).coeff 4 =
        D.coeff 3 - D.coeff 4 * gamma := by
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
    simpa using (Polynomial.coeff_mul_X_sub_C
      (p := D) (r := gamma) (a := 3))
  unfold fiveNodeContinuedFactorNormalAtCurrentPivot
    fiveNodeVirtualCubicProductDefect
  dsimp only
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_sub, Polynomial.coeff_sub,
    hcoeff4 alpha, hcoeff5 alpha, hcoeff4 beta, hcoeff5 beta]
  change
    (S.coeff 4 - (D.coeff 3 - D.coeff 4 * alpha)) +
        (-alpha - (D.coeff 4 - alpha)) *
          (S.coeff 5 - (D.coeff 4 - alpha)) =
      (S.coeff 4 - (D.coeff 3 - D.coeff 4 * beta)) +
        (-beta - (D.coeff 4 - beta)) *
          (S.coeff 5 - (D.coeff 4 - beta))
  ring

/-- Collision-safe current-root factor identity.  A separated auxiliary
sixth root may be used in the virtual factor theorem because the preceding
ordinary-power expression is independent of that root.  Consequently no
distinctness condition involving the actual completion root remains. -/
theorem fiveNodeContinuedFactorNormalAtCurrentPivot_eq_pivotDisplacement
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0) :
    fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w =
      threeStepWeightEnergy mu (threeStepWeightMap mu w) *
          fiveNodePivotDisplacement mu w /
        (Lagrange.nodal Finset.univ mu).eval (fiveNodePivot mu w) := by
  let theta := fiveNodePivot mu w
  let M : ℝ := ∑ i : Fin 5, |mu i|
  let beta := M + |theta| + 1
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnode (i : Fin 5) : mu i ≤ M := by
    exact (le_abs_self (mu i)).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (mu j))
        (Finset.mem_univ i))
  have hbetaNode (i : Fin 5) : beta ≠ mu i := by
    apply ne_of_gt
    dsimp only [beta]
    have habs : 0 ≤ |theta| := abs_nonneg _
    linarith [hnode i]
  have hthetaBeta : theta ≠ beta := by
    apply ne_of_lt
    dsimp only [beta]
    have hthetaAbs : theta ≤ |theta| := le_abs_self _
    linarith
  have htop :=
    fiveNodeVirtualFactorNormal_eval_currentPivot_eq_defectTop
      hmu hbetaNode hw
  have hcontinuedVirtual :
      fiveNodeContinuedFactorNormalAtCurrentPivot mu beta w =
        (fiveNodeVirtualFactorNormal mu beta w).eval
          (fiveNodeCurrentRecoveryPivot mu w) := by
    simpa [fiveNodeContinuedFactorNormalAtCurrentPivot] using htop.symm
  calc
    fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w =
        fiveNodeContinuedFactorNormalAtCurrentPivot mu beta w :=
      fiveNodeContinuedFactorNormalAtCurrentPivot_independent_missingRoot
        mu w alpha beta
    _ = (fiveNodeVirtualFactorNormal mu beta w).eval
          (fiveNodeCurrentRecoveryPivot mu w) := hcontinuedVirtual
    _ = (fiveNodeVirtualFactorNormal mu beta w).eval theta := by
      rw [fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw]
    _ = threeStepWeightEnergy mu (threeStepWeightMap mu w) *
          fiveNodePivotDisplacement mu w /
        (Lagrange.nodal Finset.univ mu).eval theta := by
      exact fiveNodeVirtualFactorNormal_eval_currentPivot_eq
        hmu hbetaNode hw heval hthetaBeta

/-- The collision-safe current-root normal cuts out exactly the reciprocal
moment fixed sheet on the positive five-node chart. -/
theorem fiveNodeContinuedFactorNormalAtCurrentPivot_eq_zero_iff_momentNormal
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0) :
    fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w = 0 ↔
      fiveNodeMomentNormal mu w (fiveNodePivot mu w) = 0 := by
  let v := threeStepWeightMap mu w
  let theta := fiveNodePivot mu w
  let D := Lagrange.nodal Finset.univ mu
  let B := fiveNodeMomentCurvature mu w theta
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hgap (i : Fin 5) : mu i - theta ≠ 0 := by
    intro hzero
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile hmu hw i
    change v i = _ at hprofile
    rw [show mu i - fiveNodePivot mu w = mu i - theta by rfl,
      hzero] at hprofile
    norm_num at hprofile
    exact (hv i).ne' hprofile
  have hD : D.eval theta ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact (sub_ne_zero.mp (hgap i)).symm
  have hB : 0 < B := by
    have hterm (i : Fin 5) : 0 < w i / (mu i - theta) ^ 2 :=
      div_pos (hw i) (sq_pos_of_ne_zero (hgap i))
    dsimp [B, fiveNodeMomentCurvature]
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le)
        (Finset.mem_univ 0))
  rw [fiveNodeContinuedFactorNormalAtCurrentPivot_eq_pivotDisplacement
    hmu alpha hw heval]
  change threeStepWeightEnergy mu v *
      (fiveNodeMomentNormal mu w theta / B) / D.eval theta = 0 ↔
    fiveNodeMomentNormal mu w theta = 0
  simp [hJ.ne', hB.ne', hD]

/-- In particular, vanishing of the collision-safe current normal gives an
exact two-block fixed point, including when the auxiliary completion root
collides with a retained node or with a common cubic root. -/
theorem fiveNode_threeStepWeightReturn_eq_self_of_currentFactorNormal_eq_zero
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hnormal : fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w = 0) :
    threeStepWeightReturn mu w = w := by
  apply fiveNode_threeStepWeightReturn_eq_self_of_momentNormal_eq_zero
    hmu hw hsum heval
  exact
    (fiveNodeContinuedFactorNormalAtCurrentPivot_eq_zero_iff_momentNormal
      hmu alpha hw heval).1 hnormal

/-- The zero-external transverse increment vanishes identically on the
collision-safe fixed sheet.  This is the base-value part of the unforced
Taylor argument and does not require the auxiliary completion root to be
separated from a retained node or from a common cubic root. -/
theorem fiveNodeContinuedTransverseQ_return_eq_self_of_currentFactorNormal_eq_zero
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hnormal : fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w = 0) :
    fiveNodeContinuedTransverseQ mu alpha
        (threeStepWeightReturn mu w) =
      fiveNodeContinuedTransverseQ mu alpha w := by
  rw [fiveNode_threeStepWeightReturn_eq_self_of_currentFactorNormal_eq_zero
    hmu alpha hw hsum heval hnormal]

/-- Exact collision-safe affine two-point relation.  In source notation,
the current normal is `U(theta) = -a`, the missing-root continuation is
`U(alpha) = -g e`, and the degree-five product defect is their affine
slope. -/
theorem fiveNodeContinuedFactorNormalAtMissingRoot_eq_current_add_gap_mul_defectTop
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) :
    let R := fiveNodeVirtualCubicProductDefect mu alpha w
    fiveNodeContinuedFactorNormalAtMissingRoot mu alpha w =
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w +
        (alpha - fiveNodeCurrentRecoveryPivot mu w) * R.coeff 5 := by
  dsimp only
  unfold fiveNodeContinuedFactorNormalAtMissingRoot
    fiveNodeContinuedFactorNormalAtCurrentPivot
  dsimp only
  ring

/-- Consequently the adapted transverse coordinate is the signed sum of
the current normal divided by the root gap and the degree-five defect. -/
theorem fiveNodeContinuedTransverseQ_eq_currentNormal_and_defectTop
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ)
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w) :
    let g := alpha - fiveNodeCurrentRecoveryPivot mu w
    let R := fiveNodeVirtualCubicProductDefect mu alpha w
    fiveNodeContinuedTransverseQ mu alpha w =
      Real.sign g *
        (-fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w / g -
          R.coeff 5) := by
  dsimp only
  rw [fiveNodeContinuedTransverseQ, fiveNodeContinuedTransverseE,
    fiveNodeContinuedFactorNormalAtMissingRoot_eq_current_add_gap_mul_defectTop]
  have hg : alpha - fiveNodeCurrentRecoveryPivot mu w ≠ 0 :=
    sub_ne_zero.mpr hgap
  field_simp [hg]
  <;> ring

/-- At zero external mass the rescaled core is only a positive common
multiple of the two-block five-node return. The continued
transverse coordinate is scale invariant, so the unforced value used by
the finite barrier is exactly the value at that return. -/
theorem fiveNodeContinuedTransverseQ_externalReturnedCoreRescaled_zero_eq_return
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {mu w : Fin 5 → ℝ} (eta : κ → ℝ) {C0 alpha : ℝ}
    (hmu : Function.Injective mu)
    (hw : ∀ i, 0 < w i) (hC0 : C0 ≠ 0)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hevalMap : ∀ i,
      threeStepWeightEval mu (threeStepWeightMap mu w) (mu i) ≠ 0) :
    fiveNodeContinuedTransverseQ mu alpha
        (fiveNodeExternalReturnedCoreRescaled mu eta w C0 0) =
      fiveNodeContinuedTransverseQ mu alpha
        (threeStepWeightReturn mu w) := by
  let v := threeStepWeightMap mu w
  let wplus := threeStepWeightReturn mu w
  let H := threeStepWeightEnergy mu w
  let J := threeStepWeightEnergy mu v
  let c := (C0 ^ 2)⁻¹ * (H * J)
  have hH : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < J := by
    simpa [J, v] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdetMap : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hraw (i : Fin 5) :
      0 < threeStepUnnormalizedNextWeight mu w i := by
    exact mul_pos (hw i) (sq_pos_of_ne_zero (by
      simpa only [threeStepWeightPolynomial_eval] using heval i))
  have hdetRaw : (finiteMomentGram 3 mu
      (threeStepUnnormalizedNextWeight mu w)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hraw
  have hcore :
      fiveNodeExternalReturnedCoreRescaled mu eta w C0 0 =
        fun i ↦ c * wplus i := by
    simpa [c, H, J, v, wplus] using
      fiveNodeExternalReturnedCoreRescaled_zero_eq_mul_return
        eta hH.ne' hdetMap hdetRaw hJ.ne'
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hC0))
      (mul_pos hH hJ)
  have hwplus (i : Fin 5) : 0 < wplus i := by
    dsimp [wplus, threeStepWeightReturn]
    exact threeStepWeightMap_pos (hv i) (hevalMap i) hJ
  have hdetPlus : (finiteMomentGram 3 mu wplus).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hwplus
  have hdetScaled : (finiteMomentGram 3 mu
      (fun i ↦ c * wplus i)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu
      (fun i ↦ mul_pos hc (hwplus i))
  have henergyPlus : threeStepWeightEnergy mu wplus ≠ 0 :=
    (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hwplus).ne'
  rw [hcore]
  exact fiveNodeContinuedTransverseQ_const_mul
    hc.ne' hdetPlus hdetScaled henergyPlus

/-- Actual-tail form of the preceding identity.  After the standard
three-phase nonvanishing tail, the `hunforced` premise of the finite barrier
contains no external-return normalization at all. -/
theorem eventually_fiveNodeCompletion_zeroExternalContinuedTransverseQ_eq_return
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (alpha : ℝ) :
    ∀ᶠ n in atTop,
      fiveNodeContinuedTransverseQ
          (orderedCompletionSpectrum hlam data hcard) alpha
          (fiveNodeExternalReturnedCoreRescaled
            (orderedCompletionSpectrum hlam data hcard) lam
            (orderedCompletionRetraction hlam data hcard n)
            data.energy 0) =
        fiveNodeContinuedTransverseQ
          (orderedCompletionSpectrum hlam data hcard) alpha
          (threeStepWeightReturn
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard n)) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard n i
  filter_upwards
      [data.eventually_ordered_retraction_current_map_eval_ne_zero
        hlam hblock hcard] with n hn
  simpa only [mu, w] using
    fiveNodeContinuedTransverseQ_externalReturnedCoreRescaled_zero_eq_return
      (eta := lam) (alpha := alpha) hmu (hw n) data.energy_pos.ne'
        hn.1 hn.2

/-! ## Collision-safe zero-external first jet -/

/-- On a positive five-node fixed sheet, the affine-normal coefficient
increment of the two-block return has zero first derivative in every
probability-tangent direction. This is the virtual-face specialization of
the collision-regular first-jet identity; in particular it has no
coprimality premise, so common cubic roots are allowed. -/
theorem fiveNodeVirtualFactorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero
    {mu w z : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hzsum : ∑ i : Fin 5, z i = 0)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w)) :
    (fderiv ℝ (fun v ↦
      (fun j : Fin 2 ↦
        (fiveNodeVirtualFactorNormal mu alpha
          (threeStepWeightReturn mu v)).coeff (j : ℕ)) -
      (fun j : Fin 2 ↦
        (fiveNodeVirtualFactorNormal mu alpha v).coeff (j : ℕ))) w) z = 0 := by
  let lam6 := fiveNodeVirtualSpectrum mu alpha
  let w6 := fiveNodeVirtualWeight w
  let z6 := fiveNodeVirtualWeight z
  let embed : (Fin 5 → ℝ) → (Fin 6 → ℝ) := fiveNodeVirtualWeight
  let G6 : (Fin 6 → ℝ) → (Fin 2 → ℝ) := fun v ↦
    sixNodeExplicitFactorNormalCoefficients lam6
        (threeStepWeightReturn lam6 v) -
      sixNodeExplicitFactorNormalCoefficients lam6 v
  let G5 : (Fin 5 → ℝ) → (Fin 2 → ℝ) := fun v ↦
    (fun j : Fin 2 ↦
      (fiveNodeVirtualFactorNormal mu alpha
        (threeStepWeightReturn mu v)).coeff (j : ℕ)) -
    (fun j : Fin 2 ↦
      (fiveNodeVirtualFactorNormal mu alpha v).coeff (j : ℕ))
  have hlam6 : Function.Injective lam6 :=
    fiveNodeVirtualSpectrum_injective hmu halpha
  have hw6 : ∀ i, 0 ≤ w6 i := by
    intro i
    cases i using Fin.lastCases with
    | last =>
        change 0 ≤ fiveNodeVirtualWeight w (Fin.last 5)
        rw [fiveNodeVirtualWeight_last]
    | cast i => simpa [w6] using (hw i).le
  have hzeroTangent : ∀ i, w6 i = 0 → z6 i = 0 := by
    intro i hi
    cases i using Fin.lastCases with
    | last =>
        change fiveNodeVirtualWeight z (Fin.last 5) = 0
        exact fiveNodeVirtualWeight_last z
    | cast i =>
        exfalso
        exact (hw i).ne' (by simpa [w6] using hi)
  have hsum6 : ∑ i : Fin 6, w6 i = 1 := by
    rw [Fin.sum_univ_castSucc]
    rw [show w6 (Fin.last 5) = 0 by
      exact fiveNodeVirtualWeight_last w, add_zero]
    simpa [w6] using hsum
  have hzsum6 : ∑ i : Fin 6, z6 i = 0 := by
    rw [Fin.sum_univ_castSucc]
    rw [show z6 (Fin.last 5) = 0 by
      exact fiveNodeVirtualWeight_last z, add_zero]
    simpa [z6] using hzsum
  have hHpos : 0 < threeStepWeightEnergy lam6 w6 := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hdet : (finiteMomentGram 3 lam6 w6).det ≠ 0 := by
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  let v := threeStepWeightMap mu w
  have heval (i : Fin 5) : threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun P : ℝ[X] ↦ P.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul],
      zero_add] at hnode
    rw [show (threeStepWeightPolynomial mu w).eval (mu i) =
        threeStepWeightEval mu w (mu i) by
      exact threeStepWeightPolynomial_eval mu w (mu i), hi, zero_mul] at hnode
    exact (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw).ne'
      hnode.symm
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i)
      (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw)
  have hJpos : 0 < threeStepWeightEnergy lam6
      (threeStepWeightMap lam6 w6) := by
    rw [threeStepWeightMap_fiveNodeVirtualWeight]
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdetNext : (finiteMomentGram 3 lam6
      (threeStepWeightMap lam6 w6)).det ≠ 0 := by
    rw [threeStepWeightMap_fiveNodeVirtualWeight]
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hfixed6 : sixNodeCanonicalCubic lam6 w6 *
        sixNodeCanonicalCubic lam6 (threeStepWeightMap lam6 w6) =
      sixNodeNodalPolynomial lam6 +
        Polynomial.C (threeStepWeightEnergy lam6 w6) := by
    rw [sixNodeCanonicalCubic_fiveNodeVirtualWeight,
      sixNodeCanonicalCubic_map_fiveNodeVirtualWeight,
      sixNodeNodalPolynomial_fiveNodeVirtualSpectrum]
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    simpa [fiveNodeCompletedNodalPolynomial_eq_lagrange] using hfixed
  have hG6zero : (fderiv ℝ G6 w6) z6 = 0 := by
    simpa only [G6, lam6] using
      sixNode_factorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero_of_regular_nonnegativeFixedSheet
        hlam6 hw6 hzeroTangent hsum6 hzsum6 hdet hHpos hdetNext hJpos hfixed6
  have hG5eq : G5 = G6 ∘ embed := by
    funext x
    funext j
    change
      (fiveNodeVirtualFactorNormal mu alpha
          (threeStepWeightReturn mu x)).coeff (j : ℕ) -
        (fiveNodeVirtualFactorNormal mu alpha x).coeff (j : ℕ) =
      (sixNodeExplicitFactorNormal lam6
          (threeStepWeightReturn lam6 (fiveNodeVirtualWeight x))).coeff
          (j : ℕ) -
        (sixNodeExplicitFactorNormal lam6
          (fiveNodeVirtualWeight x)).coeff (j : ℕ)
    rw [show threeStepWeightReturn lam6 (fiveNodeVirtualWeight x) =
        fiveNodeVirtualWeight (threeStepWeightReturn mu x) by
      simp only [threeStepWeightReturn]
      rw [threeStepWeightMap_fiveNodeVirtualWeight,
        threeStepWeightMap_fiveNodeVirtualWeight]]
    rfl
  let embedL : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fiveNodeVirtualWeight
      map_add' := by
        intro x y
        funext i
        cases i using Fin.lastCases with
        | last => simp only [fiveNodeVirtualWeight_last, Pi.add_apply, add_zero]
        | cast i => simp only [fiveNodeVirtualWeight_castSucc, Pi.add_apply]
      map_smul' := by
        intro c x
        funext i
        cases i using Fin.lastCases with
        | last => simp only [fiveNodeVirtualWeight_last, Pi.smul_apply, smul_zero]
        | cast i =>
            simp only [fiveNodeVirtualWeight_castSucc, Pi.smul_apply,
              RingHom.id_apply] }
  let embedC : (Fin 5 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
    LinearMap.toContinuousLinearMap embedL
  have hembedCoe : embed = embedC := by
    rfl
  have hembedDiff : DifferentiableAt ℝ embed w := by
    rw [hembedCoe]
    exact embedC.differentiableAt
  have hembedDeriv : (fderiv ℝ embed w) z = z6 := by
    rw [hembedCoe, embedC.fderiv]
    rfl
  have hG6diff : DifferentiableAt ℝ G6 w6 := by
    let R6 : (Fin 6 → ℝ) → (Fin 6 → ℝ) :=
      threeStepWeightReturn lam6
    let UC6 : (Fin 6 → ℝ) → (Fin 2 → ℝ) :=
      sixNodeExplicitFactorNormalCoefficients lam6
    have hR6 : DifferentiableAt ℝ R6 w6 :=
      (contDiffAt_threeStepWeightReturn lam6 hdet hHpos.ne'
        hdetNext hJpos.ne').differentiableAt (by simp [R6])
    have hreturn6 : R6 w6 = w6 := by
      simpa [R6] using
        threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
          hlam6 hdet hHpos.ne' hdetNext hJpos.ne' hfixed6
    have hUC6 : DifferentiableAt ℝ UC6 w6 := by
      rw [differentiableAt_pi]
      intro j
      exact (contDiffAt_sixNodeExplicitFactorNormal_coeff
        hlam6 hdet hHpos.ne' hdetNext j).differentiableAt (by simp [UC6])
    have hUC6R : DifferentiableAt ℝ (UC6 ∘ R6) w6 := by
      have hout : DifferentiableAt ℝ UC6 (R6 w6) := by
        rw [hreturn6]
        exact hUC6
      exact hout.comp w6 hR6
    change DifferentiableAt ℝ ((UC6 ∘ R6) - UC6) w6
    exact hUC6R.sub hUC6
  change (fderiv ℝ G5 w) z = 0
  rw [hG5eq]
  have hchain := congrArg (fun L ↦ L z)
    (fderiv_comp w hG6diff hembedDiff)
  rw [ContinuousLinearMap.comp_apply, hembedDeriv,
    show embed w = w6 by rfl, hG6zero] at hchain
  exact hchain

/-! ## Collision-safe five-node return cubic jet -/

/-- The exact five-node fixed factorization already forces the two-block weight return to fix the base weight. This direct proof only uses
the two energy denominators, so it remains valid when the completion root is
retained and when the two canonical cubics have a common root. -/
theorem fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
    {mu w : Fin 5 → ℝ} {alpha : ℝ}
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (henergyNext :
      threeStepWeightEnergy mu (threeStepWeightMap mu w) ≠ 0)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w)) :
    threeStepWeightReturn mu w = w := by
  let P := threeStepWeightPolynomial mu w
  let Q := threeStepWeightPolynomial mu (threeStepWeightMap mu w)
  let H := threeStepWeightEnergy mu w
  let J := threeStepWeightEnergy mu (threeStepWeightMap mu w)
  have hprod (i : Fin 5) : P.eval (mu i) * Q.eval (mu i) = H := by
    have hi := congrArg (fun R : ℝ[X] ↦ R.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hi
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul,
        Lagrange.eval_nodal_at_node (Finset.mem_univ i), zero_mul],
      zero_add] at hi
    simpa only [P, Q, H] using hi
  have hJ : J = H := by
    unfold J threeStepWeightEnergy cubicMonicEnergy
    calc
      (∑ i : Fin 5,
          threeStepWeightMap mu w i *
            generalMonicEval 3
              (generalMonicCoefficients 3 mu
                (threeStepWeightMap mu w)) (mu i) ^ 2) =
          ∑ i : Fin 5,
            (w i * P.eval (mu i) ^ 2 / H) * Q.eval (mu i) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [threeStepWeightMap, P, Q, H,
                threeStepWeightPolynomial_eval, threeStepWeightEval]
      _ = ∑ i : Fin 5,
            w i * (P.eval (mu i) * Q.eval (mu i)) ^ 2 / H := by
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = ∑ i : Fin 5, w i * H := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hprod i]
              field_simp [show H ≠ 0 by simpa [H] using henergy]
      _ = H := by rw [← Finset.sum_mul, hsum, one_mul]
  funext i
  unfold threeStepWeightReturn
  rw [threeStepWeightMap]
  rw [show threeStepWeightEnergy mu (threeStepWeightMap mu w) = J by rfl,
    hJ]
  rw [show threeStepWeightMap mu w i =
      w i * P.eval (mu i) ^ 2 / H by
    simp [threeStepWeightMap, P, H, threeStepWeightPolynomial_eval],
    show threeStepWeightEval mu (threeStepWeightMap mu w) (mu i) =
        Q.eval (mu i) by
      exact (threeStepWeightPolynomial_eval
        mu (threeStepWeightMap mu w) (mu i)).symm]
  calc
    w i * P.eval (mu i) ^ 2 / H * Q.eval (mu i) ^ 2 / H =
        w i * (P.eval (mu i) * Q.eval (mu i)) ^ 2 / H ^ 2 := by ring
    _ = w i * H ^ 2 / H ^ 2 := by rw [hprod i]
    _ = w i := by field_simp [show H ≠ 0 by simpa [H] using henergy]

/-- The intermediate cubic energy agrees with the incoming energy on every
regular five-node fixed sheet.  The proof only evaluates the fixed product
at the five retained nodes, so it remains valid at completion-root and
common-factor collisions. -/
theorem fiveNode_threeStepWeightEnergy_map_eq_of_regular_fixedSheet
    {mu w : Fin 5 → ℝ} {alpha : ℝ}
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w)) :
    threeStepWeightEnergy mu (threeStepWeightMap mu w) =
      threeStepWeightEnergy mu w := by
  let P := threeStepWeightPolynomial mu w
  let Q := threeStepWeightPolynomial mu (threeStepWeightMap mu w)
  let H := threeStepWeightEnergy mu w
  have hprod (i : Fin 5) : P.eval (mu i) * Q.eval (mu i) = H := by
    have hi := congrArg (fun R : ℝ[X] ↦ R.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hi
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul,
        Lagrange.eval_nodal_at_node (Finset.mem_univ i), zero_mul],
      zero_add] at hi
    simpa only [P, Q, H] using hi
  unfold threeStepWeightEnergy cubicMonicEnergy
  calc
    (∑ i : Fin 5,
        threeStepWeightMap mu w i *
          generalMonicEval 3
            (generalMonicCoefficients 3 mu
              (threeStepWeightMap mu w)) (mu i) ^ 2) =
        ∑ i : Fin 5,
          (w i * P.eval (mu i) ^ 2 / H) * Q.eval (mu i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [threeStepWeightMap, P, Q, H,
              threeStepWeightPolynomial_eval, threeStepWeightEval]
    _ = ∑ i : Fin 5,
          w i * (P.eval (mu i) * Q.eval (mu i)) ^ 2 / H := by
            apply Finset.sum_congr rfl
            intro i _
            ring
    _ = ∑ i : Fin 5, w i * H := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hprod i]
            field_simp [show H ≠ 0 by simpa [H] using henergy]
    _ = H := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Double orthogonality makes the returning canonical cubic have the same
first variation as the incoming cubic at every regular five-node fixed
sheet.  Unlike the virtual-six-node proof, the statement has no condition on
the missing root and no resultant hypothesis. -/
theorem fiveNode_cubicVariation_twoStep_eq_of_regular_fixedSheet
    {mu w z : Fin 5 → ℝ} {alpha : ℝ}
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy mu (threeStepWeightMap mu w) ≠ 0)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w)) :
    threeStepWeightPolynomialVariation mu w
        ((fderiv ℝ (threeStepWeightReturn mu) w) z) =
      threeStepWeightPolynomialVariation mu w z := by
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  let W₁ : ℝ → Fin 5 → ℝ := fun s ↦
    threeStepWeightMap mu (line s)
  let W₂ : ℝ → Fin 5 → ℝ := fun s ↦
    threeStepWeightReturn mu (line s)
  let A₀ : Fin 5 → ℝ → ℝ := fun i s ↦
    (threeStepWeightPolynomial mu (line s)).eval (mu i)
  let A₁ : Fin 5 → ℝ → ℝ := fun i s ↦
    (threeStepWeightPolynomial mu (W₁ s)).eval (mu i)
  let A₂ : Fin 5 → ℝ → ℝ := fun i s ↦
    (threeStepWeightPolynomial mu (W₂ s)).eval (mu i)
  let H₀ : ℝ → ℝ := fun s ↦ threeStepWeightEnergy mu (line s)
  let H₁ : ℝ → ℝ := fun s ↦ threeStepWeightEnergy mu (W₁ s)
  let z₂ := (fderiv ℝ (threeStepWeightReturn mu) w) z
  let p₀ := threeStepWeightPolynomialVariation mu w z
  let p₂ := threeStepWeightPolynomialVariation mu w z₂
  have hreturn : threeStepWeightReturn mu w = w :=
    fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
      henergy henergyNext hsum hfixed
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hlineTendsto : Tendsto line (nhds 0) (nhds w) := by
    simpa [line] using hline.continuousAt.tendsto
  have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap mu) w :=
    contDiffAt_threeStepWeightMap mu hdet henergy
  have hreturnDiff : ContDiffAt ℝ ⊤ (threeStepWeightReturn mu) w :=
    contDiffAt_threeStepWeightReturn mu hdet henergy hdetNext henergyNext
  let z₁ := (fderiv ℝ (threeStepWeightMap mu) w) z
  have hW₁ : HasDerivAt W₁ z₁ 0 := by
    have hc := hmap.differentiableAt (by simp)
      |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line])
    simpa [W₁, z₁, Function.comp_def] using hc
  have hW₂ : HasDerivAt W₂ z₂ 0 := by
    have hc := hreturnDiff.differentiableAt (by simp)
      |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line])
    simpa [W₂, z₂, Function.comp_def] using hc
  have hline0 : line 0 = w := by
    funext i
    simp [line]
  have hW₁Tendsto : Tendsto W₁ (nhds 0)
      (nhds (threeStepWeightMap mu w)) := by
    simpa [W₁, hline0] using hW₁.continuousAt.tendsto
  have hW₂Tendsto : Tendsto W₂ (nhds 0) (nhds w) := by
    simpa [W₂, hline0, hreturn] using hW₂.continuousAt.tendsto
  have hdet₀ : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 mu (line s)).det ≠ 0 := by
    have ht :=
      (contDiff_finiteMomentGram_det 3 mu).continuous.continuousAt.tendsto.comp
        hlineTendsto
    exact ht.eventually (eventually_ne_nhds hdet)
  have henergy₀ : ∀ᶠ s in nhds (0 : ℝ), H₀ s ≠ 0 := by
    have ht :=
      (contDiffAt_threeStepWeightEnergy mu hdet).continuousAt.tendsto.comp
        hlineTendsto
    simpa [H₀] using ht.eventually (eventually_ne_nhds henergy)
  have hdet₁ : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 mu (W₁ s)).det ≠ 0 := by
    have ht :=
      (contDiff_finiteMomentGram_det 3 mu).continuous.continuousAt.tendsto.comp
        hW₁Tendsto
    exact ht.eventually (eventually_ne_nhds hdetNext)
  have henergy₁ : ∀ᶠ s in nhds (0 : ℝ), H₁ s ≠ 0 := by
    have ht :=
      (contDiffAt_threeStepWeightEnergy mu hdetNext).continuousAt.tendsto.comp
        hW₁Tendsto
    simpa [H₁] using ht.eventually (eventually_ne_nhds henergyNext)
  have hdet₂ : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 mu (W₂ s)).det ≠ 0 := by
    have ht :=
      (contDiff_finiteMomentGram_det 3 mu).continuous.continuousAt.tendsto.comp
        hW₂Tendsto
    exact ht.eventually (eventually_ne_nhds hdet)
  let lhs : Fin 3 → ℝ → ℝ := fun j ↦
    ∑ i : Fin 5, fun s ↦
      W₂ s i * (A₂ i s - A₀ i s) * mu i ^ (j : ℕ)
  let inner : Fin 3 → ℝ → ℝ := fun j ↦
    ∑ i : Fin 5, fun s ↦
      line s i * A₀ i s * mu i ^ (j : ℕ) *
        (A₀ i s * A₁ i s - H₁ s) ^ 2
  let rhs : Fin 3 → ℝ → ℝ := fun j ↦
    (fun s ↦ -(H₀ s * H₁ s)⁻¹) * inner j
  have heq (j : Fin 3) : lhs j =ᶠ[nhds 0] rhs j := by
    filter_upwards [hdet₀, henergy₀, hdet₁, henergy₁, hdet₂] with
      s hd₀ hE₀ hd₁ hE₁ hd₂
    have horth₀ (q : Fin 3) :=
      generalMonicCoefficients_orthogonal 3 mu (line s) hd₀ q
    have horth₁ (q : Fin 3) :=
      generalMonicCoefficients_orthogonal 3 mu (W₁ s) hd₁ q
    have horth₂ (q : Fin 3) :=
      generalMonicCoefficients_orthogonal 3 mu (W₂ s) hd₂ q
    have hupdate₀ (i : Fin 5) :
        W₁ s i = line s i * A₀ i s ^ 2 / H₀ s := by
      simp [W₁, A₀, H₀, threeStepWeightMap,
        threeStepWeightPolynomial_eval]
    have hupdate₁ (i : Fin 5) :
        W₂ s i = W₁ s i * A₁ i s ^ 2 / H₁ s := by
      simp [W₁, W₂, A₁, H₁, threeStepWeightReturn,
        threeStepWeightMap, threeStepWeightPolynomial_eval]
    have horth₀' : ∑ i, line s i * A₀ i s *
        mu i ^ (j : ℕ) = 0 := by
      simpa [A₀, threeStepWeightPolynomial_eval, threeStepWeightEval] using
        horth₀ j
    have horth₁' : ∑ i, W₁ s i * A₁ i s *
        mu i ^ (j : ℕ) = 0 := by
      simpa [A₁, threeStepWeightPolynomial_eval, threeStepWeightEval] using
        horth₁ j
    have horth₂' : ∑ i, W₂ s i * A₂ i s *
        mu i ^ (j : ℕ) = 0 := by
      simpa [A₂, threeStepWeightPolynomial_eval, threeStepWeightEval] using
        horth₂ j
    have hdouble := general_double_orthogonality
      (w₀ := line s) (w₁ := W₁ s) (w₂ := W₂ s)
      (p₀ := fun i ↦ A₀ i s) (p₁ := fun i ↦ A₁ i s)
      (p₂ := fun i ↦ A₂ i s) (phi := fun i ↦ mu i ^ (j : ℕ))
      (H₀ := H₀ s) (H₁ := H₁ s)
      hupdate₀ hupdate₁ hE₀ hE₁ horth₀' horth₁' horth₂'
    simpa [lhs, rhs, inner, A₀, A₁, A₂, H₀, H₁,
      W₁, W₂, threeStepWeightEval] using hdouble
  have hA₀ (i : Fin 5) : HasDerivAt (A₀ i) (p₀.eval (mu i)) 0 := by
    simpa [A₀, line, p₀] using
      HasDerivAt.fiveNode_threeStepWeightPolynomial_eval
        hline (by simp [line]) hdet (mu i)
  have hA₁diff (i : Fin 5) : DifferentiableAt ℝ (A₁ i) 0 := by
    exact (by
      simpa [A₁, W₁] using
        (HasDerivAt.fiveNode_threeStepWeightPolynomial_eval
          hW₁ (by simp [W₁, line]) hdetNext (mu i)).differentiableAt)
  have hA₂ (i : Fin 5) : HasDerivAt (A₂ i) (p₂.eval (mu i)) 0 := by
    simpa [A₂, W₂, p₂, z₂, hreturn] using
      HasDerivAt.fiveNode_threeStepWeightPolynomial_eval
        hW₂ (by simp [W₂, hline0, hreturn]) hdet (mu i)
  have hW₂diff (i : Fin 5) : DifferentiableAt ℝ (fun s ↦ W₂ s i) 0 :=
    ((hasDerivAt_pi.1 hW₂) i).differentiableAt
  have hH₀diff : DifferentiableAt ℝ H₀ 0 := by
    have hh := (contDiffAt_threeStepWeightEnergy mu hdet).differentiableAt
      (by simp)
    have hc := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line])
    simpa [H₀, Function.comp_def] using hc.differentiableAt
  have hH₁diff : DifferentiableAt ℝ H₁ 0 := by
    have hh := (contDiffAt_threeStepWeightEnergy mu hdetNext).differentiableAt
      (by simp)
    have hc := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hW₁
      (by simp [W₁, line])
    simpa [H₁, Function.comp_def] using hc.differentiableAt
  let P := threeStepWeightPolynomial mu w
  let Q := threeStepWeightPolynomial mu (threeStepWeightMap mu w)
  let H := threeStepWeightEnergy mu w
  have hprod (i : Fin 5) : P.eval (mu i) * Q.eval (mu i) = H := by
    have hi := congrArg (fun R : ℝ[X] ↦ R.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hi
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul,
        Lagrange.eval_nodal_at_node (Finset.mem_univ i), zero_mul],
      zero_add] at hi
    simpa [P, Q, H] using hi
  have hHnext : threeStepWeightEnergy mu (threeStepWeightMap mu w) = H := by
    unfold threeStepWeightEnergy cubicMonicEnergy
    calc
      (∑ i : Fin 5,
          threeStepWeightMap mu w i *
            generalMonicEval 3
              (generalMonicCoefficients 3 mu
                (threeStepWeightMap mu w)) (mu i) ^ 2) =
          ∑ i : Fin 5,
            (w i * P.eval (mu i) ^ 2 / H) * Q.eval (mu i) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [threeStepWeightMap, P, Q, H,
                threeStepWeightPolynomial_eval, threeStepWeightEval]
      _ = ∑ i : Fin 5,
            w i * (P.eval (mu i) * Q.eval (mu i)) ^ 2 / H := by
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = ∑ i : Fin 5, w i * H := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hprod i]
              field_simp [show H ≠ 0 by simpa [H] using henergy]
      _ = H := by rw [← Finset.sum_mul, hsum, one_mul]
  have hdefect₀ (i : Fin 5) : A₀ i 0 * A₁ i 0 - H₁ 0 = 0 := by
    simpa [A₀, A₁, H₁, W₁, line, P, Q, H, hHnext] using
      sub_eq_zero.mpr (hprod i)
  have hAreturn₀ (i : Fin 5) : A₂ i 0 - A₀ i 0 = 0 := by
    simp [A₂, A₀, W₂, line, hreturn]
  have hlhs (j : Fin 3) : HasDerivAt (lhs j)
      (∑ i : Fin 5, w i * (p₂.eval (mu i) - p₀.eval (mu i)) *
        mu i ^ (j : ℕ)) 0 := by
    have hterm (i : Fin 5) : HasDerivAt
        (fun s ↦ W₂ s i * (A₂ i s - A₀ i s) *
          mu i ^ (j : ℕ))
        ((deriv (fun s ↦ W₂ s i) 0) *
            (A₂ i 0 - A₀ i 0) * mu i ^ (j : ℕ) +
          W₂ 0 i * (p₂.eval (mu i) - p₀.eval (mu i)) *
            mu i ^ (j : ℕ)) 0 := by
      have hm := (hW₂diff i).hasDerivAt.mul ((hA₂ i).sub (hA₀ i))
      convert hm.mul_const (mu i ^ (j : ℕ)) using 1 <;>
        first | rfl | (simp only [Pi.sub_apply]; ring)
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 5)))
      (fun i _ ↦ hterm i)
    have hsum' : HasDerivAt (lhs j)
        (∑ i : Fin 5,
          ((deriv (fun s ↦ W₂ s i) 0) *
              (A₂ i 0 - A₀ i 0) * mu i ^ (j : ℕ) +
            W₂ 0 i * (p₂.eval (mu i) - p₀.eval (mu i)) *
              mu i ^ (j : ℕ))) 0 := by
      simpa only [lhs] using hsum
    convert hsum' using 1
    apply Finset.sum_congr rfl
    intro i _
    simp [W₂, line, hreturn, hAreturn₀ i]
  have hinner (j : Fin 3) : HasDerivAt (inner j) 0 0 := by
    have hterm (i : Fin 5) : HasDerivAt
        (fun s ↦ line s i * A₀ i s * mu i ^ (j : ℕ) *
          (A₀ i s * A₁ i s - H₁ s) ^ 2) 0 0 := by
      have hlinei : HasDerivAt (fun s ↦ line s i) (z i) 0 :=
        (hasDerivAt_pi.1 hline) i
      have hleft := ((hlinei.mul (hA₀ i)).mul_const
        (mu i ^ (j : ℕ)))
      have hm := (hA₀ i).mul (hA₁diff i).hasDerivAt
      have hdef := hm.sub hH₁diff.hasDerivAt
      have hprod' := hleft.mul (hdef.pow 2)
      convert hprod' using 1 <;>
        first | rfl | simp [hdefect₀ i]
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 5)))
      (fun i _ ↦ hterm i)
    simpa only [inner, Finset.sum_const_zero] using hsum
  have hrhs (j : Fin 3) : HasDerivAt (rhs j) 0 0 := by
    have hHne : H ≠ 0 := by
      simpa [H] using henergy
    have hH₀zero : H₀ 0 = H := by
      simp [H₀, line, H]
    have hH₁zero : H₁ 0 = H := by
      simp [H₁, W₁, line, hHnext]
    have hpref : DifferentiableAt ℝ
        (fun s ↦ -(H₀ s * H₁ s)⁻¹) 0 := by
      exact ((hH₀diff.mul hH₁diff).inv (by
        change H₀ 0 * H₁ 0 ≠ 0
        rw [hH₀zero, hH₁zero]
        exact mul_ne_zero hHne hHne)).neg
    have hprod' := hpref.hasDerivAt.mul (hinner j)
    have hinner₀ : inner j 0 = 0 := by
      simp [inner, hdefect₀]
    have hprod'' : HasDerivAt (rhs j)
        ((deriv (fun s ↦ -(H₀ s * H₁ s)⁻¹) 0) * inner j 0 +
          (-(H₀ 0 * H₁ 0)⁻¹) * 0) 0 := by
      simpa only [rhs] using hprod'
    convert hprod'' using 1
    simp [hinner₀]
  have hmoment (j : Fin 3) :
      ∑ i : Fin 5, w i *
          (p₂.eval (mu i) - p₀.eval (mu i)) * mu i ^ (j : ℕ) = 0 := by
    exact (hlhs j).unique ((hrhs j).congr_of_eventuallyEq (heq j))
  let c : Fin 3 → ℝ := fun j ↦ (p₂ - p₀).coeff (j : ℕ)
  have hcEval (t : ℝ) : lowerPolynomialEval c t = (p₂ - p₀).eval t := by
    simp [lowerPolynomialEval, c, p₂, p₀,
      threeStepWeightPolynomialVariation, Fin.sum_univ_three,
      Polynomial.coeff_X]
    ring
  have hmul : (finiteMomentGram 3 mu w).mulVec c = 0 := by
    funext j
    rw [finiteMomentGram_mulVec]
    simp only [hcEval]
    simpa [Polynomial.eval_sub] using hmoment j
  have hc : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  have hpoly : p₂ - p₀ = 0 := by
    apply Polynomial.ext
    intro n
    by_cases hn : n < 3
    · let j : Fin 3 := ⟨n, hn⟩
      have hj := congrFun hc j
      simpa [c, j] using hj
    · have hp₂deg := threeStepWeightPolynomialVariation_natDegree_le_two
          (lam := mu) (w := w) (z := z₂)
      have hp₀deg := threeStepWeightPolynomialVariation_natDegree_le_two
          (lam := mu) (w := w) (z := z)
      have hp₂zero : p₂.coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          dsimp [p₂]
          omega)
      have hp₀zero : p₀.coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          dsimp [p₀]
          omega)
      simp [Polynomial.coeff_sub, hp₂zero, hp₀zero]
  exact sub_eq_zero.mp hpoly

/-! ## Exact four-node face of the five-node return -/

/-- If one coordinate of a regular five-node weight is zero, then the
two-block cubic return is exactly the identity. This is the
four-node face identity used in the signed endpoint division. The proof is
pure recovery algebra and therefore does not require a factor resultant or
any positivity hypothesis. -/
theorem fiveNode_threeStepWeightReturn_eq_self_of_regular_zeroWeight
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu) (j : Fin 5)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy mu (threeStepWeightMap mu w) ≠ 0)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hzero : w j = 0) :
    threeStepWeightReturn mu w = w := by
  let v := threeStepWeightMap mu w
  let P := threeStepWeightPolynomial mu w
  let Q := threeStepWeightPolynomial mu v
  let H := threeStepWeightEnergy mu w
  let J := threeStepWeightEnergy mu v
  have horthP : ∀ k : Fin 3,
      ∑ i : Fin 5, w i * generalMonicEval 3
          (generalMonicCoefficients 3 mu w) (mu i) *
        mu i ^ (k : ℕ) = 0 :=
    generalMonicCoefficients_orthogonal 3 mu w hdet
  obtain ⟨theta, hrecPraw⟩ :=
    fiveNode_cubic_recovery_exists hmu horthP (by
      simpa [H, threeStepWeightEnergy, cubicMonicEnergy,
        generalMonicEnergy] using henergy)
  have hrecP (i : Fin 5) :
      w i * P.eval (mu i) =
        H * fiveNodeNodalWeight mu i * (mu i - theta) := by
    simpa [P, H, threeStepWeightPolynomial_eval, threeStepWeightEval,
      threeStepWeightEnergy, cubicMonicEnergy, generalMonicEnergy] using
        hrecPraw i
  have htheta : theta = mu j := by
    have hj := hrecP j
    rw [hzero, zero_mul] at hj
    have hc : H * fiveNodeNodalWeight mu j ≠ 0 :=
      mul_ne_zero (by simpa [H] using henergy)
        (fiveNode_nodalWeight_ne_zero hmu j)
    have hgap : mu j - theta = 0 :=
      (mul_eq_zero.mp hj.symm).resolve_left hc
    linarith
  have horthQ : ∀ k : Fin 3,
      ∑ i : Fin 5, v i * generalMonicEval 3
          (generalMonicCoefficients 3 mu v) (mu i) *
        mu i ^ (k : ℕ) = 0 :=
    generalMonicCoefficients_orthogonal 3 mu v hdetNext
  obtain ⟨thetaNext, hrecQraw⟩ :=
    fiveNode_cubic_recovery_exists hmu horthQ (by
      simpa [J, v, threeStepWeightEnergy, cubicMonicEnergy,
        generalMonicEnergy] using henergyNext)
  have hrecQ (i : Fin 5) :
      v i * Q.eval (mu i) =
        J * fiveNodeNodalWeight mu i * (mu i - thetaNext) := by
    simpa [Q, J, threeStepWeightPolynomial_eval, threeStepWeightEval,
      threeStepWeightEnergy, cubicMonicEnergy, generalMonicEnergy] using
        hrecQraw i
  have hzeroV : v j = 0 := by
    simpa [v] using threeStepWeightMap_zero_of_zero (lam := mu) hzero
  have hthetaNext : thetaNext = mu j := by
    have hj := hrecQ j
    rw [hzeroV, zero_mul] at hj
    have hc : J * fiveNodeNodalWeight mu j ≠ 0 :=
      mul_ne_zero (by simpa [J, v] using henergyNext)
        (fiveNode_nodalWeight_ne_zero hmu j)
    have hgap : mu j - thetaNext = 0 :=
      (mul_eq_zero.mp hj.symm).resolve_left hc
    linarith
  have hprod (i : Fin 5) (hi : i ≠ j) :
      P.eval (mu i) * Q.eval (mu i) = J := by
    have hgap : mu i - mu j ≠ 0 := sub_ne_zero.mpr (hmu.ne hi)
    have hc : fiveNodeNodalWeight mu i * (mu i - mu j) ≠ 0 :=
      mul_ne_zero (fiveNode_nodalWeight_ne_zero hmu i) hgap
    have hleft :
        v i * Q.eval (mu i) =
          fiveNodeNodalWeight mu i * (mu i - mu j) *
            (P.eval (mu i) * Q.eval (mu i)) := by
      calc
        v i * Q.eval (mu i) =
            (w i * P.eval (mu i) ^ 2 / H) * Q.eval (mu i) := by
          simp [v, P, H, threeStepWeightMap,
            threeStepWeightPolynomial_eval]
        _ = (w i * P.eval (mu i)) * P.eval (mu i) *
              Q.eval (mu i) / H := by ring
        _ = (H * fiveNodeNodalWeight mu i * (mu i - mu j)) *
              P.eval (mu i) * Q.eval (mu i) / H := by
          rw [hrecP i, htheta]
        _ = fiveNodeNodalWeight mu i * (mu i - mu j) *
              (P.eval (mu i) * Q.eval (mu i)) := by
          field_simp [show H ≠ 0 by simpa [H] using henergy]
    have hright :
        v i * Q.eval (mu i) =
          fiveNodeNodalWeight mu i * (mu i - mu j) * J := by
      rw [hrecQ i, hthetaNext]
      ring
    apply (mul_left_cancel₀ hc)
    rw [← hleft, hright]
  have hprofile (i : Fin 5) :
      threeStepWeightReturn mu w i = J / H * w i := by
    by_cases hi : i = j
    · subst i
      change threeStepWeightMap mu v j = J / H * w j
      rw [hzero, mul_zero]
      exact threeStepWeightMap_zero_of_zero hzeroV
    · unfold threeStepWeightReturn
      rw [show threeStepWeightMap mu w = v by rfl]
      rw [show threeStepWeightMap mu v i =
          v i * Q.eval (mu i) ^ 2 / J by
        simp [threeStepWeightMap, Q, J,
          threeStepWeightPolynomial_eval]]
      rw [show v i = w i * P.eval (mu i) ^ 2 / H by
        simp [v, P, H, threeStepWeightMap,
          threeStepWeightPolynomial_eval]]
      calc
        w i * P.eval (mu i) ^ 2 / H * Q.eval (mu i) ^ 2 / J =
            w i * (P.eval (mu i) * Q.eval (mu i)) ^ 2 /
              (H * J) := by ring
        _ = w i * J ^ 2 / (H * J) := by rw [hprod i hi]
        _ = J / H * w i := by
          field_simp [show H ≠ 0 by simpa [H] using henergy,
            show J ≠ 0 by simpa [J, v] using henergyNext]
  have hratio : J / H = 1 := by
    have hreturnSum : ∑ i : Fin 5, threeStepWeightReturn mu w i = 1 := by
      simpa [threeStepWeightReturn, v] using
        threeStepWeightMap_sum henergyNext
    calc
      J / H = J / H * (∑ i : Fin 5, w i) := by rw [hsum, mul_one]
      _ = ∑ i : Fin 5, threeStepWeightReturn mu w i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simpa [mul_comm] using (hprofile i).symm
      _ = 1 := hreturnSum
  funext i
  rw [hprofile i, hratio, one_mul]

/-! ## Collision-safe affine factor identity on the five-node face -/

/-- The whole affine completion normal, continued through a collision of the
auxiliary completion root with a retained node.  This is the same top
quotient that defines the virtual six-node normal off the collision locus,
but its formula only uses ordinary polynomial coefficients. -/
def fiveNodeContinuedFactorNormalPolynomial
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) : ℝ[X] :=
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let D := fiveNodeCompletedNodalPolynomial mu alpha
  let K := (X - C theta) * (X - C alpha)
  let R := fiveNodeVirtualCubicProductDefect mu alpha w
  sixNodeMonicSexticAffineTopQuotient D (K * R)

/-- The cubic product defect has degree at most five, including at every
missing-root or common-factor collision. -/
theorem fiveNodeVirtualCubicProductDefect_natDegree_le_five
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) :
    (fiveNodeVirtualCubicProductDefect mu alpha w).natDegree ≤ 5 := by
  let P := threeStepWeightPolynomial mu w
  let Q := threeStepWeightPolynomial mu (threeStepWeightMap mu w)
  let D := fiveNodeCompletedNodalPolynomial mu alpha
  let R := fiveNodeVirtualCubicProductDefect mu alpha w
  have hP : P.IsMonicOfDegree 3 := by
    simpa [P] using threeStepWeightPolynomial_isMonicOfDegree mu w
  have hQ : Q.IsMonicOfDegree 3 := by
    simpa [Q] using
      threeStepWeightPolynomial_isMonicOfDegree mu
        (threeStepWeightMap mu w)
  have hD : D.IsMonicOfDegree 6 := by
    rw [show D = sixNodeNodalPolynomial
        (fiveNodeVirtualSpectrum mu alpha) by
      dsimp only [D]
      calc
        fiveNodeCompletedNodalPolynomial mu alpha =
            Lagrange.nodal Finset.univ mu * (X - C alpha) :=
          fiveNodeCompletedNodalPolynomial_eq_lagrange mu alpha
        _ = sixNodeNodalPolynomial (fiveNodeVirtualSpectrum mu alpha) :=
          (sixNodeNodalPolynomial_fiveNodeVirtualSpectrum mu alpha).symm]
    exact sixNodeNodalPolynomial_isMonicOfDegree _
  have hPQ : (P * Q).IsMonicOfDegree 6 := by
    simpa using hP.mul hQ
  have hlt : R.natDegree < 6 := by
    exact hPQ.natDegree_sub_lt (by omega) hD
  simpa [R, P, Q, D, fiveNodeVirtualCubicProductDefect] using
    (Nat.le_of_lt_succ hlt)

/-- Explicit ordinary-power formula for the continued affine normal. -/
theorem fiveNodeContinuedFactorNormalPolynomial_eq_topDefect
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) :
    let theta := fiveNodeCurrentRecoveryPivot mu w
    let D := fiveNodeCompletedNodalPolynomial mu alpha
    let R := fiveNodeVirtualCubicProductDefect mu alpha w
    fiveNodeContinuedFactorNormalPolynomial mu alpha w =
      C (R.coeff 5) * X +
        C (R.coeff 4 + (-(theta + alpha) - D.coeff 5) * R.coeff 5) := by
  dsimp only
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let D := fiveNodeCompletedNodalPolynomial mu alpha
  let K : ℝ[X] := (X - C theta) * (X - C alpha)
  let R := fiveNodeVirtualCubicProductDefect mu alpha w
  have hK : K.IsMonicOfDegree 2 := by
    exact (Polynomial.isMonicOfDegree_X_sub_one _).mul
      (Polynomial.isMonicOfDegree_X_sub_one _)
  have hR : R.natDegree ≤ 5 := by
    simpa [R] using
      fiveNodeVirtualCubicProductDefect_natDegree_le_five mu alpha w
  obtain ⟨h7, h6⟩ := monicQuadratic_mul_degreeFive_top_coefficients hK hR
  have hK1 : K.coeff 1 = -(theta + alpha) := by
    dsimp only [K]
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    ring
  change sixNodeMonicSexticAffineTopQuotient D (K * R) =
    C (R.coeff 5) * X +
      C (R.coeff 4 + (-(theta + alpha) - D.coeff 5) * R.coeff 5)
  rw [sixNodeMonicSexticAffineTopQuotient, h7, h6, hK1]
  ring

/-- The continued polynomial evaluates to the defined
collision-safe current-root normal. -/
theorem fiveNodeContinuedFactorNormalPolynomial_eval_currentPivot
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) :
    (fiveNodeContinuedFactorNormalPolynomial mu alpha w).eval
        (fiveNodeCurrentRecoveryPivot mu w) =
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w := by
  rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
  unfold fiveNodeContinuedFactorNormalAtCurrentPivot
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

/-- The other endpoint evaluation is the existing collision-safe
missing-root normal. -/
theorem fiveNodeContinuedFactorNormalPolynomial_eval_missingRoot
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) :
    (fiveNodeContinuedFactorNormalPolynomial mu alpha w).eval alpha =
      fiveNodeContinuedFactorNormalAtMissingRoot mu alpha w := by
  rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
  unfold fiveNodeContinuedFactorNormalAtMissingRoot
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

/-- Away from a retained-node collision, the continued polynomial is
the virtual six-node affine factor normal. -/
theorem fiveNodeContinuedFactorNormalPolynomial_eq_virtual
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i) :
    fiveNodeContinuedFactorNormalPolynomial mu alpha w =
      fiveNodeVirtualFactorNormal mu alpha w := by
  symm
  simpa [fiveNodeContinuedFactorNormalPolynomial] using
    (fiveNodeVirtualFactorNormal_eq_affineFactorDefect hmu halpha hw)

/-- Changing the auxiliary completion root shears the continued affine
normal by exactly the corresponding multiple of the current-root factor. -/
theorem fiveNodeContinuedFactorNormalPolynomial_substitution
    (mu : Fin 5 → ℝ) (w : Fin 5 → ℝ) (alpha beta : ℝ) :
    fiveNodeContinuedFactorNormalPolynomial mu alpha w =
      fiveNodeContinuedFactorNormalPolynomial mu beta w +
        C (alpha - beta) *
          (X - C (fiveNodeCurrentRecoveryPivot mu w)) := by
  let D := Lagrange.nodal Finset.univ mu
  let S := threeStepWeightPolynomial mu w *
    threeStepWeightPolynomial mu (threeStepWeightMap mu w)
  have hD : D.IsMonicOfDegree 5 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simp [D, Lagrange.natDegree_nodal]
  have hDlead : D.coeff 5 = 1 :=
    (Polynomial.isMonicOfDegree_iff D 5).mp hD |>.2
  have hcoeff5 (gamma : ℝ) :
      (fiveNodeCompletedNodalPolynomial mu gamma).coeff 5 =
        D.coeff 4 - gamma := by
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
    have hc := Polynomial.coeff_mul_X_sub_C
      (p := D) (r := gamma) (a := 4)
    simpa [hDlead] using hc
  have hcoeff4 (gamma : ℝ) :
      (fiveNodeCompletedNodalPolynomial mu gamma).coeff 4 =
        D.coeff 3 - D.coeff 4 * gamma := by
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
    simpa using (Polynomial.coeff_mul_X_sub_C
      (p := D) (r := gamma) (a := 3))
  rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect,
    fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
  unfold fiveNodeVirtualCubicProductDefect
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_sub, Polynomial.coeff_sub,
    hcoeff4 alpha, hcoeff5 alpha, hcoeff4 beta, hcoeff5 beta]
  change
    C (S.coeff 5 - (D.coeff 4 - alpha)) * X +
          C ((S.coeff 4 - (D.coeff 3 - D.coeff 4 * alpha)) +
            (-(fiveNodeCurrentRecoveryPivot mu w + alpha) -
                (D.coeff 4 - alpha)) *
              (S.coeff 5 - (D.coeff 4 - alpha))) =
      C (S.coeff 5 - (D.coeff 4 - beta)) * X +
          C ((S.coeff 4 - (D.coeff 3 - D.coeff 4 * beta)) +
            (-(fiveNodeCurrentRecoveryPivot mu w + beta) -
                (D.coeff 4 - beta)) *
              (S.coeff 5 - (D.coeff 4 - beta))) +
        C (alpha - beta) *
          (X - C (fiveNodeCurrentRecoveryPivot mu w))
  simp only [map_sub, map_add, map_mul, map_neg]
  ring

/-- The combination `K + U` in the exact factor equation is independent of
the auxiliary completion root. -/
theorem fiveNodeContinuedQuadraticPlusNormal_independent_missingRoot
    (mu : Fin 5 → ℝ) (w : Fin 5 → ℝ) (alpha beta : ℝ) :
    (X - C (fiveNodeCurrentRecoveryPivot mu w)) * (X - C alpha) +
        fiveNodeContinuedFactorNormalPolynomial mu alpha w =
      (X - C (fiveNodeCurrentRecoveryPivot mu w)) * (X - C beta) +
        fiveNodeContinuedFactorNormalPolynomial mu beta w := by
  rw [fiveNodeContinuedFactorNormalPolynomial_substitution
    mu w alpha beta]
  simp only [map_sub, map_add, map_mul, map_neg]
  ring

/-- Exact five-node factor equation, valid at missing-root/node collisions
and at all common-root collisions of the two canonical cubics.  The proof
uses one separated auxiliary root and cancels its nonzero polynomial factor;
no factor resultant is used. -/
theorem fiveNode_continued_factor_identity_of_positive_regular
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0) :
    let v := threeStepWeightMap mu w
    let theta := fiveNodeCurrentRecoveryPivot mu w
    let theta1 := fiveNodeCurrentRecoveryPivot mu v
    let D := Lagrange.nodal Finset.univ mu
    let P := threeStepWeightPolynomial mu w
    let Q := threeStepWeightPolynomial mu v
    let U := fiveNodeContinuedFactorNormalPolynomial mu alpha w
    let J := threeStepWeightEnergy mu v
    (X - C theta) * P * Q =
      D * ((X - C theta) * (X - C alpha) + U) +
        C J * (X - C theta1) := by
  dsimp only
  let v := threeStepWeightMap mu w
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let theta1 := fiveNodeCurrentRecoveryPivot mu v
  let D := Lagrange.nodal Finset.univ mu
  let P := threeStepWeightPolynomial mu w
  let Q := threeStepWeightPolynomial mu v
  let J := threeStepWeightEnergy mu v
  let M : ℝ := ∑ i : Fin 5, |mu i|
  let beta := M + 1
  let lam6 := fiveNodeVirtualSpectrum mu beta
  let w6 := fiveNodeVirtualWeight w
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnode (i : Fin 5) : mu i ≤ M := by
    exact (le_abs_self (mu i)).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (mu j))
        (Finset.mem_univ i))
  have hbetaNode (i : Fin 5) : beta ≠ mu i := by
    apply ne_of_gt
    dsimp only [beta]
    linarith [hnode i]
  have hlam6 : Function.Injective lam6 :=
    fiveNodeVirtualSpectrum_injective hmu hbetaNode
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < J := by
    simpa [J, v] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet6 : (finiteMomentGram 3 lam6 w6).det ≠ 0 := by
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have henergy6 : threeStepWeightEnergy lam6 w6 ≠ 0 := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact hH.ne'
  have hmap6 : threeStepWeightMap lam6 w6 = fiveNodeVirtualWeight v := by
    simpa [lam6, w6, v] using
      threeStepWeightMap_fiveNodeVirtualWeight mu w beta
  have hdetNext6 :
      (finiteMomentGram 3 lam6 (threeStepWeightMap lam6 w6)).det ≠ 0 := by
    rw [hmap6, finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have henergyNext6 :
      threeStepWeightEnergy lam6 (threeStepWeightMap lam6 w6) ≠ 0 := by
    rw [hmap6, threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact hJ.ne'
  have hfactor := sixNode_explicit_factor_identity_of_regular
    hlam6 hdet6 henergy6 hdetNext6 henergyNext6
  have hK0 : sixNodeExplicitRecoveredQuadratic lam6 w6 =
      (X - C theta) * (X - C beta) := by
    simpa [lam6, w6, theta,
      fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw] using
      sixNodeExplicitRecoveredQuadratic_fiveNodeVirtualWeight
        hmu hbetaNode hw
  have hK1 : sixNodeExplicitRecoveredQuadratic lam6
      (threeStepWeightMap lam6 w6) =
        (X - C theta1) * (X - C beta) := by
    rw [hmap6]
    simpa [lam6, v, theta1,
      fiveNodeCurrentRecoveryPivot_eq_pivot hmu hv] using
      sixNodeExplicitRecoveredQuadratic_fiveNodeVirtualWeight
        hmu hbetaNode hv
  have hD6 : sixNodeNodalPolynomial lam6 = D * (X - C beta) := by
    simpa [lam6, D] using
      sixNodeNodalPolynomial_fiveNodeVirtualSpectrum mu beta
  have hP6 : sixNodeCanonicalCubic lam6 w6 = P := by
    simpa [lam6, w6, P] using
      sixNodeCanonicalCubic_fiveNodeVirtualWeight mu w beta
  have hQ6 : sixNodeCanonicalCubic lam6
      (threeStepWeightMap lam6 w6) = Q := by
    simpa [lam6, w6, v, Q] using
      sixNodeCanonicalCubic_map_fiveNodeVirtualWeight mu w beta
  have hU6 : sixNodeExplicitFactorNormal lam6 w6 =
      fiveNodeContinuedFactorNormalPolynomial mu beta w := by
    exact (fiveNodeContinuedFactorNormalPolynomial_eq_virtual
      hmu hbetaNode hw).symm
  have hJ6 : threeStepWeightEnergy lam6
      (threeStepWeightMap lam6 w6) = J := by
    rw [hmap6, threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
  rw [hK0, hK1, hD6, hP6, hQ6, hU6, hJ6] at hfactor
  let A : ℝ[X] := X - C beta
  have hA : A ≠ 0 :=
    (Polynomial.isMonicOfDegree_X_sub_one beta).monic.ne_zero
  have hcancel :
      A * ((X - C theta) * P * Q) =
        A * (D * ((X - C theta) * A +
            fiveNodeContinuedFactorNormalPolynomial mu beta w) +
          C J * (X - C theta1)) := by
    calc
      A * ((X - C theta) * P * Q) =
          ((X - C theta) * (X - C beta)) * P * Q := by
            dsimp only [A]
            ring
      _ = (D * (X - C beta)) *
            ((X - C theta) * (X - C beta) +
              fiveNodeContinuedFactorNormalPolynomial mu beta w) +
          C J * ((X - C theta1) * (X - C beta)) := hfactor
      _ = A * (D * ((X - C theta) * A +
              fiveNodeContinuedFactorNormalPolynomial mu beta w) +
            C J * (X - C theta1)) := by
            dsimp only [A]
            ring
  have hbase := mul_left_cancel₀ hA hcancel
  rw [← fiveNodeContinuedQuadraticPlusNormal_independent_missingRoot
    mu w alpha beta] at hbase
  simpa [A] using hbase

end

end ProofProject
