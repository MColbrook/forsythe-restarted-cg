module

public import ProofProject.SixNodeCollisionRegularShear
public import ProofProject.SmoothHadamardRegularDivision

@[expose] public section


/-!
# Collision-safe signed-source coefficient division

At a two-weight face the recovered quadratic is preserved exactly when both
signed amplitudes vanish. Its two-block coefficient drift is separately
even in the two amplitudes. Thus the amplitudes can be divided out before
introducing the affine factor normal `U` or either recovered root.

This is the raw source-coordinate part. It uses
only regular moment/energy denominators, so it remains valid at every
common-factor collision, including the fully tied case `P = Q`.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 3000000

variable {P F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ## Two independent even square factors -/

/-- A smooth germ which vanishes on the joint zero section and is even in
two independent real variables is a sum of their squares, with smooth
coefficients.  The variables are associated as `((p,x),y)` so that the
one-variable parameterized Hadamard theorem can be applied twice. -/
theorem exists_contDiffAt_sum_two_sq_factors_of_even_joint_face
    {n : ℕ} {f : (P × ℝ) × ℝ → F} {p₀ : P}
    (hf : ContDiffAt ℝ (n + 2) f ((p₀, 0), 0))
    (hface : ∀ᶠ p in nhds p₀, f ((p, 0), 0) = 0)
    (hevenX : ∀ p x y, f ((p, -x), y) = f ((p, x), y))
    (hevenY : ∀ p x y, f ((p, x), -y) = f ((p, x), y)) :
    ∃ A B : (P × ℝ) × ℝ → F,
      ContDiffAt ℝ n A ((p₀, 0), 0) ∧
      ContDiffAt ℝ n B ((p₀, 0), 0) ∧
      ∀ᶠ q in nhds ((p₀, 0), 0),
        f q = q.1.2 ^ 2 • A q + q.2 ^ 2 • B q := by
  let h : P × ℝ → F := fun q ↦ f ((q.1, q.2), 0)
  let g : (P × ℝ) × ℝ → F := fun q ↦ f q - f (q.1, 0)
  have hinsertY : ContDiffAt ℝ ⊤
      (fun q : P × ℝ ↦ ((q.1, q.2), (0 : ℝ))) (p₀, 0) := by
    fun_prop
  have hh : ContDiffAt ℝ (n + 2) h (p₀, 0) := by
    exact hf.comp (p₀, 0) (hinsertY.of_le (by simp))
  have hzeroY : ContDiffAt ℝ ⊤
      (fun q : (P × ℝ) × ℝ ↦ (q.1, (0 : ℝ))) ((p₀, 0), 0) := by
    fun_prop
  have hg : ContDiffAt ℝ (n + 2) g ((p₀, 0), 0) := by
    exact hf.sub (hf.comp ((p₀, 0), 0) (hzeroY.of_le (by simp)))
  have hhface : ∀ᶠ p in nhds p₀, h (p, 0) = 0 := by
    simpa only [h] using hface
  have hheven :
      (fun q : P × ℝ ↦ h (q.1, -q.2)) =ᶠ[nhds (p₀, 0)] h := by
    filter_upwards [] with q
    exact hevenX q.1 q.2 0
  obtain ⟨A₀, hA₀, hA₀eq⟩ :=
    exists_contDiffAt_sq_factor_last_of_even_face
      (f := h) (p₀ := p₀) hh hhface hheven
  have hgface : ∀ᶠ q : P × ℝ in nhds (p₀, 0), g (q, 0) = 0 := by
    filter_upwards [] with q
    simp [g]
  have hgeven :
      (fun q : (P × ℝ) × ℝ ↦ g (q.1, -q.2))
        =ᶠ[nhds ((p₀, 0), 0)] g := by
    filter_upwards [] with q
    simp only [g]
    rw [hevenY]
  obtain ⟨B, hB, hBeq⟩ :=
    exists_contDiffAt_sq_factor_last_of_even_face
      (f := g) (p₀ := (p₀, 0)) hg hgface hgeven
  let A : (P × ℝ) × ℝ → F := fun q ↦ A₀ q.1
  have hA : ContDiffAt ℝ n A ((p₀, 0), 0) := by
    exact hA₀.comp ((p₀, 0), 0) (by fun_prop)
  refine ⟨A, B, hA, hB, ?_⟩
  have hfst : Tendsto (fun q : (P × ℝ) × ℝ ↦ q.1)
      (nhds ((p₀, 0), 0)) (nhds (p₀, 0)) := by
    exact continuousAt_fst.tendsto
  filter_upwards [hfst.eventually hA₀eq, hBeq] with q hqA hqB
  rw [← hqA, ← hqB]
  simp [h, g]

/-! ## The actual raw signed chart -/

/-- Coefficient drift of the returned recovered quadratic in the
raw signed-amplitude chart. -/
def sixNodeSignedEndpointQuadraticCoefficientDrift
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : Fin 2 → ℝ :=
  sixNodeSignedEndpointReturnedQuadraticCoefficients
      lam base gamma beta pivot p -
    sixNodeSignedEndpointCurrentQuadraticCoefficients
      lam base gamma beta pivot p

/-- The raw coefficient drift is smooth through every regular collision. -/
theorem contDiffAt_sixNodeSignedEndpointQuadraticCoefficientDrift
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointQuadraticCoefficientDrift
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  exact
    (contDiffAt_sixNodeSignedEndpointReturnedQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed).sub
    (contDiffAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy)

/-- With both signed amplitudes zero, the coefficient drift vanishes on an
entire retained germ.  This is exact two-face invariance, not a first-order
statement, and has no coprimality hypothesis. -/
theorem eventually_sixNodeSignedEndpointQuadraticCoefficientDrift_jointFace_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∀ᶠ v : sixNodeSignedEndpointRetainedTangent gamma beta in nhds 0,
      sixNodeSignedEndpointQuadraticCoefficientDrift
        lam base gamma beta pivot (v, (0, 0)) = 0 := by
  let embed : sixNodeSignedEndpointRetainedTangent gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun v ↦ (v, (0, 0))
  have hembed : Tendsto embed (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have hc : ContinuousAt embed 0 := by fun_prop
    simpa [embed, sixNodeSignedEndpointWeightChartOrigin] using hc.tendsto
  have hregular := hembed.eventually
    (eventually_sixNodeSignedEndpoint_current_return_regular
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed)
  filter_upwards [hregular] with v hv
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (embed v)
  have hwGamma : w gamma = 0 := by
    simpa [w, embed] using sixNodeSignedEndpointWeight_gamma
      hbaseGamma hgb hgp (v, (0, 0))
  have hwBeta : w beta = 0 := by
    simpa [w, embed] using sixNodeSignedEndpointWeight_beta
      hbaseBeta hgb hbp (v, (0, 0))
  have hK := sixNode_return_recoveredQuadratic_eq_current_of_two_zero_nodes
    hlam hgb hwGamma hwBeta hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  funext j
  change
    (sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam w)).coeff (j : ℕ) -
      (sixNodeExplicitRecoveredQuadratic lam w).coeff (j : ℕ) = 0
  rw [hK]
  simp

/-- Exact two-amplitude factorization of the coefficient drift.
The factors are extracted before `U` and before either quadratic-formula
root. Hence this theorem includes the fully tied case `P = Q` and every
degree-two common-factor collision without a separate branch argument. -/
theorem exists_sixNodeSignedEndpointQuadraticCoefficientDrift_two_sq_factors
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∃ A B : SixNodeSignedEndpointWeightChartSpace gamma beta →
        (Fin 2 → ℝ),
      ContDiffAt ℝ 2 A 0 ∧ ContDiffAt ℝ 2 B 0 ∧
      ∀ᶠ p in nhds (0 : SixNodeSignedEndpointWeightChartSpace gamma beta),
        sixNodeSignedEndpointQuadraticCoefficientDrift
            lam base gamma beta pivot p =
          p.2.1 ^ 2 • A p + p.2.2 ^ 2 • B p := by
  let f : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ →
      (Fin 2 → ℝ) := fun q ↦
    sixNodeSignedEndpointQuadraticCoefficientDrift
      lam base gamma beta pivot (q.1.1, (q.1.2, q.2))
  have hf : ContDiffAt ℝ (2 + 2) f ((0, 0), 0) := by
    have hraw := contDiffAt_sixNodeSignedEndpointQuadraticCoefficientDrift
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed
    have hembed : ContDiffAt ℝ ⊤
        (fun q : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
          (q.1.1, (q.1.2, q.2))) ((0, 0), 0) := by
      fun_prop
    exact (hraw.comp ((0, 0), 0) hembed).of_le (by norm_num)
  have hface :=
    eventually_sixNodeSignedEndpointQuadraticCoefficientDrift_jointFace_eq_zero
      (pivot := pivot) hlam hgb hgp hbp hbaseGamma hbaseBeta
      hdet henergy hdetNext henergyNext hfixed
  have hevenX (v : sixNodeSignedEndpointRetainedTangent gamma beta)
      (x y : ℝ) : f ((v, -x), y) = f ((v, x), y) := by
    simp only [f, sixNodeSignedEndpointQuadraticCoefficientDrift,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
    rw [sixNodeSignedEndpointWeight_neg_lower]
  have hevenY (v : sixNodeSignedEndpointRetainedTangent gamma beta)
      (x y : ℝ) : f ((v, x), -y) = f ((v, x), y) := by
    simp only [f, sixNodeSignedEndpointQuadraticCoefficientDrift,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
    rw [sixNodeSignedEndpointWeight_neg_upper]
  obtain ⟨A, B, hA, hB, hfactor⟩ :=
    exists_contDiffAt_sum_two_sq_factors_of_even_joint_face
      (n := 2) hf hface hevenX hevenY
  let assoc : SixNodeSignedEndpointWeightChartSpace gamma beta →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun p ↦ ((p.1, p.2.1), p.2.2)
  let A' : SixNodeSignedEndpointWeightChartSpace gamma beta → (Fin 2 → ℝ) :=
    fun p ↦ A (assoc p)
  let B' : SixNodeSignedEndpointWeightChartSpace gamma beta → (Fin 2 → ℝ) :=
    fun p ↦ B (assoc p)
  have hassoc : ContDiffAt ℝ 2 assoc 0 := by fun_prop
  have hA' : ContDiffAt ℝ 2 A' 0 := by
    change ContDiffAt ℝ 2
      (fun p : SixNodeSignedEndpointWeightChartSpace gamma beta ↦
        A ((p.1, p.2.1), p.2.2)) 0
    let inner : SixNodeSignedEndpointWeightChartSpace gamma beta →
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
      fun p ↦ ((p.1, p.2.1), p.2.2)
    have hinner : ContDiffAt ℝ 2 inner 0 := by
      dsimp [inner]
      fun_prop
    have hAat : ContDiffAt ℝ 2 A (inner 0) := by
      simpa [inner] using hA
    simpa [inner, Function.comp_def] using hAat.comp 0 hinner
  have hB' : ContDiffAt ℝ 2 B' 0 := by
    change ContDiffAt ℝ 2
      (fun p : SixNodeSignedEndpointWeightChartSpace gamma beta ↦
        B ((p.1, p.2.1), p.2.2)) 0
    let inner : SixNodeSignedEndpointWeightChartSpace gamma beta →
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
      fun p ↦ ((p.1, p.2.1), p.2.2)
    have hinner : ContDiffAt ℝ 2 inner 0 := by
      dsimp [inner]
      fun_prop
    have hBat : ContDiffAt ℝ 2 B (inner 0) := by
      simpa [inner] using hB
    simpa [inner, Function.comp_def] using hBat.comp 0 hinner
  have hassocT : Tendsto assoc
      (nhds (0 : SixNodeSignedEndpointWeightChartSpace gamma beta))
      (nhds ((0, 0), 0)) := hassoc.continuousAt.tendsto
  refine ⟨A', B', hA', hB', ?_⟩
  filter_upwards [hassocT.eventually hfactor] with p hp
  simpa [f, assoc, A', B'] using hp

/-- Quantitative germ form of the raw two-square identity.  The returned
quadratic can move off the two-face only at second order in the two signed
endpoint normals.  No norm of a retained displacement appears on the right:
the whole retained zero-amplitude face has already been cancelled exactly. -/
theorem exists_sixNodeSignedEndpointQuadraticCoefficientDrift_le_amplitudeSq
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ p in nhds (0 : SixNodeSignedEndpointWeightChartSpace gamma beta),
        ‖sixNodeSignedEndpointQuadraticCoefficientDrift
            lam base gamma beta pivot p‖ ≤
          C * (p.2.1 ^ 2 + p.2.2 ^ 2) := by
  obtain ⟨A, B, hA, hB, hfactor⟩ :=
    exists_sixNodeSignedEndpointQuadraticCoefficientDrift_two_sq_factors
      (pivot := pivot) hlam hgb hgp hbp hbaseGamma hbaseBeta
      hdet henergy hdetNext henergyNext hfixed
  let C : ℝ := ‖A 0‖ + ‖B 0‖ + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hAt : Tendsto (fun p ↦ ‖A p‖)
      (nhds (0 : SixNodeSignedEndpointWeightChartSpace gamma beta))
      (nhds ‖A 0‖) := hA.continuousAt.norm.tendsto
  have hBt : Tendsto (fun p ↦ ‖B p‖)
      (nhds (0 : SixNodeSignedEndpointWeightChartSpace gamma beta))
      (nhds ‖B 0‖) := hB.continuousAt.norm.tendsto
  have hA0 : ‖A 0‖ < C := by
    dsimp [C]
    nlinarith [norm_nonneg (B 0)]
  have hB0 : ‖B 0‖ < C := by
    dsimp [C]
    nlinarith [norm_nonneg (A 0)]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfactor, hAt.eventually (eventually_lt_nhds hA0),
      hBt.eventually (eventually_lt_nhds hB0)] with p hp hAp hBp
  rw [hp]
  calc
    ‖p.2.1 ^ 2 • A p + p.2.2 ^ 2 • B p‖ ≤
        ‖p.2.1 ^ 2 • A p‖ + ‖p.2.2 ^ 2 • B p‖ := norm_add_le _ _
    _ = p.2.1 ^ 2 * ‖A p‖ + p.2.2 ^ 2 * ‖B p‖ := by
      rw [norm_smul, norm_smul]
      simp only [Real.norm_eq_abs, abs_sq]
    _ ≤ p.2.1 ^ 2 * C + p.2.2 ^ 2 * C := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hAp.le (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hBp.le (sq_nonneg _))
    _ = C * (p.2.1 ^ 2 + p.2.2 ^ 2) := by ring

/-- Root-level consequence of dividing in the raw source first.  Each
labelled root increment has its own signed endpoint amplitude squared as an
exact outer factor, with a locally uniform coefficient.  This estimate is
valid at a fully tied factorization and at a degree-two gcd collision because
neither the factorization nor the proof uses `U` as a coordinate. -/
theorem exists_sixNodeSignedEndpointRootIncrements_le_ownAmplitudeSq
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ p in nhds (0 : SixNodeSignedEndpointWeightChartSpace gamma beta),
        |sixNodeSignedEndpointLowerRootIncrement
            lam base gamma beta pivot p| ≤ C * p.2.1 ^ 2 ∧
        |sixNodeSignedEndpointUpperRootIncrement
            lam base gamma beta pivot p| ≤ C * p.2.2 ^ 2 := by
  obtain ⟨qRho, hqRho, hfactorRho⟩ :=
    exists_sixNodeSignedEndpointLowerRootIncrement_sq_factor_contDiffAt_four
      (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta
      hdet henergy hdetNext henergyNext hfixed horder
  obtain ⟨qSigma, hqSigma, hfactorSigma⟩ :=
    exists_sixNodeSignedEndpointUpperRootIncrement_sq_factor_contDiffAt_four
      (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta
      hdet henergy hdetNext henergyNext hfixed horder
  let lowerPack : SixNodeSignedEndpointWeightChartSpace gamma beta →
      SixNodeSignedEndpointLowerPassive gamma beta × ℝ :=
    fun p ↦ ((p.1, p.2.2), p.2.1)
  let upperPack : SixNodeSignedEndpointWeightChartSpace gamma beta →
      SixNodeSignedEndpointUpperPassive gamma beta × ℝ :=
    fun p ↦ ((p.1, p.2.1), p.2.2)
  have hlowerPack : Tendsto lowerPack
      (nhds (0 : SixNodeSignedEndpointWeightChartSpace gamma beta))
      (nhds (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ)) := by
    have hc : ContinuousAt lowerPack 0 := by
      unfold lowerPack
      fun_prop
    exact hc.tendsto
  have hupperPack : Tendsto upperPack
      (nhds (0 : SixNodeSignedEndpointWeightChartSpace gamma beta))
      (nhds (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ)) := by
    have hc : ContinuousAt upperPack 0 := by
      unfold upperPack
      fun_prop
    exact hc.tendsto
  let C : ℝ := |qRho 0| + |qSigma 0| + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hRho0 : |qRho 0| < C := by
    dsimp [C]
    nlinarith [abs_nonneg (qSigma 0)]
  have hSigma0 : |qSigma 0| < C := by
    dsimp [C]
    nlinarith [abs_nonneg (qRho 0)]
  have hqRhoT : Tendsto (fun q ↦ |qRho q|)
      (nhds (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ))
      (nhds |qRho 0|) := hqRho.continuousAt.abs.tendsto
  have hqSigmaT : Tendsto (fun q ↦ |qSigma q|)
      (nhds (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ))
      (nhds |qSigma 0|) := hqSigma.continuousAt.abs.tendsto
  refine ⟨C, hC, ?_⟩
  filter_upwards
      [hlowerPack.eventually hfactorRho,
        hupperPack.eventually hfactorSigma,
        hlowerPack.eventually
          (hqRhoT.eventually (eventually_lt_nhds hRho0)),
        hupperPack.eventually
          (hqSigmaT.eventually (eventually_lt_nhds hSigma0))] with
      p hpRho hpSigma hRhoBound hSigmaBound
  constructor
  · have heq : sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot p = p.2.1 ^ 2 * qRho (lowerPack p) := by
      simpa [lowerPack,
        sixNodeSignedEndpointLowerRootIncrementParameterized] using hpRho
    rw [heq, abs_mul, abs_sq]
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_left hRhoBound.le (sq_nonneg p.2.1)
  · have heq : sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot p = p.2.2 ^ 2 * qSigma (upperPack p) := by
      simpa [upperPack,
        sixNodeSignedEndpointUpperRootIncrementParameterized] using hpSigma
    rw [heq, abs_mul, abs_sq]
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_left hSigmaBound.le (sq_nonneg p.2.2)

/-! ## The complementary normal on a partial collision branch -/

/-- On the horizontal face `K = (X-rho)(X-beta)`, the bracket
against `bar K_beta = X-rho` is exactly the negative lower root normal.
This is the finite polynomial identity used to identify `(y,zRho)` with
the corresponding signed-face component ideal. -/
theorem sixNode_boundaryBracket_endpointFace_eq_neg_rootNormal
    {U : Polynomial ℝ} (hU : U.natDegree ≤ 1)
    {rho beta : ℝ} (hrb : rho ≠ beta) :
    sixNodeAffineBracket U
        (sixNodeBoundaryQuadraticQuotient rho beta beta) =
      -U.eval rho := by
  simpa using
    (sixNodeAffineBracket_boundary_eq_rootNormals
      hU (rho := rho) (sigma := beta) (alpha := beta) hrb)

/-- Difference of the two the endpoint bracket boundary brackets. The two
boundary quotients have the same linear coefficient and constant
coefficients separated by `beta - alpha`; consequently their bracket
difference sees exactly the linear coefficient of `U`. -/
theorem sixNode_twoLoss_boundaryBracket_sub_eq
    (U : Polynomial ℝ) (rho sigma alpha beta : ℝ) :
    sixNodeAffineBracket U
          (sixNodeBoundaryQuadraticQuotient rho sigma beta) -
        sixNodeAffineBracket U
          (sixNodeBoundaryQuadraticQuotient rho sigma alpha) =
      (beta - alpha) * U.coeff 1 := by
  simp [sixNodeAffineBracket, sixNodeBoundaryQuadraticQuotient]
  ring

/-- On the face where `etaAlpha = [U, bar K_beta]` vanishes, the other
bracket is the single complementary scalar normal. This is endpoint bracket in raw
coefficient form and is the only extra normal needed on a degree-two gcd
branch; it does not divide by a cubic resultant. -/
theorem sixNode_twoLoss_single_complementary_normal_on_alphaFace
    {U : Polynomial ℝ} {rho sigma alpha beta : ℝ}
    (hAlpha : sixNodeAffineBracket U
      (sixNodeBoundaryQuadraticQuotient rho sigma beta) = 0) :
    sixNodeAffineBracket U
        (sixNodeBoundaryQuadraticQuotient rho sigma alpha) =
          (alpha - beta) * U.coeff 1 ∧
      U.coeff 0 = U.coeff 1 * (beta - rho - sigma) := by
  constructor
  · have hdiff := sixNode_twoLoss_boundaryBracket_sub_eq
      U rho sigma alpha beta
    rw [hAlpha, zero_sub] at hdiff
    linarith
  · simp [sixNodeAffineBracket, sixNodeBoundaryQuadraticQuotient] at hAlpha
    linarith

/-- Once the horizontal face bracket vanishes, the other bracket
and the opposite root normal differ by the displayed nonzero endpoint-gap
factor. Thus the opposite root normal is precisely the free shear on this
component, even though its ordinary differential can vanish at a tied
collision. -/
theorem sixNode_complementaryBracket_eq_rootNormal_unit_mul_on_endpointFace
    {U : Polynomial ℝ} (hU : U.natDegree ≤ 1)
    {rho alpha beta : ℝ} (hrb : rho ≠ beta)
    (hface : sixNodeAffineBracket U
      (sixNodeBoundaryQuadraticQuotient rho beta beta) = 0) :
    sixNodeAffineBracket U
        (sixNodeBoundaryQuadraticQuotient rho beta alpha) =
      (alpha - beta) / (beta - rho) * U.eval beta := by
  have hcomp :=
    (sixNode_twoLoss_single_complementary_normal_on_alphaFace
      (U := U) (rho := rho) (sigma := beta)
      (alpha := alpha) (beta := beta) hface).1
  have hcoeff :=
    (sixNode_twoLoss_single_complementary_normal_on_alphaFace
      (U := U) (rho := rho) (sigma := beta)
      (alpha := alpha) (beta := beta) hface).2
  have heval : U.eval beta = U.coeff 1 * (beta - rho) := by
    rw [affinePolynomial_eval_eq_coefficients hU, hcoeff]
    ring
  rw [hcomp, heval]
  field_simp [sub_ne_zero.mpr hrb.symm]

/-- Reflected form: on the `etaBeta = 0` face, `etaAlpha` is the unique
complementary boundary bracket. -/
theorem sixNode_twoLoss_single_complementary_normal_on_betaFace
    {U : Polynomial ℝ} {rho sigma alpha beta : ℝ}
    (hBeta : sixNodeAffineBracket U
      (sixNodeBoundaryQuadraticQuotient rho sigma alpha) = 0) :
    sixNodeAffineBracket U
        (sixNodeBoundaryQuadraticQuotient rho sigma beta) =
          (beta - alpha) * U.coeff 1 ∧
      U.coeff 0 = U.coeff 1 * (alpha - rho - sigma) := by
  constructor
  · have hdiff := sixNode_twoLoss_boundaryBracket_sub_eq
      U rho sigma alpha beta
    rw [hBeta, sub_zero] at hdiff
    exact hdiff
  · simp [sixNodeAffineBracket, sixNodeBoundaryQuadraticQuotient] at hBeta
    linarith

end

end ProofProject
