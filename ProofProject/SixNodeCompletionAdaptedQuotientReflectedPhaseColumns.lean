module

public import ProofProject.SixNodeCompletionAdaptedQuotientPhaseColumns

@[expose] public section


/-!
# Reflected endpoint-uniform phase-energy columns for adapted quotient

This file supplies the order-reflected half of the exact phase-energy
estimate. The upper moving root is kept on its closed spectral interval;
the factors which vanish at its two endpoints are extracted before taking
uniform bounds.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

/-- The upper-root quotient column has one endpoint gap at indices `3` and
`4`, and the full upper root-gap product at every other index. -/
theorem abs_sixNode_faceNodal_div_rootGap_upperColumn_le
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (mu 1) (mu 2))
    (hsigma : sigma ∈ Icc (mu 3) (mu 4)) :
    let L := mu 5 - mu 0
    let g := mu 3 - mu 2
    let R := (L ^ 4 + L ^ 3) / g
    (|(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 3 mu)).eval sigma /
        (sigma - rho)| ≤ R * (mu 4 - sigma)) ∧
    (|(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 4 mu)).eval sigma /
        (sigma - rho)| ≤ R * (sigma - mu 3)) ∧
    (∀ i : Fin 6, i ≠ 3 → i ≠ 4 →
      |(Lagrange.nodal Finset.univ
            (sixNodeFaceSpectrum i mu)).eval sigma /
          (sigma - rho)| ≤
        R * ((sigma - mu 3) * (mu 4 - sigma))) := by
  dsimp only
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  let hord' : SixNodeStrictOrder mu := ⟨h01, h12, h23, h34, h45⟩
  have hsigmaHull : sigma ∈ Icc (mu 0) (mu 5) := by
    exact ⟨(h01.trans (h12.trans h23)).le.trans hsigma.1,
      hsigma.2.trans h45.le⟩
  have hgap : 0 < mu 3 - mu 2 := sub_pos.mpr h23
  have hsep : mu 3 - mu 2 ≤ sigma - rho := by
    linarith [hrho.2, hsigma.1]
  have hsepPos : 0 < sigma - rho := hgap.trans_le hsep
  have hL : 0 ≤ mu 5 - mu 0 := by linarith
  have hR3 : 0 ≤ (mu 5 - mu 0) ^ 3 := by positivity
  have hR4 : 0 ≤ (mu 5 - mu 0) ^ 4 := by positivity
  have hthree := abs_faceNodal_eval_le_oneGap_mul_diameter_pow_four
    hord' hsigmaHull (3 : Fin 6) (3 : Fin 5) (4 : Fin 6) (by rfl)
  have hfour := abs_faceNodal_eval_le_oneGap_mul_diameter_pow_four
    hord' hsigmaHull (4 : Fin 6) (3 : Fin 5) (3 : Fin 6) (by rfl)
  have hdiv {z U : ℝ} (hU : 0 ≤ U) (hz : |z| ≤ U) :
      |z / (sigma - rho)| ≤ U / (mu 3 - mu 2) := by
    rw [abs_div, abs_of_pos hsepPos]
    calc
      |z| / (sigma - rho) ≤ U / (sigma - rho) :=
        div_le_div_of_nonneg_right hz hsepPos.le
      _ ≤ U / (mu 3 - mu 2) :=
        div_le_div_of_nonneg_left hU hgap hsep
  have hR4le : (mu 5 - mu 0) ^ 4 / (mu 3 - mu 2) ≤
      ((mu 5 - mu 0) ^ 4 + (mu 5 - mu 0) ^ 3) /
        (mu 3 - mu 2) := by
    exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hR3) hgap.le
  have hR3le : (mu 5 - mu 0) ^ 3 / (mu 3 - mu 2) ≤
      ((mu 5 - mu 0) ^ 4 + (mu 5 - mu 0) ^ 3) /
        (mu 3 - mu 2) := by
    exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_left hR4) hgap.le
  refine ⟨?_, ?_, ?_⟩
  · have hy : 0 ≤ mu 4 - sigma := sub_nonneg.mpr hsigma.2
    have hthree' : |(Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum 3 mu)).eval sigma| ≤
        (mu 4 - sigma) * (mu 5 - mu 0) ^ 4 := by
      simpa [abs_of_nonpos (sub_nonpos.mpr hsigma.2), mul_comm] using hthree
    calc
      |(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 3 mu)).eval sigma / (sigma - rho)| ≤
          ((mu 4 - sigma) * (mu 5 - mu 0) ^ 4) /
            (mu 3 - mu 2) := hdiv (mul_nonneg hy hR4) hthree'
      _ = ((mu 5 - mu 0) ^ 4 / (mu 3 - mu 2)) *
          (mu 4 - sigma) := by ring
      _ ≤ (((mu 5 - mu 0) ^ 4 + (mu 5 - mu 0) ^ 3) /
          (mu 3 - mu 2)) * (mu 4 - sigma) :=
        mul_le_mul_of_nonneg_right hR4le hy
  · have hx : 0 ≤ sigma - mu 3 := sub_nonneg.mpr hsigma.1
    have hfour' : |(Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum 4 mu)).eval sigma| ≤
        (sigma - mu 3) * (mu 5 - mu 0) ^ 4 := by
      simpa [abs_of_nonneg hx] using hfour
    calc
      |(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 4 mu)).eval sigma / (sigma - rho)| ≤
          ((sigma - mu 3) * (mu 5 - mu 0) ^ 4) /
            (mu 3 - mu 2) := hdiv (mul_nonneg hx hR4) hfour'
      _ = ((mu 5 - mu 0) ^ 4 / (mu 3 - mu 2)) *
          (sigma - mu 3) := by ring
      _ ≤ (((mu 5 - mu 0) ^ 4 + (mu 5 - mu 0) ^ 3) /
          (mu 3 - mu 2)) * (sigma - mu 3) :=
        mul_le_mul_of_nonneg_right hR4le hx
  · intro i hi3 hi4
    have hfull : |(Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum i mu)).eval sigma| ≤
        ((sigma - mu 3) * (mu 4 - sigma)) * (mu 5 - mu 0) ^ 3 := by
      fin_cases i
      · have h := abs_faceNodal_eval_le_twoGaps_mul_diameter_pow_three
          hord' hsigmaHull (0 : Fin 6) (2 : Fin 5) (3 : Fin 5)
            (3 : Fin 6) (4 : Fin 6)
            (by decide) (by rfl) (by rfl)
        simpa [abs_of_nonneg (sub_nonneg.mpr hsigma.1),
          abs_of_nonpos (sub_nonpos.mpr hsigma.2), mul_assoc] using h
      · have h := abs_faceNodal_eval_le_twoGaps_mul_diameter_pow_three
          hord' hsigmaHull (1 : Fin 6) (2 : Fin 5) (3 : Fin 5)
            (3 : Fin 6) (4 : Fin 6)
            (by decide) (by rfl) (by rfl)
        simpa [abs_of_nonneg (sub_nonneg.mpr hsigma.1),
          abs_of_nonpos (sub_nonpos.mpr hsigma.2), mul_assoc] using h
      · have h := abs_faceNodal_eval_le_twoGaps_mul_diameter_pow_three
          hord' hsigmaHull (2 : Fin 6) (2 : Fin 5) (3 : Fin 5)
            (3 : Fin 6) (4 : Fin 6)
            (by decide) (by rfl) (by rfl)
        simpa [abs_of_nonneg (sub_nonneg.mpr hsigma.1),
          abs_of_nonpos (sub_nonpos.mpr hsigma.2), mul_assoc] using h
      · exact (hi3 rfl).elim
      · exact (hi4 rfl).elim
      · have h := abs_faceNodal_eval_le_twoGaps_mul_diameter_pow_three
          hord' hsigmaHull (5 : Fin 6) (3 : Fin 5) (4 : Fin 5)
            (3 : Fin 6) (4 : Fin 6)
            (by decide) (by rfl) (by rfl)
        simpa [abs_of_nonneg (sub_nonneg.mpr hsigma.1),
          abs_of_nonpos (sub_nonpos.mpr hsigma.2), mul_assoc] using h
    have hd : 0 ≤ (sigma - mu 3) * (mu 4 - sigma) :=
      mul_nonneg (sub_nonneg.mpr hsigma.1) (sub_nonneg.mpr hsigma.2)
    calc
      |(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum i mu)).eval sigma / (sigma - rho)| ≤
          (((sigma - mu 3) * (mu 4 - sigma)) *
            (mu 5 - mu 0) ^ 3) / (mu 3 - mu 2) :=
        hdiv (mul_nonneg hd hR3) hfull
      _ = ((mu 5 - mu 0) ^ 3 / (mu 3 - mu 2)) *
          ((sigma - mu 3) * (mu 4 - sigma)) := by ring
      _ ≤ (((mu 5 - mu 0) ^ 4 + (mu 5 - mu 0) ^ 3) /
          (mu 3 - mu 2)) * ((sigma - mu 3) * (mu 4 - sigma)) :=
        mul_le_mul_of_nonneg_right hR3le hd

/-- The nonsingular lower-root nodal column is uniformly bounded under any
probability weight. -/
theorem weighted_sixNode_faceNodal_lowerColumn_sq_le
    {mu w : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    {rho : ℝ} (hrho : rho ∈ Icc (mu 1) (mu 2)) :
    ∑ i : Fin 6, w i *
        ((Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum i mu)).eval rho) ^ 2 ≤
      (mu 5 - mu 0) ^ 10 := by
  have hrhoHull : rho ∈ Icc (mu 0) (mu 5) := by
    have hmono := (sixNodeStrictOrder_strictMono_phaseColumns hord).monotone
    exact ⟨(hmono (show (0 : Fin 6) ≤ 1 by decide)).trans hrho.1,
      hrho.2.trans (hmono (show (2 : Fin 6) ≤ 5 by decide))⟩
  have hL : 0 ≤ mu 5 - mu 0 := by
    exact sub_nonneg.mpr
      ((sixNodeStrictOrder_strictMono_phaseColumns hord).monotone
        (show (0 : Fin 6) ≤ 5 by decide))
  have hentry (i : Fin 6) :
      ((Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum i mu)).eval rho) ^ 2 ≤
        (mu 5 - mu 0) ^ 10 := by
    have h := abs_faceNodal_eval_le_diameter_pow_card
      hord hrhoHull i Finset.univ
    have hcard : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
    rw [hcard] at h
    have hsquare := (sq_le_sq₀ (abs_nonneg _)
      (pow_nonneg hL 5)).2 h
    rw [sq_abs] at hsquare
    calc
      ((Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum i mu)).eval rho) ^ 2 ≤
          ((mu 5 - mu 0) ^ 5) ^ 2 := hsquare
      _ = (mu 5 - mu 0) ^ 10 := by ring
  calc
    ∑ i : Fin 6, w i *
        ((Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum i mu)).eval rho) ^ 2 ≤
      ∑ i : Fin 6, w i * (mu 5 - mu 0) ^ 10 := by
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hentry i) (hw i)
    _ = (mu 5 - mu 0) ^ 10 * ∑ i : Fin 6, w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (mu 5 - mu 0) ^ 10 := by rw [hwsum, mul_one]

/-! ## Reflected endpoint weights from exact recovery -/

/-- The two upper-root endpoint weights vanish linearly in their respective
closed-interval endpoint gaps.  As on the lower face, no convergence of the
moving root is used. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperRootEndpointWeights_le_gaps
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
      rho sigma rhoReturn sigmaReturn) :
    ∃ C₃ C₄ : ℝ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ ∀ᶠ n in atTop,
      orderedCompletionRetraction hlam completion hcard (N + n) 3 ≤
          C₃ * (sigma n - orderedCompletionSpectrum hlam completion hcard 3) ∧
      orderedCompletionRetraction hlam completion hcard (N + n) 4 ≤
          C₄ * (orderedCompletionSpectrum hlam completion hcard 4 - sigma n) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  let energy : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu (w n)
  let cubic₃ : ℕ → ℝ := fun n ↦
    (sixNodeCanonicalCubic mu (w n)).eval (mu 3)
  let cubic₄ : ℕ → ℝ := fun n ↦
    (sixNodeCanonicalCubic mu (w n)).eval (mu 4)
  have henergy : Tendsto energy atTop (nhds completion.energy) := by
    have h := completion.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [energy, w, mu, Function.comp_def, Nat.add_comm] using htail
  have hcoeff : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu (w n)) atTop
      (nhds completion.cEven) := by
    have h := completion.ordered_retraction_coefficients_tendsto_even
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [w, mu, Function.comp_def, Nat.add_comm] using htail
  have hcubic₃ : Tendsto cubic₃ atTop
      (nhds (threeStepLimitEval completion.cEven (mu 3))) := by
    simpa [cubic₃, sixNodeCanonicalCubic_eval,
      threeStepWeightEval] using
        tendsto_threeStepLimitEval_of_coefficients hcoeff (mu 3)
  have hcubic₄ : Tendsto cubic₄ atTop
      (nhds (threeStepLimitEval completion.cEven (mu 4))) := by
    simpa [cubic₄, sixNodeCanonicalCubic_eval,
      threeStepWeightEval] using
        tendsto_threeStepLimitEval_of_coefficients hcoeff (mu 4)
  have hcubic₃Ne : threeStepLimitEval completion.cEven (mu 3) ≠ 0 := by
    simpa [mu] using completion.ordered_even_eval_ne_zero hlam hcard 3
  have hcubic₄Ne : threeStepLimitEval completion.cEven (mu 4) ≠ 0 := by
    simpa [mu] using completion.ordered_even_eval_ne_zero hlam hcard 4
  have hinv₃ : Tendsto (fun n ↦ (cubic₃ n)⁻¹) atTop
      (nhds (threeStepLimitEval completion.cEven (mu 3))⁻¹) :=
    hcubic₃.inv₀ hcubic₃Ne
  have hinv₄ : Tendsto (fun n ↦ (cubic₄ n)⁻¹) atTop
      (nhds (threeStepLimitEval completion.cEven (mu 4))⁻¹) :=
    hcubic₄.inv₀ hcubic₄Ne
  obtain ⟨BE, hBE, henergyBound⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto henergy
  obtain ⟨B₃, hB₃, hinvBound₃⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hinv₃
  obtain ⟨B₄, hB₄, hinvBound₄⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hinv₄
  let L := mu 5 - mu 0
  let C₃ := BE * |sixNodeNodalWeight mu 3| * L * B₃
  let C₄ := BE * |sixNodeNodalWeight mu 4| * L * B₄
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact sub_nonneg.mpr (hmono (show (0 : Fin 6) < 5 by decide)).le
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  have hC₄ : 0 ≤ C₄ := by dsimp only [C₄]; positivity
  refine ⟨C₃, C₄, hC₃, hC₄, ?_⟩
  filter_upwards [henergyBound, hinvBound₃, hinvBound₄] with n hEn hI₃ hI₄
  have hrho := (factorData.root0 n).2.1
  have hsigma := (factorData.root0 n).2.2
  have hrhoHull : rho n ∈ Icc (mu 0) (mu 5) := by
    constructor
    · exact (hmono (show (0 : Fin 6) < 1 by decide)).le.trans hrho.1.le
    · exact hrho.2.le.trans
        (hmono (show (2 : Fin 6) < 5 by decide)).le
  have hgap₃ : |mu 3 - rho n| ≤ L := by
    have hmu3 := sixNode_mem_spectralHull
      (show SixNodeStrictOrder mu from
        ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩) 3
    dsimp only [L]
    rw [abs_le]
    constructor <;> linarith [hmu3.1, hmu3.2, hrhoHull.1,
      hrhoHull.2]
  have hgap₄ : |mu 4 - rho n| ≤ L := by
    have hmu4 := sixNode_mem_spectralHull
      (show SixNodeStrictOrder mu from
        ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩) 4
    dsimp only [L]
    rw [abs_le]
    constructor <;> linarith [hmu4.1, hmu4.2, hrhoHull.1,
      hrhoHull.2]
  have hrec₃ := factorData.orderedCompletionRetraction_recovery_formula
    hlam completion hcard n 3
  have hrec₄ := factorData.orderedCompletionRetraction_recovery_formula
    hlam completion hcard n 4
  have hthree : w n 3 ≤ C₃ * (sigma n - mu 3) := by
    have hx : 0 ≤ sigma n - mu 3 := sub_nonneg.mpr hsigma.1.le
    calc
      w n 3 ≤ |w n 3| := le_abs_self _
      _ = |energy n| * |sixNodeNodalWeight mu 3| *
          |mu 3 - rho n| * (sigma n - mu 3) * |(cubic₃ n)⁻¹| := by
        change |orderedCompletionRetraction hlam completion hcard (N + n) 3| = _
        rw [hrec₃]
        simp only [energy, cubic₃, mu, w, div_eq_mul_inv, abs_mul]
        rw [abs_of_nonpos (sub_nonpos.mpr hsigma.1.le)]
        ring
      _ ≤ BE * |sixNodeNodalWeight mu 3| *
          L * (sigma n - mu 3) * B₃ := by gcongr
      _ = C₃ * (sigma n - mu 3) := by dsimp only [C₃]; ring
  have hfour : w n 4 ≤ C₄ * (mu 4 - sigma n) := by
    have hy : 0 ≤ mu 4 - sigma n := sub_nonneg.mpr hsigma.2.le
    calc
      w n 4 ≤ |w n 4| := le_abs_self _
      _ = |energy n| * |sixNodeNodalWeight mu 4| *
          |mu 4 - rho n| * (mu 4 - sigma n) * |(cubic₄ n)⁻¹| := by
        change |orderedCompletionRetraction hlam completion hcard (N + n) 4| = _
        rw [hrec₄]
        simp only [energy, cubic₄, mu, w, div_eq_mul_inv, abs_mul]
        rw [abs_of_nonneg hy]
        ring
      _ ≤ BE * |sixNodeNodalWeight mu 4| *
          L * (mu 4 - sigma n) * B₄ := by gcongr
      _ = C₄ * (mu 4 - sigma n) := by dsimp only [C₄]; ring
  simpa only [w, mu] using And.intro hthree hfour

/-! ## Reflected composition with the exact quotient variance -/

/-- The exact quotient values in the reflected physical coordinates. -/
theorem SixNodePseudoOrbitFactorSequenceData.factorQuotient_eval_eq_lowerPhysicalColumns
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      mu w rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (i : Fin 6) :
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
        (factorData.block n).phase0.secondKind).eval (mu i) =
      (-(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum i mu)).eval (sigma n) /
            (sigma n - rho n)) *
          factorData.lowerExceptionalPhysicalA n -
        (-(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum i mu)).eval (rho n)) *
          factorData.lowerExceptionalPhysicalQ n := by
  have h := factorData.factorQuotient_eval_eq_upperPhysicalColumns
    hord n i
  rw [h]
  unfold SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalA
    SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalQ
    SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalA
    SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalQ
    SixNodePseudoOrbitFactorSequenceData.lowerIncomingNormal
    SixNodePseudoOrbitFactorSequenceData.upperIncomingNormal
  ring

/-- Order-reflected phase-energy estimate in the adapted quotient. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptional_phaseEnergyIncrement_le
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
      rho sigma rhoReturn sigmaReturn) :
    ∃ KH : ℝ, 0 ≤ KH ∧ ∀ᶠ n in atTop,
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
          |(factorData.block n).phase1.energy -
            (factorData.block n).phase0.energy| ≤
        KH *
          (sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              factorData.lowerExceptionalPhysicalQ n ^ 2) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let wt : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨C₃, C₄, hC₃, hC₄, hendpoint⟩ :=
    factorData.exists_eventually_upperRootEndpointWeights_le_gaps
      hlam hblock completion hcard
  let L := mu 5 - mu 0
  let g := mu 3 - mu 2
  let R := (L ^ 4 + L ^ 3) / g
  let D := L ^ 2
  let KA := 6 * (R ^ 2 * (C₃ * L + C₄ * L + D))
  let KB := L ^ 10
  let hmin := completion.energy / 2
  let KH := 2 * (KA + KB) / hmin
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact sub_nonneg.mpr
      ((sixNodeStrictOrder_strictMono_phaseColumns hord).monotone (by decide))
  have hg : 0 < g := by dsimp only [g]; exact sub_pos.mpr hord.2.2.1
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact div_nonneg (add_nonneg (by positivity) (by positivity)) hg.le
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hKA : 0 ≤ KA := by dsimp only [KA]; positivity
  have hKB : 0 ≤ KB := by dsimp only [KB]; positivity
  have hhmin : 0 < hmin := by
    dsimp only [hmin]
    exact div_pos completion.energy_pos (by norm_num)
  have hKH : 0 ≤ KH := by dsimp only [KH]; positivity
  have henergy0 : Tendsto (fun n ↦ (factorData.block n).phase0.energy)
      atTop (nhds completion.energy) := by
    have h := completion.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    have heq (n : ℕ) : (factorData.block n).phase0.energy =
        threeStepWeightEnergy mu (wt n) := by
      exact (factorData.block n).phase0_canonical.energy_eq
    simpa only [heq, wt, mu, Function.comp_def, Nat.add_comm] using htail
  have henergyLower : ∀ᶠ n in atTop,
      hmin ≤ (factorData.block n).phase0.energy :=
    (henergy0.eventually
      (eventually_gt_nhds (by
        dsimp only [hmin]
        linarith [completion.energy_pos]))).mono fun _ hn ↦ hn.le
  refine ⟨KH, hKH, ?_⟩
  filter_upwards [hendpoint, henergyLower] with n hend hH0
  let w := wt n
  let Q : Fin 6 → ℝ := fun i ↦
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
      (factorData.block n).phase0.secondKind).eval (mu i)
  let A : Fin 6 → ℝ := fun i ↦
    -(Lagrange.nodal Finset.univ
      (sixNodeFaceSpectrum i mu)).eval (sigma n) / (sigma n - rho n)
  let B : Fin 6 → ℝ := fun i ↦
    -(Lagrange.nodal Finset.univ
      (sixNodeFaceSpectrum i mu)).eval (rho n)
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  let d := sixNodeLowerExceptionalPivotDissipation mu sigma n
  let a := factorData.lowerExceptionalPhysicalA n
  let q := factorData.lowerExceptionalPhysicalQ n
  let H₀ := (factorData.block n).phase0.energy
  let H₁ := (factorData.block n).phase1.energy
  have hrho : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  have hsigma : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  have hx : 0 ≤ sigma n - mu 3 := sub_nonneg.mpr hsigma.1
  have hy : 0 ≤ mu 4 - sigma n := sub_nonneg.mpr hsigma.2
  have hxL : sigma n - mu 3 ≤ L := by
    dsimp only [L]
    have h03 := (sixNodeStrictOrder_strictMono_phaseColumns hord)
      (show (0 : Fin 6) < 3 by decide)
    have h45 := hord.2.2.2.2
    linarith
  have hyL : mu 4 - sigma n ≤ L := by
    dsimp only [L]
    have h03 := (sixNodeStrictOrder_strictMono_phaseColumns hord)
      (show (0 : Fin 6) < 3 by decide)
    have h45 := hord.2.2.2.2
    linarith
  have hd : 0 ≤ d := by
    dsimp only [d, sixNodeLowerExceptionalPivotDissipation]
    exact mul_nonneg hx hy
  have hdD : d ≤ D := by
    dsimp only [d, D, sixNodeLowerExceptionalPivotDissipation]
    have hmul := mul_le_mul hxL hyL hy hL
    simpa only [pow_two] using hmul
  have hw (i : Fin 6) : 0 ≤ w i := by
    dsimp only [w, wt]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) i |>.le
  have hwsum : ∑ i : Fin 6, w i = 1 := by
    dsimp only [w, wt]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_sum (0 : Fin 4)
  have hwOne (i : Fin 6) : w i ≤ 1 := by
    rw [← hwsum]
    exact Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i)
  have hv : 0 ≤ v := by
    dsimp only [v, sixNodeLowerExceptionalOmittedMass]
    exact hw 1
  have hvOne : v ≤ 1 := by
    dsimp only [v, sixNodeLowerExceptionalOmittedMass]
    exact hwOne 1
  have hcolumns := abs_sixNode_faceNodal_div_rootGap_upperColumn_le
    hord hrho hsigma
  dsimp only at hcolumns
  have hA : ∑ i : Fin 6, w i * (A i) ^ 2 ≤ KA * d := by
    apply weighted_column_sq_le_of_endpoint_gap_bounds
      (w := w) (A := A) (i₁ := 3) (i₂ := 4)
      (x := sigma n - mu 3) (y := mu 4 - sigma n)
      (d := d) (L := L) (D := D) (R := R) (C₁ := C₃) (C₂ := C₄)
      hx hy
    · rfl
    · exact hxL
    · exact hyL
    · exact hdD
    · exact hL
    · exact hD
    · exact hR
    · exact hC₃
    · exact hC₄
    · exact hw
    · exact hwOne
    · simpa only [w, wt, mu] using hend.1
    · simpa only [w, wt, mu] using hend.2
    · simpa only [A, R, L, g, neg_div, abs_neg] using hcolumns.1
    · simpa only [A, R, L, g, neg_div, abs_neg] using hcolumns.2.1
    · intro i hi3 hi4
      simpa only [A, R, L, g, d, neg_div, abs_neg,
        sixNodeLowerExceptionalPivotDissipation] using
          hcolumns.2.2 i hi3 hi4
  have hB : ∑ i : Fin 6, w i * (B i) ^ 2 ≤ KB := by
    simpa only [B, KB, L, neg_sq] using
      weighted_sixNode_faceNodal_lowerColumn_sq_le hord hw hwsum hrho
  have hlinear (i : Fin 6) : Q i = A i * a - B i * q := by
    dsimp only [Q, A, B, a, q]
    have h := factorData.factorQuotient_eval_eq_lowerPhysicalColumns
      hord n i
    simpa only [mu] using h
  have hvariance : ∑ i : Fin 6, w i * (Q i) ^ 2 =
      H₁ * (H₁ - H₀) := by
    dsimp only [w, wt, Q, H₁, H₀]
    exact (factorData.block n).factorQuotient_sq_sum_eq_phaseOne_mul_energyIncrement
      hord
  have hH₁pos : 0 < H₁ := by
    dsimp only [H₁]
    exact (factorData.block n).phaseOne_energy_pos hord
  have hsumNonneg : 0 ≤ ∑ i : Fin 6, w i * (Q i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg (Q i))
  have hdelta : 0 ≤ H₁ - H₀ := by
    have hprod : 0 ≤ H₁ * (H₁ - H₀) := by
      rw [← hvariance]
      exact hsumNonneg
    exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hprod) hH₁pos
  have hH₁ : hmin ≤ H₁ := by
    have hH₀ : hmin ≤ H₀ := by simpa only [H₀] using hH0
    linarith
  have hresult := weighted_phaseEnergyIncrement_le_of_linear_coordinates
    (w := w) (A := A) (B := B) (Q := Q)
    (v := v) (d := d) (a := a) (q := q)
    (H₀ := H₀) (H₁ := H₁) (hmin := hmin) (KA := KA) (KB := KB)
    hw hv hvOne hd hhmin hH₁ hKA hKB hlinear hA hB hvariance
  simpa only [v, d, a, q, H₀, H₁, KH] using hresult

end

end ProofProject
