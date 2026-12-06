module

public import ProofProject.SixNodeCompletionFactorEnergyVariance

@[expose] public section


/-!
# Endpoint-uniform phase-energy columns for adapted quotient

The phase-energy increment is the weighted square of one quotient
polynomial. Its values split into two columns in the physical root
normals. This file proves the polynomial part of the required bounds on
the exact closed root rectangle. Endpoint vanishing is extracted before
any estimate, leaving only products of three or four uniformly bounded
spectral gaps.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

theorem sixNodeStrictOrder_strictMono_phaseColumns
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu) : StrictMono mu := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · simpa using hord.1
  · simpa using hord.2.1
  · simpa using hord.2.2.1
  · simpa using hord.2.2.2.1
  · simpa using hord.2.2.2.2

theorem sixNode_mem_spectralHull
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu) (i : Fin 6) :
    mu i ∈ Icc (mu 0) (mu 5) := by
  have hmono := (sixNodeStrictOrder_strictMono_phaseColumns hord).monotone
  exact ⟨hmono (Fin.zero_le i), hmono (Fin.le_last i)⟩

theorem abs_sub_sixNodeFaceSpectrum_le_diameter
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {x : ℝ} (hx : x ∈ Icc (mu 0) (mu 5))
    (alpha : Fin 6) (j : Fin 5) :
    |x - sixNodeFaceSpectrum alpha mu j| ≤ mu 5 - mu 0 := by
  have hj := sixNode_mem_spectralHull hord (alpha.succAbove j)
  rcases hx with ⟨hx0, hx5⟩
  rcases hj with ⟨hj0, hj5⟩
  rw [abs_le]
  constructor <;> dsimp only [sixNodeFaceSpectrum] <;> linarith

theorem abs_faceNodal_eval_le_diameter_pow_card
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {x : ℝ} (hx : x ∈ Icc (mu 0) (mu 5))
    (alpha : Fin 6) (s : Finset (Fin 5)) :
    |(Lagrange.nodal s (sixNodeFaceSpectrum alpha mu)).eval x| ≤
      (mu 5 - mu 0) ^ s.card := by
  rw [Lagrange.eval_nodal, Finset.abs_prod]
  have hdiam : 0 ≤ mu 5 - mu 0 := by
    exact sub_nonneg.mpr
      ((sixNodeStrictOrder_strictMono_phaseColumns hord).monotone
        (show (0 : Fin 6) ≤ 5 by decide))
  calc
    ∏ j ∈ s, |x - sixNodeFaceSpectrum alpha mu j| ≤
        ∏ _j ∈ s, (mu 5 - mu 0) := by
      apply Finset.prod_le_prod₀
      · intro j hj
        exact abs_nonneg _
      · intro j hj
        exact abs_sub_sixNodeFaceSpectrum_le_diameter hord hx alpha j
    _ = (mu 5 - mu 0) ^ s.card := by simp

theorem abs_faceNodal_eval_le_oneGap_mul_diameter_pow_four
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {x : ℝ} (hx : x ∈ Icc (mu 0) (mu 5))
    (alpha : Fin 6) (j : Fin 5) (beta : Fin 6)
    (hbeta : sixNodeFaceSpectrum alpha mu j = mu beta) :
    |(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum alpha mu)).eval x| ≤
      |x - mu beta| * (mu 5 - mu 0) ^ 4 := by
  have hfactor := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
    (Lagrange.nodal_eq_mul_nodal_erase
      (s := (Finset.univ : Finset (Fin 5)))
      (v := sixNodeFaceSpectrum alpha mu) (Finset.mem_univ j))
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hfactor
  have hrem := abs_faceNodal_eval_le_diameter_pow_card
    hord hx alpha (Finset.univ.erase j)
  have hcard : (Finset.univ.erase j).card = 4 := by simp
  rw [hcard] at hrem
  rw [hfactor, abs_mul, hbeta]
  exact mul_le_mul_of_nonneg_left hrem (abs_nonneg _)

theorem abs_faceNodal_eval_le_twoGaps_mul_diameter_pow_three
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {x : ℝ} (hx : x ∈ Icc (mu 0) (mu 5))
    (alpha : Fin 6) (j₁ j₂ : Fin 5) (beta₁ beta₂ : Fin 6)
    (hj : j₁ ≠ j₂)
    (hbeta₁ : sixNodeFaceSpectrum alpha mu j₁ = mu beta₁)
    (hbeta₂ : sixNodeFaceSpectrum alpha mu j₂ = mu beta₂) :
    |(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum alpha mu)).eval x| ≤
      |x - mu beta₁| * |x - mu beta₂| * (mu 5 - mu 0) ^ 3 := by
  have hj₁mem : j₁ ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ _
  have hj₂mem : j₂ ∈ (Finset.univ.erase j₁ : Finset (Fin 5)) := by
    simp [hj.symm]
  have hfactor₁ := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
    (Lagrange.nodal_eq_mul_nodal_erase
      (s := (Finset.univ : Finset (Fin 5)))
      (v := sixNodeFaceSpectrum alpha mu) hj₁mem)
  have hfactor₂ := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
    (Lagrange.nodal_eq_mul_nodal_erase
      (s := (Finset.univ.erase j₁ : Finset (Fin 5)))
      (v := sixNodeFaceSpectrum alpha mu) hj₂mem)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hfactor₁ hfactor₂
  have hrem := abs_faceNodal_eval_le_diameter_pow_card
    hord hx alpha ((Finset.univ.erase j₁).erase j₂)
  have hcard : ((Finset.univ.erase j₁).erase j₂).card = 3 := by
    rw [Finset.card_erase_of_mem hj₂mem,
      Finset.card_erase_of_mem hj₁mem]
    norm_num
  rw [hcard] at hrem
  rw [hfactor₁, hfactor₂, abs_mul, abs_mul, hbeta₁, hbeta₂]
  calc
    |x - mu beta₁| *
          (|x - mu beta₂| *
            |(Lagrange.nodal ((Finset.univ.erase j₁).erase j₂)
              (sixNodeFaceSpectrum alpha mu)).eval x|) =
        (|x - mu beta₁| * |x - mu beta₂|) *
          |(Lagrange.nodal ((Finset.univ.erase j₁).erase j₂)
            (sixNodeFaceSpectrum alpha mu)).eval x| := by ring
    _ ≤ (|x - mu beta₁| * |x - mu beta₂|) * (mu 5 - mu 0) ^ 3 :=
      mul_le_mul_of_nonneg_left hrem
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The lower-root quotient column has one endpoint gap at the two omitted
endpoint indices and the full lower root-gap product at every other index.
The denominator is uniformly separated by the middle spectral gap. -/
theorem abs_sixNode_faceNodal_div_rootGap_lowerColumn_le
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (mu 1) (mu 2))
    (hsigma : sigma ∈ Icc (mu 3) (mu 4)) :
    let L := mu 5 - mu 0
    let g := mu 3 - mu 2
    let R := (L ^ 4 + L ^ 3) / g
    (|(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 1 mu)).eval rho /
        (sigma - rho)| ≤ R * (mu 2 - rho)) ∧
    (|(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 2 mu)).eval rho /
        (sigma - rho)| ≤ R * (rho - mu 1)) ∧
    (∀ i : Fin 6, i ≠ 1 → i ≠ 2 →
      |(Lagrange.nodal Finset.univ
            (sixNodeFaceSpectrum i mu)).eval rho /
          (sigma - rho)| ≤
        R * ((rho - mu 1) * (mu 2 - rho))) := by
  dsimp only
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  let hord' : SixNodeStrictOrder mu := ⟨h01, h12, h23, h34, h45⟩
  have hrhoHull : rho ∈ Icc (mu 0) (mu 5) := by
    exact ⟨h01.le.trans hrho.1, hrho.2.trans (h23.trans (h34.trans h45)).le⟩
  have hgap : 0 < mu 3 - mu 2 := sub_pos.mpr h23
  have hsep : mu 3 - mu 2 ≤ sigma - rho := by
    linarith [hrho.2, hsigma.1]
  have hsepPos : 0 < sigma - rho := hgap.trans_le hsep
  have hL : 0 ≤ mu 5 - mu 0 := by linarith
  have hR3 : 0 ≤ (mu 5 - mu 0) ^ 3 := by positivity
  have hR4 : 0 ≤ (mu 5 - mu 0) ^ 4 := by positivity
  have hone := abs_faceNodal_eval_le_oneGap_mul_diameter_pow_four
    hord' hrhoHull (1 : Fin 6) (1 : Fin 5) (2 : Fin 6) (by rfl)
  have htwo := abs_faceNodal_eval_le_oneGap_mul_diameter_pow_four
    hord' hrhoHull (2 : Fin 6) (1 : Fin 5) (1 : Fin 6) (by rfl)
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
  · have hy : 0 ≤ mu 2 - rho := sub_nonneg.mpr hrho.2
    have hone' : |(Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum 1 mu)).eval rho| ≤
        (mu 2 - rho) * (mu 5 - mu 0) ^ 4 := by
      simpa [abs_of_nonpos (sub_nonpos.mpr hrho.2), mul_comm] using hone
    calc
      |(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 1 mu)).eval rho / (sigma - rho)| ≤
          ((mu 2 - rho) * (mu 5 - mu 0) ^ 4) /
            (mu 3 - mu 2) := hdiv (mul_nonneg hy hR4) hone'
      _ = ((mu 5 - mu 0) ^ 4 / (mu 3 - mu 2)) *
          (mu 2 - rho) := by ring
      _ ≤ (((mu 5 - mu 0) ^ 4 + (mu 5 - mu 0) ^ 3) /
          (mu 3 - mu 2)) * (mu 2 - rho) :=
        mul_le_mul_of_nonneg_right hR4le hy
  · have hx : 0 ≤ rho - mu 1 := sub_nonneg.mpr hrho.1
    have htwo' : |(Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum 2 mu)).eval rho| ≤
        (rho - mu 1) * (mu 5 - mu 0) ^ 4 := by
      simpa [abs_of_nonneg hx] using htwo
    calc
      |(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 2 mu)).eval rho / (sigma - rho)| ≤
          ((rho - mu 1) * (mu 5 - mu 0) ^ 4) /
            (mu 3 - mu 2) := hdiv (mul_nonneg hx hR4) htwo'
      _ = ((mu 5 - mu 0) ^ 4 / (mu 3 - mu 2)) *
          (rho - mu 1) := by ring
      _ ≤ (((mu 5 - mu 0) ^ 4 + (mu 5 - mu 0) ^ 3) /
          (mu 3 - mu 2)) * (rho - mu 1) :=
        mul_le_mul_of_nonneg_right hR4le hx
  · intro i hi1 hi2
    have hfull : |(Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum i mu)).eval rho| ≤
        ((rho - mu 1) * (mu 2 - rho)) * (mu 5 - mu 0) ^ 3 := by
      fin_cases i
      · have h := abs_faceNodal_eval_le_twoGaps_mul_diameter_pow_three
          hord' hrhoHull (0 : Fin 6) (0 : Fin 5) (1 : Fin 5)
            (1 : Fin 6) (2 : Fin 6)
            (by decide) (by rfl) (by rfl)
        simpa [abs_of_nonneg (sub_nonneg.mpr hrho.1),
          abs_of_nonpos (sub_nonpos.mpr hrho.2), mul_assoc] using h
      · exact (hi1 rfl).elim
      · exact (hi2 rfl).elim
      · have h := abs_faceNodal_eval_le_twoGaps_mul_diameter_pow_three
          hord' hrhoHull (3 : Fin 6) (1 : Fin 5) (2 : Fin 5)
            (1 : Fin 6) (2 : Fin 6)
            (by decide) (by rfl) (by rfl)
        simpa [abs_of_nonneg (sub_nonneg.mpr hrho.1),
          abs_of_nonpos (sub_nonpos.mpr hrho.2), mul_assoc] using h
      · have h := abs_faceNodal_eval_le_twoGaps_mul_diameter_pow_three
          hord' hrhoHull (4 : Fin 6) (1 : Fin 5) (2 : Fin 5)
            (1 : Fin 6) (2 : Fin 6)
            (by decide) (by rfl) (by rfl)
        simpa [abs_of_nonneg (sub_nonneg.mpr hrho.1),
          abs_of_nonpos (sub_nonpos.mpr hrho.2), mul_assoc] using h
      · have h := abs_faceNodal_eval_le_twoGaps_mul_diameter_pow_three
          hord' hrhoHull (5 : Fin 6) (1 : Fin 5) (2 : Fin 5)
            (1 : Fin 6) (2 : Fin 6)
            (by decide) (by rfl) (by rfl)
        simpa [abs_of_nonneg (sub_nonneg.mpr hrho.1),
          abs_of_nonpos (sub_nonpos.mpr hrho.2), mul_assoc] using h
    have hd : 0 ≤ (rho - mu 1) * (mu 2 - rho) :=
      mul_nonneg (sub_nonneg.mpr hrho.1) (sub_nonneg.mpr hrho.2)
    calc
      |(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum i mu)).eval rho / (sigma - rho)| ≤
          (((rho - mu 1) * (mu 2 - rho)) *
            (mu 5 - mu 0) ^ 3) / (mu 3 - mu 2) :=
        hdiv (mul_nonneg hd hR3) hfull
      _ = ((mu 5 - mu 0) ^ 3 / (mu 3 - mu 2)) *
          ((rho - mu 1) * (mu 2 - rho)) := by ring
      _ ≤ (((mu 5 - mu 0) ^ 4 + (mu 5 - mu 0) ^ 3) /
          (mu 3 - mu 2)) * ((rho - mu 1) * (mu 2 - rho)) :=
        mul_le_mul_of_nonneg_right hR3le hd

/-- Every full-root-normal column entry is uniformly bounded on the exact
upper-root interval.  Weighting by any probability vector therefore costs
only one copy of the common bound. -/
theorem weighted_sixNode_faceNodal_upperColumn_sq_le
    {mu w : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    {sigma : ℝ} (hsigma : sigma ∈ Icc (mu 3) (mu 4)) :
    ∑ i : Fin 6, w i *
        ((Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum i mu)).eval sigma) ^ 2 ≤
      (mu 5 - mu 0) ^ 10 := by
  have hsigmaHull : sigma ∈ Icc (mu 0) (mu 5) := by
    have hmono :=
      (sixNodeStrictOrder_strictMono_phaseColumns hord).monotone
    exact ⟨(hmono (show (0 : Fin 6) ≤ 3 by decide)).trans hsigma.1,
      hsigma.2.trans (hmono (show (4 : Fin 6) ≤ 5 by decide))⟩
  have hL : 0 ≤ mu 5 - mu 0 := by
    exact sub_nonneg.mpr
      ((sixNodeStrictOrder_strictMono_phaseColumns hord).monotone
        (show (0 : Fin 6) ≤ 5 by decide))
  have hentry (i : Fin 6) :
      ((Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum i mu)).eval sigma) ^ 2 ≤
        (mu 5 - mu 0) ^ 10 := by
    have h := abs_faceNodal_eval_le_diameter_pow_card
      hord hsigmaHull i Finset.univ
    have hcard : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
    rw [hcard] at h
    have hsquare := (sq_le_sq₀ (abs_nonneg _)
      (pow_nonneg hL 5)).2 h
    rw [sq_abs] at hsquare
    calc
      ((Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum i mu)).eval sigma) ^ 2 ≤
          ((mu 5 - mu 0) ^ 5) ^ 2 := hsquare
      _ = (mu 5 - mu 0) ^ 10 := by ring
  calc
    ∑ i : Fin 6, w i *
        ((Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum i mu)).eval sigma) ^ 2 ≤
      ∑ i : Fin 6, w i * (mu 5 - mu 0) ^ 10 := by
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hentry i) (hw i)
    _ = (mu 5 - mu 0) ^ 10 * ∑ i : Fin 6, w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (mu 5 - mu 0) ^ 10 := by rw [hwsum, mul_one]

/-! ## Endpoint weights from exact recovery -/

/-- The two lower-root endpoint weights vanish at least linearly in their
respective endpoint gaps, uniformly along every completion factor tail.
No convergence of the moving roots is needed: the exact recovery formula
supplies the gap, while coefficient and energy convergence bound the
remaining unit. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerRootEndpointWeights_le_gaps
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
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ᶠ n in atTop,
      orderedCompletionRetraction hlam completion hcard (N + n) 1 ≤
          C₁ * (rho n - orderedCompletionSpectrum hlam completion hcard 1) ∧
      orderedCompletionRetraction hlam completion hcard (N + n) 2 ≤
          C₂ * (orderedCompletionSpectrum hlam completion hcard 2 - rho n) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  let energy : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu (w n)
  let cubic₁ : ℕ → ℝ := fun n ↦
    (sixNodeCanonicalCubic mu (w n)).eval (mu 1)
  let cubic₂ : ℕ → ℝ := fun n ↦
    (sixNodeCanonicalCubic mu (w n)).eval (mu 2)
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
  have hcubic₁ : Tendsto cubic₁ atTop
      (nhds (threeStepLimitEval completion.cEven (mu 1))) := by
    simpa [cubic₁, sixNodeCanonicalCubic_eval,
      threeStepWeightEval] using
        tendsto_threeStepLimitEval_of_coefficients hcoeff (mu 1)
  have hcubic₂ : Tendsto cubic₂ atTop
      (nhds (threeStepLimitEval completion.cEven (mu 2))) := by
    simpa [cubic₂, sixNodeCanonicalCubic_eval,
      threeStepWeightEval] using
        tendsto_threeStepLimitEval_of_coefficients hcoeff (mu 2)
  have hcubic₁Ne : threeStepLimitEval completion.cEven (mu 1) ≠ 0 := by
    simpa [mu] using completion.ordered_even_eval_ne_zero hlam hcard 1
  have hcubic₂Ne : threeStepLimitEval completion.cEven (mu 2) ≠ 0 := by
    simpa [mu] using completion.ordered_even_eval_ne_zero hlam hcard 2
  have hinv₁ : Tendsto (fun n ↦ (cubic₁ n)⁻¹) atTop
      (nhds (threeStepLimitEval completion.cEven (mu 1))⁻¹) :=
    hcubic₁.inv₀ hcubic₁Ne
  have hinv₂ : Tendsto (fun n ↦ (cubic₂ n)⁻¹) atTop
      (nhds (threeStepLimitEval completion.cEven (mu 2))⁻¹) :=
    hcubic₂.inv₀ hcubic₂Ne
  obtain ⟨BE, hBE, henergyBound⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto henergy
  obtain ⟨B₁, hB₁, hinvBound₁⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hinv₁
  obtain ⟨B₂, hB₂, hinvBound₂⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hinv₂
  let L := mu 5 - mu 0
  let C₁ := BE * |sixNodeNodalWeight mu 1| * L * B₁
  let C₂ := BE * |sixNodeNodalWeight mu 2| * L * B₂
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact sub_nonneg.mpr (hmono (show (0 : Fin 6) < 5 by decide)).le
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  filter_upwards [henergyBound, hinvBound₁, hinvBound₂] with n hEn hI₁ hI₂
  have hrho := (factorData.root0 n).2.1
  have hsigma := (factorData.root0 n).2.2
  have hrhoHull : rho n ∈ Icc (mu 0) (mu 5) := by
    constructor
    · exact (hmono (show (0 : Fin 6) < 1 by decide)).le.trans hrho.1.le
    · exact hrho.2.le.trans
        (hmono (show (2 : Fin 6) < 5 by decide)).le
  have hsigmaHull : sigma n ∈ Icc (mu 0) (mu 5) := by
    constructor
    · exact (hmono (show (0 : Fin 6) < 3 by decide)).le.trans hsigma.1.le
    · exact hsigma.2.le.trans
        (hmono (show (4 : Fin 6) < 5 by decide)).le
  have hgap₁ : |mu 1 - sigma n| ≤ L := by
    have hmu1 := sixNode_mem_spectralHull
      (show SixNodeStrictOrder mu from
        ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩) 1
    dsimp only [L]
    rw [abs_le]
    constructor <;> linarith [hmu1.1, hmu1.2, hsigmaHull.1,
      hsigmaHull.2]
  have hgap₂ : |mu 2 - sigma n| ≤ L := by
    have hmu2 := sixNode_mem_spectralHull
      (show SixNodeStrictOrder mu from
        ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩) 2
    dsimp only [L]
    rw [abs_le]
    constructor <;> linarith [hmu2.1, hmu2.2, hsigmaHull.1,
      hsigmaHull.2]
  have hrec₁ := factorData.orderedCompletionRetraction_recovery_formula
    hlam completion hcard n 1
  have hrec₂ := factorData.orderedCompletionRetraction_recovery_formula
    hlam completion hcard n 2
  have hone : w n 1 ≤ C₁ * (rho n - mu 1) := by
    have hx : 0 ≤ rho n - mu 1 := sub_nonneg.mpr hrho.1.le
    calc
      w n 1 ≤ |w n 1| := le_abs_self _
      _ = |energy n| * |sixNodeNodalWeight mu 1| *
          (rho n - mu 1) * |mu 1 - sigma n| * |(cubic₁ n)⁻¹| := by
        change |orderedCompletionRetraction hlam completion hcard (N + n) 1| = _
        rw [hrec₁]
        simp only [energy, cubic₁, mu, w, div_eq_mul_inv, abs_mul]
        rw [abs_of_nonpos (sub_nonpos.mpr hrho.1.le)]
        ring
      _ ≤ BE * |sixNodeNodalWeight mu 1| *
          (rho n - mu 1) * L * B₁ := by gcongr
      _ = C₁ * (rho n - mu 1) := by dsimp only [C₁]; ring
  have htwo : w n 2 ≤ C₂ * (mu 2 - rho n) := by
    have hy : 0 ≤ mu 2 - rho n := sub_nonneg.mpr hrho.2.le
    calc
      w n 2 ≤ |w n 2| := le_abs_self _
      _ = |energy n| * |sixNodeNodalWeight mu 2| *
          (mu 2 - rho n) * |mu 2 - sigma n| * |(cubic₂ n)⁻¹| := by
        change |orderedCompletionRetraction hlam completion hcard (N + n) 2| = _
        rw [hrec₂]
        simp only [energy, cubic₂, mu, w, div_eq_mul_inv, abs_mul]
        rw [abs_of_nonneg hy]
        ring
      _ ≤ BE * |sixNodeNodalWeight mu 2| *
          (mu 2 - rho n) * L * B₂ := by gcongr
      _ = C₂ * (mu 2 - rho n) := by dsimp only [C₂]; ring
  simpa only [w, mu] using And.intro hone htwo

/-! ## Composition with the exact quotient variance -/

/-- The quotient value at every spectral node is the same two-column
physical-normal formula used at the exceptional omitted node. -/
theorem SixNodePseudoOrbitFactorSequenceData.factorQuotient_eval_eq_upperPhysicalColumns
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      mu w rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (i : Fin 6) :
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
        (factorData.block n).phase0.secondKind).eval (mu i) =
      (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum i mu)).eval (rho n) /
            (sigma n - rho n) *
          factorData.upperExceptionalPhysicalA n -
        (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum i mu)).eval (sigma n) *
          factorData.upperExceptionalPhysicalQ n := by
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum i mu)
  have hrsigma : rho n ≠ sigma n := ne_of_lt
    ((factorData.root0 n).2.1.2.trans
      (hord.2.2.1.trans (factorData.root0 n).2.2.1))
  have hKfac : (factorData.block n).phase0.secondKind =
      (Polynomial.X - Polynomial.C (rho n)) *
        (Polynomial.X - Polynomial.C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      (factorData.block n).phase0.secondKind_monic
      (factorData.root0 n).1
  have hKnode := (factorData.block n).phaseZero_secondKind_eval_node_ne_zero
    hord (factorData.root0 n) i
  have hralpha : rho n ≠ mu i := by
    intro hri
    have hz : (factorData.block n).phase0.secondKind.eval (mu i) = 0 := by
      rw [hKfac, hri]
      simp
    exact hKnode hz
  have hsalpha : sigma n ≠ mu i := by
    intro hsi
    have hz : (factorData.block n).phase0.secondKind.eval (mu i) = 0 := by
      rw [hKfac, hsi]
      simp
    exact hKnode hz
  have h := sixNodeExceptionalFactorQuotient_eval_physicalNormals
    (K := (factorData.block n).phase0.secondKind) (DJ := DJ)
    (U := (factorData.block n).normal0)
    (rho := rho n) (sigma := sigma n) (alpha := mu i)
    (factorData.block n).phase0.secondKind_monic
    hKfac hrsigma hralpha hsalpha
  have hfactor := sixNodeNodalPolynomial_eq_face_mul i mu
  rw [← hfactor] at h
  rw [h]
  unfold SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalA
    SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalQ
    SixNodePseudoOrbitFactorSequenceData.lowerIncomingNormal
    SixNodePseudoOrbitFactorSequenceData.upperIncomingNormal
  ring

/-- Upper-face phase-energy estimate in the adapted quotient. The
constant is uniform through both endpoints of the lower root interval and
requires no root-limit hypothesis. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptional_phaseEnergyIncrement_le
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
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
          |(factorData.block n).phase1.energy -
            (factorData.block n).phase0.energy| ≤
        KH *
          (sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              factorData.upperExceptionalPhysicalQ n ^ 2) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let wt : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, hendpoint⟩ :=
    factorData.exists_eventually_lowerRootEndpointWeights_le_gaps
      hlam hblock completion hcard
  let L := mu 5 - mu 0
  let g := mu 3 - mu 2
  let R := (L ^ 4 + L ^ 3) / g
  let D := L ^ 2
  let KA := 6 * (R ^ 2 * (C₁ * L + C₂ * L + D))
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
    (Lagrange.nodal Finset.univ
      (sixNodeFaceSpectrum i mu)).eval (rho n) / (sigma n - rho n)
  let B : Fin 6 → ℝ := fun i ↦
    (Lagrange.nodal Finset.univ
      (sixNodeFaceSpectrum i mu)).eval (sigma n)
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let d := sixNodeUpperExceptionalPivotDissipation mu rho n
  let a := factorData.upperExceptionalPhysicalA n
  let q := factorData.upperExceptionalPhysicalQ n
  let H₀ := (factorData.block n).phase0.energy
  let H₁ := (factorData.block n).phase1.energy
  have hrho : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  have hsigma : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  have hx : 0 ≤ rho n - mu 1 := sub_nonneg.mpr hrho.1
  have hy : 0 ≤ mu 2 - rho n := sub_nonneg.mpr hrho.2
  have hxL : rho n - mu 1 ≤ L := by
    dsimp only [L]
    have h01 := hord.1
    have h25 := (sixNodeStrictOrder_strictMono_phaseColumns hord)
      (show (2 : Fin 6) < 5 by decide)
    linarith
  have hyL : mu 2 - rho n ≤ L := by
    dsimp only [L]
    have h01 := hord.1
    have h25 := (sixNodeStrictOrder_strictMono_phaseColumns hord)
      (show (2 : Fin 6) < 5 by decide)
    linarith
  have hd : 0 ≤ d := by
    dsimp only [d, sixNodeUpperExceptionalPivotDissipation]
    exact mul_nonneg hx hy
  have hdD : d ≤ D := by
    dsimp only [d, D, sixNodeUpperExceptionalPivotDissipation]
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
    dsimp only [v, sixNodeUpperExceptionalOmittedMass]
    exact hw 4
  have hvOne : v ≤ 1 := by
    dsimp only [v, sixNodeUpperExceptionalOmittedMass]
    exact hwOne 4
  have hcolumns := abs_sixNode_faceNodal_div_rootGap_lowerColumn_le
    hord hrho hsigma
  dsimp only at hcolumns
  have hA : ∑ i : Fin 6, w i * (A i) ^ 2 ≤ KA * d := by
    apply weighted_column_sq_le_of_endpoint_gap_bounds
      (w := w) (A := A) (i₁ := 1) (i₂ := 2)
      (x := rho n - mu 1) (y := mu 2 - rho n)
      (d := d) (L := L) (D := D) (R := R) (C₁ := C₁) (C₂ := C₂)
      hx hy
    · rfl
    · exact hxL
    · exact hyL
    · exact hdD
    · exact hL
    · exact hD
    · exact hR
    · exact hC₁
    · exact hC₂
    · exact hw
    · exact hwOne
    · simpa only [w, wt, mu] using hend.1
    · simpa only [w, wt, mu] using hend.2
    · simpa only [A, R, L, g] using hcolumns.1
    · simpa only [A, R, L, g] using hcolumns.2.1
    · intro i hi1 hi2
      simpa only [A, R, L, g, d,
        sixNodeUpperExceptionalPivotDissipation] using
          hcolumns.2.2 i hi1 hi2
  have hB : ∑ i : Fin 6, w i * (B i) ^ 2 ≤ KB := by
    simpa only [B, KB, L] using
      weighted_sixNode_faceNodal_upperColumn_sq_le hord hw hwsum hsigma
  have hlinear (i : Fin 6) : Q i = A i * a - B i * q := by
    dsimp only [Q, A, B, a, q]
    have h := factorData.factorQuotient_eval_eq_upperPhysicalColumns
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
