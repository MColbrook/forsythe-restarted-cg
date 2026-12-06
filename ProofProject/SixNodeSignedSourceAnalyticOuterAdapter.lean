module

public import ProofProject.SixNodeSignedSourceActualColonAdapter
public import ProofProject.SixNodeSignedEndpointAnalyticOuterQuotient

@[expose] public section


/-!
# Analytic actual-source outer quotients and moving normals

This module connects the explicit analytic square quotients to the existing
raw collision-order consumer. It also records analyticity of the actual
moving normal germs, so the remaining collision assertions are statements in the real-analytic germ ring.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

private theorem analyticAt_pi_apply_factor (i : Fin n) (w : Fin n → ℝ) :
    AnalyticAt ℝ (fun v : Fin n → ℝ ↦ v i) w :=
  (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w

/-! ## Analyticity of the explicit affine normal -/

theorem analyticAt_sixNodeCanonicalCubic_coeff
    {lam w : Fin 6 → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (n : ℕ) :
    AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam v).coeff n) w := by
  have ha : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦ generalMonicCoefficients 3 lam v) w :=
    analyticAt_generalMonicCoefficients_three lam hdet
  have haj (j : Fin 3) : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦ generalMonicCoefficients 3 lam v j) w :=
    (analyticAt_pi_apply_factor j _).comp ha
  by_cases h0 : n = 0
  · subst n
    simpa [sixNodeCanonicalCubic] using haj (0 : Fin 3)
  by_cases h1 : n = 1
  · subst n
    simpa [sixNodeCanonicalCubic] using haj (1 : Fin 3)
  by_cases h2 : n = 2
  · subst n
    simpa [sixNodeCanonicalCubic] using haj (2 : Fin 3)
  by_cases h3 : n = 3
  · subst n
    simpa [sixNodeCanonicalCubic] using
      (analyticAt_const : AnalyticAt ℝ
        (fun _ : Fin 6 → ℝ ↦ (1 : ℝ)) w)
  · have h0' : 0 ≠ n := Ne.symm h0
    have h1' : 1 ≠ n := Ne.symm h1
    have h2' : 2 ≠ n := Ne.symm h2
    have h3' : 3 ≠ n := Ne.symm h3
    simpa [sixNodeCanonicalCubic, Polynomial.coeff_X, Polynomial.coeff_C,
      h0, h1, h2, h3, h0', h1', h2', h3'] using
      (analyticAt_const : AnalyticAt ℝ
        (fun _ : Fin 6 → ℝ ↦ (0 : ℝ)) w)

theorem analyticAt_sixNodeExplicitFactorProduct_coeff
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (n : ℕ) :
    AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorProduct lam v).coeff n) w := by
  have hmap : AnalyticAt ℝ (threeStepWeightMap lam) w :=
    analyticAt_threeStepWeightMap lam hdet henergy
  have hK (k : ℕ) : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitRecoveredQuadratic lam v).coeff k) w :=
    analyticAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet henergy k
  have hP (k : ℕ) : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam v).coeff k) w :=
    analyticAt_sixNodeCanonicalCubic_coeff hdet k
  have hQ (k : ℕ) : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)).coeff k) w :=
    (analyticAt_sixNodeCanonicalCubic_coeff hdetNext k).comp hmap
  unfold sixNodeExplicitFactorProduct
  simp only [Polynomial.coeff_mul]
  apply Finset.analyticAt_fun_sum
  intro ab hab
  apply AnalyticAt.mul
  · apply Finset.analyticAt_fun_sum
    intro cd hcd
    exact (hK cd.1).mul (hP cd.2)
  · exact hQ ab.2

theorem analyticAt_sixNodeExplicitFactorQuotient_coeff
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (j : Fin 3) :
    AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorQuotient lam v).coeff (j : ℕ)) w := by
  have hG (n : ℕ) : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorProduct lam v).coeff n) w :=
    analyticAt_sixNodeExplicitFactorProduct_coeff
      hlam hdet henergy hdetNext n
  fin_cases j
  · simp only [sixNodeExplicitFactorQuotient,
      sixNodeMonicSexticTopQuotient_coeff_zero]
    exact (hG 6).sub
      (analyticAt_const.mul ((hG 7).sub (analyticAt_const.mul (hG 8)))) |>.sub
        (analyticAt_const.mul (hG 8))
  · simp only [sixNodeExplicitFactorQuotient,
      sixNodeMonicSexticTopQuotient_coeff_one]
    exact (hG 7).sub (analyticAt_const.mul (hG 8))
  · simp only [sixNodeExplicitFactorQuotient,
      sixNodeMonicSexticTopQuotient_coeff_two]
    exact hG 8

theorem analyticAt_sixNodeExplicitFactorNormal_coeff
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (j : Fin 2) :
    AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w := by
  unfold sixNodeExplicitFactorNormal
  simp only [Polynomial.coeff_sub]
  exact (analyticAt_sixNodeExplicitFactorQuotient_coeff
      hlam hdet henergy hdetNext (Fin.castLE (by omega) j)).sub
    (analyticAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet henergy j)

/-! ## Analytic actual moving-normal germs -/

theorem analyticAt_sixNodeSignedEndpointCurrentLowerMovingNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot
  let U := fun p ↦ sixNodeExplicitFactorNormal lam (W p)
  have hW : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeSignedEndpointWeight base gamma beta pivot origin
  have hW0 : W origin = base := by
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hcoeff (j : Fin 2) : AnalyticAt ℝ
      (fun p ↦ (U p).coeff (j : ℕ)) origin := by
    have houter := analyticAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houterAt : AnalyticAt ℝ
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (W origin) := by
      rw [hW0]
      exact houter
    exact houterAt.comp hW
  have hrho : AnalyticAt ℝ rho origin :=
    analyticAt_sixNodeSignedEndpointCurrentLowerRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  let explicit := fun p ↦ (U p).coeff 1 * rho p + (U p).coeff 0
  have hexplicit : AnalyticAt ℝ explicit origin :=
    (hcoeff 1).mul hrho |>.add (hcoeff 0)
  have hregular :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have heq : sixNodeSignedEndpointCurrentLowerMovingNormal
      lam base gamma beta pivot =ᶠ[nhds origin] explicit := by
    filter_upwards [hregular] with p hp
    have hdegree : (U p).natDegree ≤ 1 :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    exact affinePolynomial_eval_eq_coefficients hdegree (rho p)
  exact hexplicit.congr heq.symm

theorem analyticAt_sixNodeSignedEndpointCurrentUpperMovingNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot
  let U := fun p ↦ sixNodeExplicitFactorNormal lam (W p)
  have hW : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeSignedEndpointWeight base gamma beta pivot origin
  have hW0 : W origin = base := by
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hcoeff (j : Fin 2) : AnalyticAt ℝ
      (fun p ↦ (U p).coeff (j : ℕ)) origin := by
    have houter := analyticAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houterAt : AnalyticAt ℝ
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (W origin) := by
      rw [hW0]
      exact houter
    exact houterAt.comp hW
  have hsigma : AnalyticAt ℝ sigma origin :=
    analyticAt_sixNodeSignedEndpointCurrentUpperRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  let explicit := fun p ↦ (U p).coeff 1 * sigma p + (U p).coeff 0
  have hexplicit : AnalyticAt ℝ explicit origin :=
    (hcoeff 1).mul hsigma |>.add (hcoeff 0)
  have hregular :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have heq : sixNodeSignedEndpointCurrentUpperMovingNormal
      lam base gamma beta pivot =ᶠ[nhds origin] explicit := by
    filter_upwards [hregular] with p hp
    have hdegree : (U p).natDegree ≤ 1 :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    exact affinePolynomial_eval_eq_coefficients hdegree (sigma p)
  exact hexplicit.congr heq.symm

/-! ## Collision-order analytic germs -/

theorem analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 := by
  have houter := analyticAt_sixNodeSignedEndpointCurrentLowerMovingNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hpack : AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawColonPack
        (gamma := gamma) (beta := beta)) 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.1.2, p.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : sixNodeSignedEndpointLowerRawColonPack
      (gamma := gamma) (beta := beta) 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have houterAt : AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawColonPack
        (gamma := gamma) (beta := beta) 0) := by
    rw [hpack0]
    exact houter
  exact houterAt.comp hpack

theorem analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0 := by
  have houter := analyticAt_sixNodeSignedEndpointCurrentUpperMovingNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hpack : AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawColonPack
        (gamma := gamma) (beta := beta)) 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.1.2, p.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : sixNodeSignedEndpointLowerRawColonPack
      (gamma := gamma) (beta := beta) 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have houterAt : AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawColonPack
        (gamma := gamma) (beta := beta) 0) := by
    rw [hpack0]
    exact houter
  exact houterAt.comp hpack

theorem analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0 := by
  have houter := analyticAt_sixNodeSignedEndpointCurrentUpperMovingNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hpack : AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawColonPack
        (gamma := gamma) (beta := beta)) 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.2, p.1.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))
  have hpack0 : sixNodeSignedEndpointUpperRawColonPack
      (gamma := gamma) (beta := beta) 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have houterAt : AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawColonPack
        (gamma := gamma) (beta := beta) 0) := by
    rw [hpack0]
    exact houter
  exact houterAt.comp hpack

theorem analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0 := by
  have houter := analyticAt_sixNodeSignedEndpointCurrentLowerMovingNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hpack : AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawColonPack
        (gamma := gamma) (beta := beta)) 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.2, p.1.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))
  have hpack0 : sixNodeSignedEndpointUpperRawColonPack
      (gamma := gamma) (beta := beta) 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have houterAt : AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawColonPack
        (gamma := gamma) (beta := beta) 0) := by
    rw [hpack0]
    exact houter
  exact houterAt.comp hpack

/-! ## The named actual analytic outer quotients -/

/-- Lower analytic quotient in the collision ordering used by the colon
consumer. -/
def sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ :=
  sixNodeSignedEndpointLowerRawOuterQuotient
    (sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot)

/-- Reflected upper analytic quotient in collision ordering. -/
def sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ :=
  sixNodeSignedEndpointUpperRawOuterQuotient
    (sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot)

theorem analyticAt_sixNodeSignedEndpointLowerRawOuterQuotient
    {gamma beta : Fin 6}
    {q : SixNodeSignedEndpointLowerPassive gamma beta × ℝ → ℝ}
    (hq : AnalyticAt ℝ q 0) :
    AnalyticAt ℝ (sixNodeSignedEndpointLowerRawOuterQuotient q) 0 := by
  have hpack : AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawOuterPack
        (gamma := gamma) (beta := beta)) 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        ((p.1.1, p.2), p.1.2)) 0
    exact ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
      (analyticAt_snd.comp analyticAt_fst)
  have hpack0 : sixNodeSignedEndpointLowerRawOuterPack
      (gamma := gamma) (beta := beta) 0 = 0 := by
    rfl
  have hqAt : AnalyticAt ℝ q
      (sixNodeSignedEndpointLowerRawOuterPack
        (gamma := gamma) (beta := beta) 0) := by
    rw [hpack0]
    exact hq
  exact hqAt.comp hpack

theorem analyticAt_sixNodeSignedEndpointUpperRawOuterQuotient
    {gamma beta : Fin 6}
    {q : SixNodeSignedEndpointUpperPassive gamma beta × ℝ → ℝ}
    (hq : AnalyticAt ℝ q 0) :
    AnalyticAt ℝ (sixNodeSignedEndpointUpperRawOuterQuotient q) 0 := by
  have hpack : AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawOuterPack
        (gamma := gamma) (beta := beta)) 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        ((p.1.1, p.2), p.1.2)) 0
    exact ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
      (analyticAt_snd.comp analyticAt_fst)
  have hpack0 : sixNodeSignedEndpointUpperRawOuterPack
      (gamma := gamma) (beta := beta) 0 = 0 := by
    rfl
  have hqAt : AnalyticAt ℝ q
      (sixNodeSignedEndpointUpperRawOuterPack
        (gamma := gamma) (beta := beta) 0) := by
    rw [hpack0]
    exact hq
  exact hqAt.comp hpack

theorem analyticAt_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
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
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
        lam base gamma beta pivot) 0 := by
  apply analyticAt_sixNodeSignedEndpointLowerRawOuterQuotient
  exact
    analyticAt_sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder

theorem analyticAt_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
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
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
        lam base gamma beta pivot) 0 := by
  apply analyticAt_sixNodeSignedEndpointUpperRawOuterQuotient
  exact
    analyticAt_sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder

/-- Constant term of the actual lower quotient after reordering into the
collision coordinates used by the local colon consumer. -/
theorem sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_origin_eq_zero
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
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
        lam base gamma beta pivot 0 = 0 := by
  simpa [sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient,
    sixNodeSignedEndpointLowerRawOuterQuotient,
    sixNodeSignedEndpointLowerRawOuterPack,
    sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized,
    sixNodeSignedEndpointWeightChartOrigin] using
      sixNodeSignedEndpointLowerAnalyticOuterQuotient_origin_eq_zero
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder

/-- Reflected constant term in the upper collision ordering. -/
theorem sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_origin_eq_zero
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
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
        lam base gamma beta pivot 0 = 0 := by
  simpa [sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient,
    sixNodeSignedEndpointUpperRawOuterQuotient,
    sixNodeSignedEndpointUpperRawOuterPack,
    sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized,
    sixNodeSignedEndpointWeightChartOrigin] using
      sixNodeSignedEndpointUpperAnalyticOuterQuotient_origin_eq_zero
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder

theorem eventually_sixNodeSignedEndpointLowerRootIncrement_eq_sq_mul_namedAnalyticQuotient
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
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
    ∀ᶠ p in nhds
        (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
      sixNodeSignedEndpointLowerRootIncrementParameterized
          lam base gamma beta pivot p =
        p.2 ^ 2 *
          sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
            lam base gamma beta pivot p := by
  let embed : SixNodeSignedEndpointLowerPassive gamma beta × ℝ →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1.1, (p.2, p.1.2))
  have hembed : ContinuousAt embed 0 := by
    dsimp only [embed]
    fun_prop
  have hembed0 : embed 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have hembedT : Tendsto embed (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa only [hembed0] using hembed.tendsto
  have hfactor :=
    eventually_sixNodeSignedEndpointLowerRootIncrement_eq_weight_mul_analyticOuterQuotient
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  filter_upwards [hembedT.eventually hfactor] with p hp
  simpa only [embed,
    sixNodeSignedEndpointLowerRootIncrementParameterized,
    sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized,
    sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp] using hp

theorem eventually_sixNodeSignedEndpointUpperRootIncrement_eq_sq_mul_namedAnalyticQuotient
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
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
    ∀ᶠ p in nhds
        (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
      sixNodeSignedEndpointUpperRootIncrementParameterized
          lam base gamma beta pivot p =
        p.2 ^ 2 *
          sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
            lam base gamma beta pivot p := by
  let embed : SixNodeSignedEndpointUpperPassive gamma beta × ℝ →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1.1, (p.1.2, p.2))
  have hembed : ContinuousAt embed 0 := by
    dsimp only [embed]
    fun_prop
  have hembed0 : embed 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have hembedT : Tendsto embed (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa only [hembed0] using hembed.tendsto
  have hfactor :=
    eventually_sixNodeSignedEndpointUpperRootIncrement_eq_weight_mul_analyticOuterQuotient
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  filter_upwards [hembedT.eventually hfactor] with p hp
  simpa only [embed,
    sixNodeSignedEndpointUpperRootIncrementParameterized,
    sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized,
    sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp] using hp

/-! ## Direct connection to the existing colon normal-form consumer -/

/-- The lower actual-source consumer with its outer quotient fixed to the
explicit analytic quotient.  Thus its only remaining geometric inputs are
the square-ideal jet, the horizontal colon cancellation, and the associated
face membership. -/
theorem exists_sixNodeSignedEndpointLowerRootIncrement_namedAnalyticOuter_raw_colon_normalForm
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
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    {L b d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : ContinuousAt L 0)
    (hu : ContinuousAt u 0)
    (hb : AnalyticAt ℝ b 0)
    (hjet : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
          lam base gamma beta pivot p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p * L p +
          sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * b p)
    (hcolonCancel : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hface : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot ^ 2 * b)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerRootIncrement
            lam base gamma beta pivot
              (sixNodeSignedEndpointLowerRawColonPack p) =
          p.1.2 ^ 2 *
            (sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * A p +
              d p *
                sixNodeSignedEndpointLowerRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  let qOuter :=
    sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  have hqOuter : AnalyticAt ℝ qOuter 0 :=
    analyticAt_sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  have houter : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
      sixNodeSignedEndpointLowerRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p := by
    simpa only [qOuter] using
      eventually_sixNodeSignedEndpointLowerRootIncrement_eq_sq_mul_namedAnalyticQuotient
        (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder
  have hjet' : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerRawOuterQuotient qOuter p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p * L p +
          sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * b p := by
    simpa only [qOuter,
      sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient] using hjet
  exact exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_normalForm
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta hqOuter.contDiffAt houter hL hu hb hjet'
        hcolonCancel hface hrecovery

/-- Reflected upper actual-source consumer with the named analytic quotient. -/
theorem exists_sixNodeSignedEndpointUpperRootIncrement_namedAnalyticOuter_raw_colon_normalForm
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
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    {L b d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : ContinuousAt L 0)
    (hu : ContinuousAt u 0)
    (hb : AnalyticAt ℝ b 0)
    (hjet : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
          lam base gamma beta pivot p =
        sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p * L p +
          sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * b p)
    (hcolonCancel : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hface : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot ^ 2 * b)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperRootIncrement
            lam base gamma beta pivot
              (sixNodeSignedEndpointUpperRawColonPack p) =
          p.1.2 ^ 2 *
            (sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p * A p +
              d p *
                sixNodeSignedEndpointUpperRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  let qOuter :=
    sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  have hqOuter : AnalyticAt ℝ qOuter 0 :=
    analyticAt_sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  have houter : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
      sixNodeSignedEndpointUpperRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p := by
    simpa only [qOuter] using
      eventually_sixNodeSignedEndpointUpperRootIncrement_eq_sq_mul_namedAnalyticQuotient
        (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder
  have hjet' : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperRawOuterQuotient qOuter p =
        sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p * L p +
          sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * b p := by
    simpa only [qOuter,
      sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient] using hjet
  exact exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_normalForm
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta hqOuter.contDiffAt houter hL hu hb hjet'
        hcolonCancel hface hrecovery

end

end ProofProject
