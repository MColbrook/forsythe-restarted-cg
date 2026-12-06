module

public import ProofProject.PairSubmersionSinglePuncturedJet
public import ProofProject.SixNodeOneFaceRootOuterAnalyticQuotient
public import ProofProject.SixNodeBoundaryRootIncrementFirstJet
public import ProofProject.SixNodeBoundaryMovingRootIncrementTaylor
public import ProofProject.SixNodeSignedSourceRootOuterPositiveJet

@[expose] public section


/-!
# Punctured first jet of the one-face actual root quotient

When the signed missing amplitude is nonzero, a common zero of the two
moving normals is a regular fixed sheet with positive missing weight. The
exact root-return first-jet formula can therefore be divided by the amplitude square in the one-face outer factorization. This file retains the
full Frechet derivative, which is the input needed to extend the regularized
remainder across the zero-amplitude face.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 10000000

/-- Lower-endpoint punctured value and first jet of the named outer
quotient. -/
theorem eventually_sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient_punctured_jet
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C (lam alpha)) *
        (Polynomial.X - Polynomial.C sigma₀))
    (horder : lam alpha < sigma₀) :
    let W := sixNodeOneFaceWeight base alpha pivot
    let rho := sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
    let sigma := sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
    let q := sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
      lam base alpha pivot
    let z := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    let s := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        q p = 0 ∧
        fderiv ℝ q p =
          (((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
              (sixNodeNodalPolynomial lam).eval (rho p)) /
            (sigma p - rho p)) / p.2 ^ 2) • fderiv ℝ z p) := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigma : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let delta : Source → ℝ :=
    sixNodeOneFaceLowerRootIncrement lam base alpha pivot
  let q : Source → ℝ :=
    sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
      lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let s : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  change ∀ᶠ p : Source in nhds origin,
    z p = 0 → s p = 0 → p.2 ≠ 0 → q p = 0 ∧
      fderiv ℝ q p =
        (((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
            (sixNodeNodalPolynomial lam).eval (rho p)) /
          (sigma p - rho p)) / p.2 ^ 2) • fderiv ℝ z p)
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  have hW0 : W origin = base := by simp [W, origin]
  obtain ⟨hrhoA, hsigmaA⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK horder
  have hrho : ContDiffAt ℝ ⊤ rho origin := by
    simpa only [rho] using hrhoA.contDiffAt
  have hsigma : ContDiffAt ℝ ⊤ sigma origin := by
    simpa only [sigma] using hsigmaA.contDiffAt
  have hdelta : ContDiffAt ℝ ⊤ delta origin := by
    simpa only [delta] using
      (analyticAt_sixNodeOneFaceRootIncrements
        (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
          henergyNext hfixed hK horder).1.contDiffAt
  have hq : ContDiffAt ℝ ⊤ q origin := by
    simpa only [q] using
      (analyticAt_sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
        (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
          henergyNext hfixed hK horder).contDiffAt
  obtain ⟨hzA, hsA⟩ :=
    analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hK horder
  have hz : ContDiffAt ℝ ⊤ z origin := by
    simpa only [z] using hzA.contDiffAt
  have hs : ContDiffAt ℝ ⊤ s origin := by
    simpa only [s] using hsA.contDiffAt
  have hroots0 := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hrho0 : rho origin = lam alpha := by
    simpa only [rho] using hroots0.1
  have hsigma0 : sigma origin = sigma₀ := by
    simpa only [sigma] using hroots0.2
  have hrootOrder : ∀ᶠ p in nhds origin, rho p < sigma p := by
    have hc := hsigma.continuousAt.sub hrho.continuousAt
    have hpos : 0 < sigma origin - rho origin := by
      rw [hrho0, hsigma0]
      exact sub_pos.mpr horder
    filter_upwards [hc (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hregular : ∀ᶠ p in nhds origin,
      (finiteMomentGram 3 lam (W p)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W p) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam (W p))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam (W p)) ≠ 0 := by
    simpa only [W, origin] using
      (eventually_sixNodeOneFaceWeight_regular_denominators
        (alpha := alpha) (pivot := pivot)
          hdet henergy hdetNext henergyNext)
  have houter : ∀ᶠ p in nhds origin,
      delta p = p.2 ^ 2 * q p := by
    simpa only [delta, q, origin] using
      eventually_sixNodeOneFaceLowerRootIncrement_eq_sq_mul_analyticOuterQuotient
        (alpha := alpha) (pivot := pivot) hlam hap hbaseAlpha hdet henergy
          hdetNext henergyNext hfixed hK horder
  have houterEq : delta =ᶠ[nhds origin]
      (fun p : Source ↦ p.2 ^ 2 * q p) := houter
  have houterDeriv : fderiv ℝ delta =ᶠ[nhds origin]
      fderiv ℝ (fun p : Source ↦ p.2 ^ 2 * q p) := houterEq.fderiv
  have hWlocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 W p :=
    (hW.of_le (by simp)).eventually (by simp)
  have hrhoLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 rho p :=
    (hrho.of_le (by simp)).eventually (by simp)
  have hqLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 q p :=
    (hq.of_le (by simp)).eventually (by simp)
  have hdeltaLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 delta p :=
    (hdelta.of_le (by simp)).eventually (by simp)
  have hzLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 z p :=
    (hz.of_le (by simp)).eventually (by simp)
  have hall : ∀ᶠ p in nhds origin,
      ((finiteMomentGram 3 lam (W p)).det ≠ 0 ∧
        threeStepWeightEnergy lam (W p) ≠ 0 ∧
        (finiteMomentGram 3 lam (threeStepWeightMap lam (W p))).det ≠ 0 ∧
        threeStepWeightEnergy lam (threeStepWeightMap lam (W p)) ≠ 0) ∧
      rho p < sigma p ∧
      delta p = p.2 ^ 2 * q p ∧
      fderiv ℝ delta p = fderiv ℝ (fun r : Source ↦ r.2 ^ 2 * q r) p ∧
      ContDiffAt ℝ 1 W p ∧ ContDiffAt ℝ 1 rho p ∧
      ContDiffAt ℝ 1 q p ∧ ContDiffAt ℝ 1 delta p ∧
      ContDiffAt ℝ 1 z p := by
    filter_upwards [hregular, hrootOrder, houter, houterDeriv,
      hWlocal, hrhoLocal, hqLocal, hdeltaLocal, hzLocal] with
      p hreg hrs hout houtD hWp hrp hqp hdp hzp
    exact ⟨hreg, hrs, hout, houtD, hWp, hrp, hqp, hdp, hzp⟩
  rcases mem_nhds_iff.1 hall with ⟨V, hVsub, hVopen, horiginV⟩
  filter_upwards [hVopen.mem_nhds horiginV] with p hpV
  intro hz0 hs0 ha
  obtain ⟨hreg, hrs, hfactor, hfactorD, hWp, hrp,
    hqp, hdp, hzp⟩ := hVsub hpV
  let w := W p
  let rhoP := rho p
  let sigmaP := sigma p
  let U := sixNodeExplicitFactorNormal lam w
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have hUrho : U.eval rhoP = 0 := by
    simpa [U, w, rhoP, z, W, rho,
      sixNodeOneFaceCurrentLowerMovingNormal] using hz0
  have hUsigma : U.eval sigmaP = 0 := by
    simpa [U, w, sigmaP, s, W, sigma,
      sixNodeOneFaceCurrentUpperMovingNormal] using hs0
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hdegree (ne_of_lt hrs) hUrho hUsigma
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeOneFaceWeight hsum alpha pivot p
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hUzero
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hreg.1 hreg.2.1
  have hKroots : K =
      (Polynomial.X - Polynomial.C rhoP) *
        (Polynomial.X - Polynomial.C sigmaP) := by
    have hlowerDef : rhoP = sixNodeLowerRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    have hupperDef : sigmaP = sixNodeUpperRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    rw [hlowerDef, hupperDef]
    exact monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW
  have hdeltaZero : delta p = 0 := by
    simp [delta, sixNodeOneFaceLowerRootIncrement,
      sixNodeOneFaceReturnedLowerRoot,
      sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentQuadraticCoefficients, w, W, hreturn]
  have hqZero : q p = 0 := by
    have ha2 : p.2 ^ 2 ≠ 0 := pow_ne_zero 2 ha
    rw [hdeltaZero] at hfactor
    exact (mul_eq_zero.mp hfactor.symm).resolve_left ha2
  refine ⟨hqZero, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hregAround : ∀ᶠ r in nhds p,
      (finiteMomentGram 3 lam (W r)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W r) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam (W r))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam (W r)) ≠ 0 := by
    filter_upwards [hVopen.mem_nhds hpV] with r hrV
    exact (hVsub hrV).1
  have hzJetRaw :=
    fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
      (W := W) (r := rho) (p := p) (v := v) hlam hWp hrp rfl rfl
      hUzero hreg hregAround
  have hzJet : (fderiv ℝ z p) v =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w ((fderiv ℝ W p) v)).eval
          rhoP := by
    have hzFun : z = fun x ↦
        (sixNodeExplicitFactorNormal lam (W x)).eval (rho x) := by rfl
    rw [hzFun]
    simpa only [w, rhoP] using hzJetRaw
  let deltaWeight : (Fin 6 → ℝ) → ℝ := fun u ↦
    sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam u)) -
      sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam u)
  have hdeltaWeightDiff : DifferentiableAt ℝ deltaWeight w :=
    (contDiffAt_sixNodeWeightRootIncrements_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW hKroots hrs).1
        |>.differentiableAt (by simp)
  have hdeltaFun : delta = deltaWeight ∘ W := by rfl
  have hdeltaChain : (fderiv ℝ delta p) v =
      (fderiv ℝ deltaWeight w) ((fderiv ℝ W p) v) := by
    rw [hdeltaFun, fderiv_comp p hdeltaWeightDiff
      (hWp.differentiableAt (by norm_num))]
    rfl
  have hweightJet := fderiv_sixNodeWeightLowerRootIncrement_apply_exact_of_regular
    (w := w) (z := (fderiv ℝ W p) v) (rho := rhoP) (sigma := sigmaP)
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW hKroots hrs
  have hdeltaJet : (fderiv ℝ delta p) v =
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rhoP *
          (fderiv ℝ z p) v) / (sigmaP - rhoP)) := by
    rw [hdeltaChain, hweightJet, hzJet]
  have hampDiff : Differentiable ℝ (fun r : Source ↦ r.2 ^ 2) := by
    fun_prop
  have hprod : fderiv ℝ (fun r : Source ↦ r.2 ^ 2 * q r) p =
      p.2 ^ 2 • fderiv ℝ q p +
        q p • fderiv ℝ (fun r : Source ↦ r.2 ^ 2) p :=
    fderiv_fun_mul (hampDiff p) (hqp.differentiableAt (by norm_num))
  have hfactorApply := congrArg
    (fun L : Source →L[ℝ] ℝ ↦ L v) hfactorD
  rw [hprod] at hfactorApply
  have houterJet : p.2 ^ 2 * (fderiv ℝ q p) v =
      (fderiv ℝ delta p) v := by
    simpa [hqZero] using hfactorApply.symm
  have ha2 : p.2 ^ 2 ≠ 0 := pow_ne_zero 2 ha
  change (fderiv ℝ q p) v =
    (((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
        (sixNodeNodalPolynomial lam).eval (rho p)) /
      (sigma p - rho p)) / p.2 ^ 2) * (fderiv ℝ z p) v)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff ha2).2
  calc
    (fderiv ℝ q p) v * p.2 ^ 2 =
        p.2 ^ 2 * (fderiv ℝ q p) v := by ring
    _ = (fderiv ℝ delta p) v := houterJet
    _ = (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rhoP *
          (fderiv ℝ z p) v) / (sigmaP - rhoP)) := hdeltaJet
    _ = (((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
          (sixNodeNodalPolynomial lam).eval (rho p)) /
        (sigma p - rho p)) * (fderiv ℝ z p) v := by
      dsimp only [w, rhoP, sigmaP]
      ring

/-- Upper-endpoint punctured value and first jet of the named outer
quotient. -/
theorem eventually_sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient_punctured_jet
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho₀) *
        (Polynomial.X - Polynomial.C (lam alpha)))
    (horder : rho₀ < lam alpha) :
    let W := sixNodeOneFaceWeight base alpha pivot
    let rho := sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
    let sigma := sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
    let q := sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
      lam base alpha pivot
    let z := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    let s := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        q p = 0 ∧
        fderiv ℝ q p =
          (((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
              (sixNodeNodalPolynomial lam).eval (sigma p)) /
            (rho p - sigma p)) / p.2 ^ 2) • fderiv ℝ z p) := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigma : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let delta : Source → ℝ :=
    sixNodeOneFaceUpperRootIncrement lam base alpha pivot
  let q : Source → ℝ :=
    sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
      lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let s : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  change ∀ᶠ p : Source in nhds origin,
    z p = 0 → s p = 0 → p.2 ≠ 0 → q p = 0 ∧
      fderiv ℝ q p =
        (((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
            (sixNodeNodalPolynomial lam).eval (sigma p)) /
          (rho p - sigma p)) / p.2 ^ 2) • fderiv ℝ z p)
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  have hW0 : W origin = base := by simp [W, origin]
  obtain ⟨hrhoA, hsigmaA⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK horder
  have hrho : ContDiffAt ℝ ⊤ rho origin := by
    simpa only [rho] using hrhoA.contDiffAt
  have hsigma : ContDiffAt ℝ ⊤ sigma origin := by
    simpa only [sigma] using hsigmaA.contDiffAt
  have hdelta : ContDiffAt ℝ ⊤ delta origin := by
    simpa only [delta] using
      (analyticAt_sixNodeOneFaceRootIncrements
        (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
          henergyNext hfixed hK horder).2.contDiffAt
  have hq : ContDiffAt ℝ ⊤ q origin := by
    simpa only [q] using
      (analyticAt_sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
        (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
          henergyNext hfixed hK horder).contDiffAt
  obtain ⟨hsA, hzA⟩ :=
    analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hK horder
  have hz : ContDiffAt ℝ ⊤ z origin := by
    simpa only [z] using hzA.contDiffAt
  have hs : ContDiffAt ℝ ⊤ s origin := by
    simpa only [s] using hsA.contDiffAt
  have hroots0 := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hrho0 : rho origin = rho₀ := by
    simpa only [rho] using hroots0.1
  have hsigma0 : sigma origin = lam alpha := by
    simpa only [sigma] using hroots0.2
  have hrootOrder : ∀ᶠ p in nhds origin, rho p < sigma p := by
    have hc := hsigma.continuousAt.sub hrho.continuousAt
    have hpos : 0 < sigma origin - rho origin := by
      rw [hrho0, hsigma0]
      exact sub_pos.mpr horder
    filter_upwards [hc (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hregular : ∀ᶠ p in nhds origin,
      (finiteMomentGram 3 lam (W p)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W p) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam (W p))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam (W p)) ≠ 0 := by
    simpa only [W, origin] using
      (eventually_sixNodeOneFaceWeight_regular_denominators
        (alpha := alpha) (pivot := pivot)
          hdet henergy hdetNext henergyNext)
  have houter : ∀ᶠ p in nhds origin,
      delta p = p.2 ^ 2 * q p := by
    simpa only [delta, q, origin] using
      eventually_sixNodeOneFaceUpperRootIncrement_eq_sq_mul_analyticOuterQuotient
        (alpha := alpha) (pivot := pivot) hlam hap hbaseAlpha hdet henergy
          hdetNext henergyNext hfixed hK horder
  have houterEq : delta =ᶠ[nhds origin]
      (fun p : Source ↦ p.2 ^ 2 * q p) := houter
  have houterDeriv : fderiv ℝ delta =ᶠ[nhds origin]
      fderiv ℝ (fun p : Source ↦ p.2 ^ 2 * q p) := houterEq.fderiv
  have hWlocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 W p :=
    (hW.of_le (by simp)).eventually (by simp)
  have hsigmaLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 sigma p :=
    (hsigma.of_le (by simp)).eventually (by simp)
  have hqLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 q p :=
    (hq.of_le (by simp)).eventually (by simp)
  have hdeltaLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 delta p :=
    (hdelta.of_le (by simp)).eventually (by simp)
  have hzLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 z p :=
    (hz.of_le (by simp)).eventually (by simp)
  have hall : ∀ᶠ p in nhds origin,
      ((finiteMomentGram 3 lam (W p)).det ≠ 0 ∧
        threeStepWeightEnergy lam (W p) ≠ 0 ∧
        (finiteMomentGram 3 lam (threeStepWeightMap lam (W p))).det ≠ 0 ∧
        threeStepWeightEnergy lam (threeStepWeightMap lam (W p)) ≠ 0) ∧
      rho p < sigma p ∧
      delta p = p.2 ^ 2 * q p ∧
      fderiv ℝ delta p = fderiv ℝ (fun r : Source ↦ r.2 ^ 2 * q r) p ∧
      ContDiffAt ℝ 1 W p ∧ ContDiffAt ℝ 1 sigma p ∧
      ContDiffAt ℝ 1 q p ∧ ContDiffAt ℝ 1 delta p ∧
      ContDiffAt ℝ 1 z p := by
    filter_upwards [hregular, hrootOrder, houter, houterDeriv,
      hWlocal, hsigmaLocal, hqLocal, hdeltaLocal, hzLocal] with
      p hreg hrs hout houtD hWp hsp hqp hdp hzp
    exact ⟨hreg, hrs, hout, houtD, hWp, hsp, hqp, hdp, hzp⟩
  rcases mem_nhds_iff.1 hall with ⟨V, hVsub, hVopen, horiginV⟩
  filter_upwards [hVopen.mem_nhds horiginV] with p hpV
  intro hz0 hs0 ha
  obtain ⟨hreg, hrs, hfactor, hfactorD, hWp, hsp,
    hqp, hdp, hzp⟩ := hVsub hpV
  let w := W p
  let rhoP := rho p
  let sigmaP := sigma p
  let U := sixNodeExplicitFactorNormal lam w
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have hUrho : U.eval rhoP = 0 := by
    simpa [U, w, rhoP, s, W, rho,
      sixNodeOneFaceCurrentLowerMovingNormal] using hs0
  have hUsigma : U.eval sigmaP = 0 := by
    simpa [U, w, sigmaP, z, W, sigma,
      sixNodeOneFaceCurrentUpperMovingNormal] using hz0
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hdegree (ne_of_lt hrs) hUrho hUsigma
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeOneFaceWeight hsum alpha pivot p
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hUzero
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hreg.1 hreg.2.1
  have hKroots : K =
      (Polynomial.X - Polynomial.C rhoP) *
        (Polynomial.X - Polynomial.C sigmaP) := by
    have hlowerDef : rhoP = sixNodeLowerRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    have hupperDef : sigmaP = sixNodeUpperRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    rw [hlowerDef, hupperDef]
    exact monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW
  have hdeltaZero : delta p = 0 := by
    simp [delta, sixNodeOneFaceUpperRootIncrement,
      sixNodeOneFaceReturnedUpperRoot,
      sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentQuadraticCoefficients, w, W, hreturn]
  have hqZero : q p = 0 := by
    have ha2 : p.2 ^ 2 ≠ 0 := pow_ne_zero 2 ha
    rw [hdeltaZero] at hfactor
    exact (mul_eq_zero.mp hfactor.symm).resolve_left ha2
  refine ⟨hqZero, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hregAround : ∀ᶠ r in nhds p,
      (finiteMomentGram 3 lam (W r)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W r) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam (W r))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam (W r)) ≠ 0 := by
    filter_upwards [hVopen.mem_nhds hpV] with r hrV
    exact (hVsub hrV).1
  have hzJetRaw :=
    fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
      (W := W) (r := sigma) (p := p) (v := v) hlam hWp hsp rfl rfl
      hUzero hreg hregAround
  have hzJet : (fderiv ℝ z p) v =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w ((fderiv ℝ W p) v)).eval
          sigmaP := by
    have hzFun : z = fun x ↦
        (sixNodeExplicitFactorNormal lam (W x)).eval (sigma x) := by rfl
    rw [hzFun]
    simpa only [w, sigmaP] using hzJetRaw
  let deltaWeight : (Fin 6 → ℝ) → ℝ := fun u ↦
    sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam u)) -
      sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam u)
  have hdeltaWeightDiff : DifferentiableAt ℝ deltaWeight w :=
    (contDiffAt_sixNodeWeightRootIncrements_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW hKroots hrs).2
        |>.differentiableAt (by simp)
  have hdeltaFun : delta = deltaWeight ∘ W := by rfl
  have hdeltaChain : (fderiv ℝ delta p) v =
      (fderiv ℝ deltaWeight w) ((fderiv ℝ W p) v) := by
    rw [hdeltaFun, fderiv_comp p hdeltaWeightDiff
      (hWp.differentiableAt (by norm_num))]
    rfl
  have hweightJet := fderiv_sixNodeWeightUpperRootIncrement_apply_exact_of_regular
    (w := w) (z := (fderiv ℝ W p) v) (rho := rhoP) (sigma := sigmaP)
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW hKroots hrs
  have hdeltaJet : (fderiv ℝ delta p) v =
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigmaP *
          (fderiv ℝ z p) v) / (rhoP - sigmaP)) := by
    rw [hdeltaChain, hweightJet, hzJet]
  have hampDiff : Differentiable ℝ (fun r : Source ↦ r.2 ^ 2) := by
    fun_prop
  have hprod : fderiv ℝ (fun r : Source ↦ r.2 ^ 2 * q r) p =
      p.2 ^ 2 • fderiv ℝ q p +
        q p • fderiv ℝ (fun r : Source ↦ r.2 ^ 2) p :=
    fderiv_fun_mul (hampDiff p) (hqp.differentiableAt (by norm_num))
  have hfactorApply := congrArg
    (fun L : Source →L[ℝ] ℝ ↦ L v) hfactorD
  rw [hprod] at hfactorApply
  have houterJet : p.2 ^ 2 * (fderiv ℝ q p) v =
      (fderiv ℝ delta p) v := by
    simpa [hqZero] using hfactorApply.symm
  have ha2 : p.2 ^ 2 ≠ 0 := pow_ne_zero 2 ha
  change (fderiv ℝ q p) v =
    (((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
        (sixNodeNodalPolynomial lam).eval (sigma p)) /
      (rho p - sigma p)) / p.2 ^ 2) * (fderiv ℝ z p) v)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff ha2).2
  calc
    (fderiv ℝ q p) v * p.2 ^ 2 =
        p.2 ^ 2 * (fderiv ℝ q p) v := by ring
    _ = (fderiv ℝ delta p) v := houterJet
    _ = (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigmaP *
          (fderiv ℝ z p) v) / (rhoP - sigmaP)) := hdeltaJet
    _ = (((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
          (sixNodeNodalPolynomial lam).eval (sigma p)) /
        (rho p - sigma p)) * (fderiv ℝ z p) v := by
      dsimp only [w, rhoP, sigmaP]
      ring

end

end ProofProject
