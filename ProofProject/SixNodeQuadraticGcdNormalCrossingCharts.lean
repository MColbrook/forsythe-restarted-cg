module

public import ProofProject.SixNodeQuadraticGcdPrimaryStraightenedCharts
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnQuadraticNormalCrossing

@[expose] public section


/-!
# Normal-crossing charts on the proper quadratic-gcd stratum

This file completes the geometric input left after primary straightening.
The roots of the recovered endpoint quadratic are kept distinct from the
two roots of the common cubic.  The exact affine transport lemmas in
`SixNodeQuadraticGcdNormalCrossingCoefficient` connect the two pairs.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 6000000

/-- Two monic cubics with the same centered lower coefficients coincide. -/
theorem monicCubic_eq_of_centered_lower_coefficients
    {P P₀ Q Q₀ : Polynomial ℝ}
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hP₀Q₀ : P₀ = Q₀)
    (hcoeff : ∀ j : Fin 3,
      P.coeff (j : ℕ) - P₀.coeff (j : ℕ) =
        Q.coeff (j : ℕ) - Q₀.coeff (j : ℕ)) :
    P = Q := by
  apply Polynomial.ext
  intro n
  by_cases hn : n < 3
  · let j : Fin 3 := ⟨n, hn⟩
    have hj := hcoeff j
    rw [hP₀Q₀] at hj
    linarith
  · by_cases hn3 : n = 3
    · subst n
      have hp3 : P.coeff 3 = 1 :=
        (Polynomial.isMonicOfDegree_iff P 3).mp hP |>.2
      have hq3 : Q.coeff 3 = 1 :=
        (Polynomial.isMonicOfDegree_iff Q 3).mp hQ |>.2
      rw [hp3, hq3]
    · have h3n : 3 < n := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (hP.natDegree_eq.trans_lt h3n),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (hQ.natDegree_eq.trans_lt h3n)]

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- Each labelled root lies on the exact Morse level `C₀-q²`. -/
theorem eventually_root_morse_level
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (i : Fin 6) :
    ∀ᶠ q in nhds (0 : ℝ),
      D.eval (d.root q i) - D.eval (d.root 0 i) = q ^ 2 := by
  have hfixed₀ := d.eventually_fixedProduct.self_of_nhds
  have hbaseProduct :
      (∏ j : Fin 6, (X - C (d.root 0 j))).eval (d.root 0 i) = 0 := by
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have hbaseEval := congrArg
    (fun F : Polynomial ℝ ↦ F.eval (d.root 0 i)) hfixed₀
  simp only [eval_add, eval_C] at hbaseEval
  rw [hbaseProduct] at hbaseEval
  filter_upwards [d.eventually_fixedProduct] with q hq
  have hproduct :
      (∏ j : Fin 6, (X - C (d.root q j))).eval (d.root q i) = 0 := by
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have heval := congrArg
    (fun F : Polynomial ℝ ↦ F.eval (d.root q i)) hq
  simp only [eval_add, eval_C] at heval
  rw [hproduct] at heval
  nlinarith

/-- The base level of every labelled root is exactly `-C₀`. -/
theorem root_zero_level
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (i : Fin 6) :
    D.eval (d.root 0 i) = -C₀ := by
  have hfixed₀ := d.eventually_fixedProduct.self_of_nhds
  have hproduct :
      (∏ j : Fin 6, (X - C (d.root 0 j))).eval (d.root 0 i) = 0 := by
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have heval := congrArg
    (fun F : Polynomial ℝ ↦ F.eval (d.root 0 i)) hfixed₀
  simp only [eval_add, eval_C] at heval
  rw [hproduct] at heval
  linarith

/-- The four nodal factors away from the two endpoint nodes. -/
noncomputable def sixNodeEndpointResidualPolynomial
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) : Polynomial ℝ :=
  Lagrange.nodal ((Finset.univ.erase gamma).erase beta) lam

/-- Split the nodal sextic into its endpoint quadratic and residual quartic. -/
theorem sixNodeNodalPolynomial_eq_endpoint_mul_residual
    (lam : Fin 6 → ℝ) {gamma beta : Fin 6} (hgb : gamma ≠ beta) :
    sixNodeNodalPolynomial lam =
      ((X - C (lam gamma)) * (X - C (lam beta))) *
        sixNodeEndpointResidualPolynomial lam gamma beta := by
  classical
  let f : Fin 6 → Polynomial ℝ := fun i ↦ X - C (lam i)
  have hgamma : gamma ∈ (Finset.univ : Finset (Fin 6)) :=
    Finset.mem_univ gamma
  have hbeta : beta ∈ (Finset.univ.erase gamma : Finset (Fin 6)) :=
    Finset.mem_erase.mpr ⟨hgb.symm, Finset.mem_univ beta⟩
  change Lagrange.nodal Finset.univ lam =
    (f gamma * f beta) *
      Lagrange.nodal ((Finset.univ.erase gamma).erase beta) lam
  simp only [Lagrange.nodal]
  rw [← Finset.mul_prod_erase _ f hgamma,
    ← Finset.mul_prod_erase _ f hbeta]
  ring

/-- Read the source amplitudes and incoming cubic from equality of
the centered crossed states. -/
theorem actual_cubic_eq_crossedIncomingCubic_of_state_eq
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    {p : SixNodeSignedEndpointParameterizedSource gamma beta}
    {q : SixNodeQuadraticGcdCrossedStateSource}
    (hstate : d.crossedCubicStateMap q =
      sixNodeQuadraticGcdCubicStateMap lam base gamma beta pivot p) :
    p.1 = q.1 ∧
      sixNodeCanonicalCubic lam
          (sixNodeSignedEndpointParameterizedWeight
            base gamma beta pivot p) =
        d.crossedIncomingCubic q.2 := by
  constructor
  · exact (congrArg Prod.fst hstate).symm
  · apply monicCubic_eq_of_centered_lower_coefficients
      (sixNodeCanonicalCubic_isMonicOfDegree lam _)
      (d.crossedIncomingCubic_isMonicOfDegree q.2)
    · simpa using hPzero.symm
    · intro j
      have hj := congrFun (congrArg Prod.snd hstate) j
      dsimp only [crossedCubicStateMap, crossedIncomingCoefficients,
        sixNodeQuadraticGcdCubicStateMap] at hj
      simpa only [d.crossedIncomingCubic_zero] using hj.symm

theorem lower_diagonal_chart_coordinates
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {x : SixNodeQuadraticGcdRawSource gamma beta} {t : ℝ}
    (hchart : primaryStraightenedChart
      (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) x =
      (((((0 : ℝ), 0), t), t), 0)) :
    let p := sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta x
    let q := d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot p
    q.1 = (0, 0) ∧ q.2.1 = (t, t) ∧
      sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot x = 0 := by
  dsimp only
  have hamp := congrArg (fun q ↦ q.1.1.1) hchart
  have hu := congrArg (fun q ↦ q.1.1.2) hchart
  have hv := congrArg (fun q ↦ q.1.2) hchart
  have hp := congrArg Prod.snd hchart
  change
    (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot
        (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta x)).1 =
          (0, 0) at hamp
  change
    (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot
        (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta x)).2.1.1 =
          t at hu
  change
    (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot
        (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta x)).2.1.2 =
          t at hv
  change sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot x = 0 at hp
  exact ⟨hamp, Prod.ext hu hv, hp⟩

theorem lower_diagonal_scaled_crossing_pointwise
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    {x : SixNodeQuadraticGcdRawSource gamma beta} {t : ℝ}
    (hchart : primaryStraightenedChart
      (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) x =
      (((((0 : ℝ), 0), t), t), 0))
    (hstate : d.crossedCubicStateMap
        (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
            (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta x)) =
      sixNodeQuadraticGcdCubicStateMap lam base gamma beta pivot
        (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta x))
    (hregular :
      let p := sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta x
      let w := sixNodeSignedEndpointParameterizedWeight
        base gamma beta pivot p
      (finiteMomentGram 3 lam w).det ≠ 0 ∧
        threeStepWeightEnergy lam w ≠ 0 ∧
        (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 ∧
        threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hmorse :
      (sixNodeNodalPolynomial lam).eval (d.root (t + t) 0) -
        (sixNodeNodalPolynomial lam).eval (d.root 0 0) = (t + t) ^ 2) :
    let R := sixNodeEndpointResidualPolynomial lam gamma beta;
    -(R.eval (d.root (t + t) 0) * (d.root (t + t) 0 - lam gamma) -
        R.eval (d.root (t - t) 2) * (d.root (t - t) 2 - lam gamma)) *
      sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot x =
      4 * (lam beta - lam gamma) * t ^ 2 := by
  dsimp only
  let p := sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta x
  let q := d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
    lam base gamma beta pivot p
  let w := sixNodeSignedEndpointParameterizedWeight
    base gamma beta pivot p
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let U := sixNodeExplicitFactorNormal lam w
  let Knext := sixNodeExplicitRecoveredQuadratic lam
    (threeStepWeightMap lam w)
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let R := sixNodeEndpointResidualPolynomial lam gamma beta
  have hcoords := d.lower_diagonal_chart_coordinates hr₀r₁ hr₀a hr₁a
    hchart
  change q.1 = (0, 0) ∧ q.2.1 = (t, t) ∧
      sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot x = 0 at hcoords
  have hcubic := d.actual_cubic_eq_crossedIncomingCubic_of_state_eq
    hPzero hstate
  change p.1 = q.1 ∧ P = d.crossedIncomingCubic q.2 at hcubic
  have hpamps : p.1 = (0, 0) := hcubic.1.trans hcoords.1
  have hqparam : q.2 = ((t, t), q.2.2) := by
    exact Prod.ext hcoords.2.1 rfl
  have hroot₀ : P.eval (d.root (t + t) 0) = 0 := by
    rw [hcubic.2, hqparam]
    simp [crossedIncomingCubic]
  have hroot₁ : P.eval (d.root (t - t) 2) = 0 := by
    rw [hcubic.2, hqparam]
    simp [crossedIncomingCubic]
  have hwgamma : w gamma = 0 := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (p.2, p.1) gamma = 0
    rw [sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp, hpamps]
    norm_num
  have hwbeta : w beta = 0 := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (p.2, p.1) beta = 0
    rw [sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp, hpamps]
    norm_num
  dsimp only at hregular
  change (finiteMomentGram 3 lam w).det ≠ 0 ∧
      threeStepWeightEnergy lam w ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0 at hregular
  have hK : K =
      (X - C (lam gamma)) * (X - C (lam beta)) :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hregular.1 hregular.2.1 hgb hwgamma hwbeta
  have hnextGamma : threeStepWeightMap lam w gamma = 0 :=
    threeStepWeightMap_zero_of_zero hwgamma
  have hnextBeta : threeStepWeightMap lam w beta = 0 :=
    threeStepWeightMap_zero_of_zero hwbeta
  have hKnext : Knext =
      (X - C (lam gamma)) * (X - C (lam beta)) :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hregular.2.2.1 hregular.2.2.2 hgb hnextGamma hnextBeta
  have hKnextK : Knext = K := by rw [hKnext, hK]
  have hKne : K ≠ 0 := by
    rw [hK]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero (lam gamma))
      (Polynomial.X_sub_C_ne_zero (lam beta))
  have hD : sixNodeNodalPolynomial lam = K * R := by
    rw [sixNodeNodalPolynomial_eq_endpoint_mul_residual lam hgb, hK]
  have hfactor : K * P * Q =
      sixNodeNodalPolynomial lam * (K + U) +
        C (threeStepWeightEnergy lam (threeStepWeightMap lam w)) * Knext := by
    exact sixNode_explicit_factor_identity_of_regular
      hlam hregular.1 hregular.2.1 hregular.2.2.1 hregular.2.2.2
  have hbaseLevel :
      (sixNodeNodalPolynomial lam).eval (d.root 0 0) =
        (sixNodeNodalPolynomial lam).eval (d.root 0 2) := by
    rw [d.root_zero_level 0, d.root_zero_level 2]
  have hmorse₁ :
      (sixNodeNodalPolynomial lam).eval (d.root (t - t) 2) -
        (sixNodeNodalPolynomial lam).eval (d.root 0 2) = (t - t) ^ 2 := by
    ring_nf
  have hcrossing :
      R.eval (d.root (t + t) 0) * U.eval (d.root (t + t) 0) -
        R.eval (d.root (t - t) 2) * U.eval (d.root (t - t) 2) =
          -4 * t * t := by
    exact fixedQuadratic_factorNormal_morseCrossing_eq_neg_four_mul
      hKne hD hKnextK hfactor hroot₀ hroot₁ hbaseLevel hmorse hmorse₁
  have hUdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hregular.1 hregular.2.1 hregular.2.2.1 hregular.2.2.2
  have hweightColon : sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointLowerRawColonPack x) = w := by
    rfl
  have hrho := sixNodeSignedEndpointCurrentLowerRoot_eq_of_reconstruction
    hweightColon hK horder
  have hsigma := sixNodeSignedEndpointCurrentUpperRoot_eq_of_reconstruction
    hweightColon hK horder
  have hprimary : U.eval (lam gamma) = 0 := by
    have hp := hcoords.2.2
    unfold sixNodeSignedEndpointLowerRawPrimaryNormal
      sixNodeSignedEndpointCurrentLowerMovingNormal at hp
    rw [hrho] at hp
    exact hp
  have hopposite :
      sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot x = U.eval (lam beta) := by
    unfold sixNodeSignedEndpointLowerRawOppositeNormal
      sixNodeSignedEndpointCurrentUpperMovingNormal
    rw [hsigma]
    rw [hweightColon]
  have hscaled := lower_endpointNormal_scaled_crossing
    (sigma := lam beta) hUdegree hprimary hcrossing
  change -(R.eval (d.root (t + t) 0) * (d.root (t + t) 0 - lam gamma) -
        R.eval (d.root (t - t) 2) * (d.root (t - t) 2 - lam gamma)) *
      sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot x = _
  rw [hopposite]
  simpa [pow_two, mul_assoc] using hscaled

def lowerNormalCrossingScale
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (t : ℝ) : ℝ :=
  let R := sixNodeEndpointResidualPolynomial lam gamma beta;
  -(R.eval (d.root (t + t) 0) * (d.root (t + t) 0 - lam gamma) -
    R.eval (d.root 0 2) * (d.root 0 2 - lam gamma))

theorem lowerNormalCrossingScale_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) :
    ContDiffAt ℝ 2 (d.lowerNormalCrossingScale lam gamma beta) 0 := by
  let R := sixNodeEndpointResidualPolynomial lam gamma beta
  change ContDiffAt ℝ 2 (fun t : ℝ ↦
    -(R.eval (d.root (t + t) 0) * (d.root (t + t) 0 - lam gamma) -
      R.eval (d.root 0 2) * (d.root 0 2 - lam gamma))) 0
  have hr : ContDiffAt ℝ 2 (fun t : ℝ ↦ d.root (t + t) 0) 0 := by
    let g : ℝ → ℝ := fun t ↦ t + t
    have hg : ContDiffAt ℝ 2 g 0 := by
      dsimp only [g]
      fun_prop
    have hg₀ : g 0 = 0 := by norm_num [g]
    have hout : ContDiffAt ℝ 2 (fun q : ℝ ↦ d.root q 0) (g 0) := by
      rw [hg₀]
      exact (d.root_analyticAt 0).contDiffAt
    exact hout.comp 0 hg
  have hR : ContDiff ℝ 2 (fun x : ℝ ↦ R.eval x) := by
    simpa only [← Polynomial.coe_aeval_eq_eval] using R.contDiff_aeval 2
  have hReval : ContDiffAt ℝ 2
      (fun t : ℝ ↦ R.eval (d.root (t + t) 0)) 0 :=
    hR.contDiffAt.comp 0 hr
  fun_prop

theorem lowerNormalCrossingScale_ne_zero
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hgb : gamma ≠ beta)
    (henergy : threeStepWeightEnergy lam base ≠ 0) :
    d.lowerNormalCrossingScale lam gamma beta 0 ≠ 0 := by
  let R := sixNodeEndpointResidualPolynomial lam gamma beta
  have hD : sixNodeNodalPolynomial lam =
      ((X - C (lam gamma)) * (X - C (lam beta))) * R :=
    sixNodeNodalPolynomial_eq_endpoint_mul_residual lam hgb
  have hlevel₀ := d.root_zero_level 0
  have hlevel₁ := d.root_zero_level 2
  have heval₀ := congrArg
    (fun F : Polynomial ℝ ↦ F.eval (d.root 0 0)) hD
  have heval₁ := congrArg
    (fun F : Polynomial ℝ ↦ F.eval (d.root 0 2)) hD
  simp only [eval_mul, eval_sub, eval_X, eval_C] at heval₀ heval₁
  have h₀ :
      (R.eval (d.root 0 0) * (d.root 0 0 - lam gamma)) *
          (d.root 0 0 - lam beta) =
        -threeStepWeightEnergy lam base := by
    calc
      _ = ((d.root 0 0 - lam gamma) * (d.root 0 0 - lam beta)) *
          R.eval (d.root 0 0) := by ring
      _ = (sixNodeNodalPolynomial lam).eval (d.root 0 0) := heval₀.symm
      _ = _ := hlevel₀
  have h₁ :
      (R.eval (d.root 0 2) * (d.root 0 2 - lam gamma)) *
          (d.root 0 2 - lam beta) =
        -threeStepWeightEnergy lam base := by
    calc
      _ = ((d.root 0 2 - lam gamma) * (d.root 0 2 - lam beta)) *
          R.eval (d.root 0 2) := by ring
      _ = (sixNodeNodalPolynomial lam).eval (d.root 0 2) := heval₁.symm
      _ = _ := hlevel₁
  have hroots : d.root 0 0 ≠ d.root 0 2 := by
    simpa [d.root_zero] using hr₀r₁
  have hscale := lower_crossed_scale_ne henergy hroots h₀ h₁
  unfold lowerNormalCrossingScale
  norm_num only [zero_add]
  exact neg_ne_zero.mpr hscale

theorem eventually_lower_diagonal_scaled_crossing
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    {curveV curveU : ((ℝ × ℝ) × ℝ) →
      SixNodeQuadraticGcdRawSource gamma beta}
    (data : PrimaryStraightenedCrossingAxesData
      (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 curveV curveU) :
    ∀ᶠ t in nhds (0 : ℝ),
      d.lowerNormalCrossingScale lam gamma beta t *
        sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot
            (data.inverse (((((0 : ℝ), 0), t), t), 0)) =
        4 * (lam beta - lam gamma) * t ^ 2 := by
  let line : ℝ → HorizontalNormalCrossingCoord ℝ :=
    fun t ↦ (((((0 : ℝ), 0), t), t), 0)
  let x : ℝ → SixNodeQuadraticGcdRawSource gamma beta :=
    fun t ↦ data.inverse (line t)
  let p : ℝ → SixNodeSignedEndpointParameterizedSource gamma beta :=
    fun t ↦ sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta (x t)
  have hlineT : Tendsto line (nhds 0) (nhds 0) := by
    have hc : ContinuousAt line 0 := by
      dsimp only [line]
      fun_prop
    have hline₀ : line 0 = 0 := by
      dsimp only [line]
      norm_num
    rw [← hline₀]
    exact hc.tendsto
  have hxT : Tendsto x (nhds 0) (nhds 0) := by
    have h := data.inverse_contDiffAt.continuousAt.tendsto.comp hlineT
    have hx₀ : data.inverse 0 =
        (0 : SixNodeQuadraticGcdRawSource gamma beta) := data.inverse_base
    change Tendsto (fun t ↦ data.inverse (line t)) (nhds 0)
      (nhds (data.inverse 0)) at h
    rw [hx₀] at h
    exact h
  have hpT : Tendsto p (nhds 0) (nhds 0) := by
    exact (sixNodeQuadraticGcdLowerRawSourceLinearEquiv
      gamma beta).continuous.continuousAt.tendsto.comp hxT
  have hchart := hlineT.eventually data.chart_inverse
  have hstate := hpT.eventually
    (d.eventually_crossedCubicStateMap_crossedActualSourceChart
      (pivot := pivot) hr₀r₁ hr₀a hr₁a hlam hdet)
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun s ↦ (s.2, s.1)
  have hreorderT : Tendsto (fun t ↦ reorder (p t))
      (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have hr : Tendsto reorder (nhds 0)
        (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
      have hc : ContinuousAt reorder 0 := by
        dsimp only [reorder]
        fun_prop
      have hzero : reorder 0 =
          sixNodeSignedEndpointWeightChartOrigin gamma beta := by
        change ((0 : sixNodeSignedEndpointRetainedTangent gamma beta),
          ((0 : ℝ), (0 : ℝ))) = _
        rfl
      rw [← hzero]
      exact hc.tendsto
    exact hr.comp hpT
  have hregular := hreorderT.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  have haddT : Tendsto (fun t : ℝ ↦ t + t) (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t + t) 0 := by fun_prop
    simpa only [zero_add] using hc.tendsto
  have hmorse := haddT.eventually (d.eventually_root_morse_level 0)
  filter_upwards [hchart, hstate, hregular, hmorse] with t hct hst hreg hm
  have hpw := d.lower_diagonal_scaled_crossing_pointwise
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp horder
      hbaseGamma hbaseBeta hPzero hct hst hreg hm
  simpa only [line, x, p, reorder, lowerNormalCrossingScale,
    sub_self] using hpw

theorem eventually_lower_primaryStraightenedChart_amplitude_slots
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    ∀ᶠ x : SixNodeQuadraticGcdRawSource gamma beta in nhds 0,
      (primaryStraightenedChart
        (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot)
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot) x).1.1.1.1 = x.1.2 ∧
      (primaryStraightenedChart
        (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot)
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot) x).1.1.1.2 = x.2 := by
  have ht : Tendsto
      (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta)
      (nhds 0) (nhds 0) :=
    (sixNodeQuadraticGcdLowerRawSourceLinearEquiv
      gamma beta).continuous.continuousAt.tendsto
  have hs := ht.eventually
    (d.eventually_crossedCubicStateMap_crossedActualSourceChart
      (pivot := pivot) hr₀r₁ hr₀a hr₁a hlam hdet)
  filter_upwards [hs] with x hx
  have ha := congrArg Prod.fst hx
  dsimp only [crossedCubicStateMap,
    sixNodeQuadraticGcdCubicStateMap] at ha
  unfold primaryStraightenedChart lowerRawCrossedPreChart
  change
      (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot
          (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta x)).1.1 =
          x.1.2 ∧
        (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot
          (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta x)).1.2 = x.2
  change _ = (x.1.2, x.2) at ha
  exact ⟨congrArg Prod.fst ha, congrArg Prod.snd ha⟩

theorem exists_lower_horizontalNormalCrossingChartData_with_chart_eq
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (data : PrimaryStraightenedCrossingAxesData
      (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0
      (fun p : TwoAmplitudeParameter ↦
        lowerRawCurveOfParameterizedSource
          (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
            hgb hgp hbp hsum p))
      (fun p : TwoAmplitudeParameter ↦
        lowerRawCurveOfParameterizedSource
          (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
            hgb hgp hbp hsum p))) :
    ∃ chartData : HorizontalNormalCrossingChartData
      (P := ℝ)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦ p.2) 0,
      chartData.chart =
        primaryStraightenedChart
          (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
            lam base gamma beta pivot)
          (sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot) := by
  have hPzeroMixed : sixNodeQuadraticGcdMixedLeft (d.root 0) =
      sixNodeCanonicalCubic lam base := by
    rw [d.mixedLeft_zero, ← d.sameLeft_zero]
    exact hPzero
  have hQzeroMixed : sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [d.mixedRight_zero, ← d.sameRight_zero]
    exact hQzero
  have hsame := d.eventually_rawCrossedAxesAndNormals_sameTwoAmplitude
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
      hdet henergy hdetNext hfixed hPzero hQzero
  have hmixed := d.eventually_rawCrossedAxesAndNormals_mixedTwoAmplitude
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
      hdet henergy hdetNext hfixed hPzeroMixed hQzeroMixed
  have hvalueV : ∀ᶠ pu : (ℝ × ℝ) × ℝ in nhds 0,
      sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot (data.inverse ((pu, 0), 0)) = 0 := by
    filter_upwards [data.inverse_v_axis, hsame] with pu hinv hs
    rw [hinv]
    exact hs.2.2.1
  have hvalueU : ∀ᶠ pv : (ℝ × ℝ) × ℝ in nhds 0,
      sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot
          (data.inverse (((pv.1, 0), pv.2), 0)) = 0 := by
    filter_upwards [data.inverse_u_axis, hmixed] with pv hinv hm
    rw [hinv]
    exact hm.2.2.1
  have hopposite : ContDiffAt ℝ 8
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hslots := d.eventually_lower_primaryStraightenedChart_amplitude_slots
    hr₀r₁ hr₀a hr₁a (gamma := gamma) (beta := beta)
      (pivot := pivot) hlam hdet
  have hhorizontal : ∀ᶠ x : SixNodeQuadraticGcdRawSource gamma beta
      in nhds 0,
      x.2 =
        (primaryStraightenedChart
          (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
            lam base gamma beta pivot)
          (sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot) x).1.1.1.2 := by
    filter_upwards [hslots] with x hx
    exact hx.2.symm
  have hprimary : ∀ᶠ x : SixNodeQuadraticGcdRawSource gamma beta
      in nhds 0,
      sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot x =
        (primaryStraightenedChart
          (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
            lam base gamma beta pivot)
          (sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot) x).2 :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  have hinsert : ContDiff ℝ 8
      (fun q : HorizontalNormalCrossingCore ℝ ↦ (q, (0 : ℝ))) := by
    fun_prop
  have hinverseInsert : ContDiffAt ℝ 8
      (fun q : HorizontalNormalCrossingCore ℝ ↦ data.inverse (q, 0)) 0 := by
    exact ContDiffAt.comp
      (f := fun q : HorizontalNormalCrossingCore ℝ ↦ (q, (0 : ℝ)))
      0 data.inverse_contDiffAt hinsert.contDiffAt
  have hg : ContDiffAt ℝ 8
      (fun q : HorizontalNormalCrossingCore ℝ ↦
        sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot (data.inverse (q, 0))) 0 := by
    have hout : ContDiffAt ℝ 8
        (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot) (data.inverse 0) := by
      rw [data.inverse_base]
      exact hopposite
    exact ContDiffAt.comp
      (f := fun q : HorizontalNormalCrossingCore ℝ ↦ data.inverse (q, 0))
      0 hout hinverseInsert
  have hlinear : fderiv ℝ
      (fun q : HorizontalNormalCrossingCore ℝ ↦
        sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot (data.inverse (q, 0))) 0 = 0 :=
    fderiv_horizontalNormalCrossingCore_eq_zero_of_axes
      (hg.differentiableAt (by norm_num)) hvalueV hvalueU
  have hdiagonal := d.eventually_lower_diagonal_scaled_crossing
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp horder
      hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext hPzero data
  have hc : 4 * (lam beta - lam gamma) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr horder.ne')
  exact exists_horizontalNormalCrossingChartData_of_straightenedAxes_scaledDiagonal
    data.chart_contDiffAt data.chart_hasFDerivAt data.chart_base
    data.inverse_contDiffAt data.inverse_base data.inverse_chart hopposite
    hhorizontal hprimary hvalueV hvalueU hlinear
    (d.lowerNormalCrossingScale_contDiffAt lam gamma beta)
    (d.lowerNormalCrossingScale_ne_zero hr₀r₁ hgb henergy)
    hc hdiagonal

theorem upper_diagonal_chart_coordinates
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {x : SixNodeQuadraticGcdRawSource gamma beta} {t : ℝ}
    (hchart : primaryStraightenedChart
      (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) x =
      (((((0 : ℝ), 0), t), t), 0)) :
    let p := sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta x
    let q := d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot p
    q.1 = (0, 0) ∧ q.2.1 = (t, t) ∧
      sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot x = 0 := by
  dsimp only
  have hamp := congrArg (fun q ↦ q.1.1.1) hchart
  have hu := congrArg (fun q ↦ q.1.1.2) hchart
  have hv := congrArg (fun q ↦ q.1.2) hchart
  have hp := congrArg Prod.snd hchart
  change
    ((d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot
        (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta x)).1.2,
      (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot
        (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta x)).1.1) =
          (0, 0) at hamp
  change
    (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot
        (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta x)).2.1.1 =
          t at hu
  change
    (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot
        (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta x)).2.1.2 =
          t at hv
  change sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot x = 0 at hp
  exact ⟨Prod.ext (congrArg Prod.snd hamp) (congrArg Prod.fst hamp),
    Prod.ext hu hv, hp⟩

theorem upper_diagonal_scaled_crossing_pointwise
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    {x : SixNodeQuadraticGcdRawSource gamma beta} {t : ℝ}
    (hchart : primaryStraightenedChart
      (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) x =
      (((((0 : ℝ), 0), t), t), 0))
    (hstate : d.crossedCubicStateMap
        (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
            (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta x)) =
      sixNodeQuadraticGcdCubicStateMap lam base gamma beta pivot
        (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta x))
    (hregular :
      let p := sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta x
      let w := sixNodeSignedEndpointParameterizedWeight
        base gamma beta pivot p
      (finiteMomentGram 3 lam w).det ≠ 0 ∧
        threeStepWeightEnergy lam w ≠ 0 ∧
        (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 ∧
        threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hmorse :
      (sixNodeNodalPolynomial lam).eval (d.root (t + t) 0) -
        (sixNodeNodalPolynomial lam).eval (d.root 0 0) = (t + t) ^ 2) :
    let R := sixNodeEndpointResidualPolynomial lam gamma beta;
    (R.eval (d.root (t + t) 0) * (d.root (t + t) 0 - lam beta) -
        R.eval (d.root (t - t) 2) * (d.root (t - t) 2 - lam beta)) *
      sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot x =
      4 * (lam beta - lam gamma) * t ^ 2 := by
  dsimp only
  let p := sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta x
  let q := d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
    lam base gamma beta pivot p
  let w := sixNodeSignedEndpointParameterizedWeight
    base gamma beta pivot p
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let U := sixNodeExplicitFactorNormal lam w
  let Knext := sixNodeExplicitRecoveredQuadratic lam
    (threeStepWeightMap lam w)
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let R := sixNodeEndpointResidualPolynomial lam gamma beta
  have hcoords := d.upper_diagonal_chart_coordinates hr₀r₁ hr₀a hr₁a
    hchart
  change q.1 = (0, 0) ∧ q.2.1 = (t, t) ∧
      sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot x = 0 at hcoords
  have hcubic := d.actual_cubic_eq_crossedIncomingCubic_of_state_eq
    hPzero hstate
  change p.1 = q.1 ∧ P = d.crossedIncomingCubic q.2 at hcubic
  have hpamps : p.1 = (0, 0) := hcubic.1.trans hcoords.1
  have hqparam : q.2 = ((t, t), q.2.2) := by
    exact Prod.ext hcoords.2.1 rfl
  have hroot₀ : P.eval (d.root (t + t) 0) = 0 := by
    rw [hcubic.2, hqparam]
    simp [crossedIncomingCubic]
  have hroot₁ : P.eval (d.root (t - t) 2) = 0 := by
    rw [hcubic.2, hqparam]
    simp [crossedIncomingCubic]
  have hwgamma : w gamma = 0 := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (p.2, p.1) gamma = 0
    rw [sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp, hpamps]
    norm_num
  have hwbeta : w beta = 0 := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (p.2, p.1) beta = 0
    rw [sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp, hpamps]
    norm_num
  dsimp only at hregular
  change (finiteMomentGram 3 lam w).det ≠ 0 ∧
      threeStepWeightEnergy lam w ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0 at hregular
  have hK : K =
      (X - C (lam gamma)) * (X - C (lam beta)) :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hregular.1 hregular.2.1 hgb hwgamma hwbeta
  have hnextGamma : threeStepWeightMap lam w gamma = 0 :=
    threeStepWeightMap_zero_of_zero hwgamma
  have hnextBeta : threeStepWeightMap lam w beta = 0 :=
    threeStepWeightMap_zero_of_zero hwbeta
  have hKnext : Knext =
      (X - C (lam gamma)) * (X - C (lam beta)) :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hregular.2.2.1 hregular.2.2.2 hgb hnextGamma hnextBeta
  have hKnextK : Knext = K := by rw [hKnext, hK]
  have hKne : K ≠ 0 := by
    rw [hK]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero (lam gamma))
      (Polynomial.X_sub_C_ne_zero (lam beta))
  have hD : sixNodeNodalPolynomial lam = K * R := by
    rw [sixNodeNodalPolynomial_eq_endpoint_mul_residual lam hgb, hK]
  have hfactor : K * P * Q =
      sixNodeNodalPolynomial lam * (K + U) +
        C (threeStepWeightEnergy lam (threeStepWeightMap lam w)) * Knext := by
    exact sixNode_explicit_factor_identity_of_regular
      hlam hregular.1 hregular.2.1 hregular.2.2.1 hregular.2.2.2
  have hbaseLevel :
      (sixNodeNodalPolynomial lam).eval (d.root 0 0) =
        (sixNodeNodalPolynomial lam).eval (d.root 0 2) := by
    rw [d.root_zero_level 0, d.root_zero_level 2]
  have hmorse₁ :
      (sixNodeNodalPolynomial lam).eval (d.root (t - t) 2) -
        (sixNodeNodalPolynomial lam).eval (d.root 0 2) = (t - t) ^ 2 := by
    ring_nf
  have hcrossing :
      R.eval (d.root (t + t) 0) * U.eval (d.root (t + t) 0) -
        R.eval (d.root (t - t) 2) * U.eval (d.root (t - t) 2) =
          -4 * t * t := by
    exact fixedQuadratic_factorNormal_morseCrossing_eq_neg_four_mul
      hKne hD hKnextK hfactor hroot₀ hroot₁ hbaseLevel hmorse hmorse₁
  have hUdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hregular.1 hregular.2.1 hregular.2.2.1 hregular.2.2.2
  have hweightColon : sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointUpperRawColonPack x) = w := by
    rfl
  have hrho := sixNodeSignedEndpointCurrentLowerRoot_eq_of_reconstruction
    hweightColon hK horder
  have hsigma := sixNodeSignedEndpointCurrentUpperRoot_eq_of_reconstruction
    hweightColon hK horder
  have hprimary : U.eval (lam beta) = 0 := by
    have hp := hcoords.2.2
    unfold sixNodeSignedEndpointUpperRawPrimaryNormal
      sixNodeSignedEndpointCurrentUpperMovingNormal at hp
    rw [hsigma] at hp
    exact hp
  have hopposite :
      sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot x = U.eval (lam gamma) := by
    unfold sixNodeSignedEndpointUpperRawOppositeNormal
      sixNodeSignedEndpointCurrentLowerMovingNormal
    rw [hrho]
    rw [hweightColon]
  have hscaled := upper_endpointNormal_scaled_crossing
    (rho := lam gamma) hUdegree hprimary hcrossing
  change (R.eval (d.root (t + t) 0) * (d.root (t + t) 0 - lam beta) -
        R.eval (d.root (t - t) 2) * (d.root (t - t) 2 - lam beta)) *
      sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot x = _
  rw [hopposite]
  simpa [pow_two, mul_assoc] using hscaled

def upperNormalCrossingScale
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (t : ℝ) : ℝ :=
  let R := sixNodeEndpointResidualPolynomial lam gamma beta;
  R.eval (d.root (t + t) 0) * (d.root (t + t) 0 - lam beta) -
    R.eval (d.root 0 2) * (d.root 0 2 - lam beta)

theorem upperNormalCrossingScale_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) :
    ContDiffAt ℝ 2 (d.upperNormalCrossingScale lam gamma beta) 0 := by
  let R := sixNodeEndpointResidualPolynomial lam gamma beta
  change ContDiffAt ℝ 2 (fun t : ℝ ↦
    R.eval (d.root (t + t) 0) * (d.root (t + t) 0 - lam beta) -
      R.eval (d.root 0 2) * (d.root 0 2 - lam beta)) 0
  have hr : ContDiffAt ℝ 2 (fun t : ℝ ↦ d.root (t + t) 0) 0 := by
    let g : ℝ → ℝ := fun t ↦ t + t
    have hg : ContDiffAt ℝ 2 g 0 := by
      dsimp only [g]
      fun_prop
    have hg₀ : g 0 = 0 := by norm_num [g]
    have hout : ContDiffAt ℝ 2 (fun q : ℝ ↦ d.root q 0) (g 0) := by
      rw [hg₀]
      exact (d.root_analyticAt 0).contDiffAt
    exact hout.comp 0 hg
  have hR : ContDiff ℝ 2 (fun x : ℝ ↦ R.eval x) := by
    simpa only [← Polynomial.coe_aeval_eq_eval] using R.contDiff_aeval 2
  have hReval : ContDiffAt ℝ 2
      (fun t : ℝ ↦ R.eval (d.root (t + t) 0)) 0 :=
    hR.contDiffAt.comp 0 hr
  fun_prop

theorem upperNormalCrossingScale_ne_zero
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hgb : gamma ≠ beta)
    (henergy : threeStepWeightEnergy lam base ≠ 0) :
    d.upperNormalCrossingScale lam gamma beta 0 ≠ 0 := by
  let R := sixNodeEndpointResidualPolynomial lam gamma beta
  have hD : sixNodeNodalPolynomial lam =
      ((X - C (lam gamma)) * (X - C (lam beta))) * R :=
    sixNodeNodalPolynomial_eq_endpoint_mul_residual lam hgb
  have hlevel₀ := d.root_zero_level 0
  have hlevel₁ := d.root_zero_level 2
  have heval₀ := congrArg
    (fun F : Polynomial ℝ ↦ F.eval (d.root 0 0)) hD
  have heval₁ := congrArg
    (fun F : Polynomial ℝ ↦ F.eval (d.root 0 2)) hD
  simp only [eval_mul, eval_sub, eval_X, eval_C] at heval₀ heval₁
  have h₀ :
      (R.eval (d.root 0 0) * (d.root 0 0 - lam beta)) *
          (d.root 0 0 - lam gamma) =
        -threeStepWeightEnergy lam base := by
    calc
      _ = ((d.root 0 0 - lam gamma) * (d.root 0 0 - lam beta)) *
          R.eval (d.root 0 0) := by ring
      _ = (sixNodeNodalPolynomial lam).eval (d.root 0 0) := heval₀.symm
      _ = _ := hlevel₀
  have h₁ :
      (R.eval (d.root 0 2) * (d.root 0 2 - lam beta)) *
          (d.root 0 2 - lam gamma) =
        -threeStepWeightEnergy lam base := by
    calc
      _ = ((d.root 0 2 - lam gamma) * (d.root 0 2 - lam beta)) *
          R.eval (d.root 0 2) := by ring
      _ = (sixNodeNodalPolynomial lam).eval (d.root 0 2) := heval₁.symm
      _ = _ := hlevel₁
  have hroots : d.root 0 0 ≠ d.root 0 2 := by
    simpa [d.root_zero] using hr₀r₁
  have hscale := upper_crossed_scale_ne henergy hroots h₀ h₁
  unfold upperNormalCrossingScale
  norm_num only [zero_add]
  exact hscale

theorem eventually_upper_diagonal_scaled_crossing
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    {curveV curveU : ((ℝ × ℝ) × ℝ) →
      SixNodeQuadraticGcdRawSource gamma beta}
    (data : PrimaryStraightenedCrossingAxesData
      (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0 curveV curveU) :
    ∀ᶠ t in nhds (0 : ℝ),
      d.upperNormalCrossingScale lam gamma beta t *
        sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot
            (data.inverse (((((0 : ℝ), 0), t), t), 0)) =
        4 * (lam beta - lam gamma) * t ^ 2 := by
  let line : ℝ → HorizontalNormalCrossingCoord ℝ :=
    fun t ↦ (((((0 : ℝ), 0), t), t), 0)
  let x : ℝ → SixNodeQuadraticGcdRawSource gamma beta :=
    fun t ↦ data.inverse (line t)
  let p : ℝ → SixNodeSignedEndpointParameterizedSource gamma beta :=
    fun t ↦ sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta (x t)
  have hlineT : Tendsto line (nhds 0) (nhds 0) := by
    have hc : ContinuousAt line 0 := by
      dsimp only [line]
      fun_prop
    have hline₀ : line 0 = 0 := by
      dsimp only [line]
      norm_num
    rw [← hline₀]
    exact hc.tendsto
  have hxT : Tendsto x (nhds 0) (nhds 0) := by
    have h := data.inverse_contDiffAt.continuousAt.tendsto.comp hlineT
    have hx₀ : data.inverse 0 =
        (0 : SixNodeQuadraticGcdRawSource gamma beta) := data.inverse_base
    change Tendsto (fun t ↦ data.inverse (line t)) (nhds 0)
      (nhds (data.inverse 0)) at h
    rw [hx₀] at h
    exact h
  have hpT : Tendsto p (nhds 0) (nhds 0) := by
    exact (sixNodeQuadraticGcdUpperRawSourceLinearEquiv
      gamma beta).continuous.continuousAt.tendsto.comp hxT
  have hchart := hlineT.eventually data.chart_inverse
  have hstate := hpT.eventually
    (d.eventually_crossedCubicStateMap_crossedActualSourceChart
      (pivot := pivot) hr₀r₁ hr₀a hr₁a hlam hdet)
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun s ↦ (s.2, s.1)
  have hreorderT : Tendsto (fun t ↦ reorder (p t))
      (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have hr : Tendsto reorder (nhds 0)
        (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
      have hc : ContinuousAt reorder 0 := by
        dsimp only [reorder]
        fun_prop
      have hzero : reorder 0 =
          sixNodeSignedEndpointWeightChartOrigin gamma beta := by
        change ((0 : sixNodeSignedEndpointRetainedTangent gamma beta),
          ((0 : ℝ), (0 : ℝ))) = _
        rfl
      rw [← hzero]
      exact hc.tendsto
    exact hr.comp hpT
  have hregular := hreorderT.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  have haddT : Tendsto (fun t : ℝ ↦ t + t) (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t + t) 0 := by fun_prop
    simpa only [zero_add] using hc.tendsto
  have hmorse := haddT.eventually (d.eventually_root_morse_level 0)
  filter_upwards [hchart, hstate, hregular, hmorse] with t hct hst hreg hm
  have hpw := d.upper_diagonal_scaled_crossing_pointwise
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp horder
      hbaseGamma hbaseBeta hPzero hct hst hreg hm
  simpa only [line, x, p, reorder, upperNormalCrossingScale,
    sub_self] using hpw

theorem eventually_upper_primaryStraightenedChart_amplitude_slots
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    ∀ᶠ x : SixNodeQuadraticGcdRawSource gamma beta in nhds 0,
      (primaryStraightenedChart
        (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot)
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot) x).1.1.1.1 = x.1.2 ∧
      (primaryStraightenedChart
        (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot)
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot) x).1.1.1.2 = x.2 := by
  have ht : Tendsto
      (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta)
      (nhds 0) (nhds 0) :=
    (sixNodeQuadraticGcdUpperRawSourceLinearEquiv
      gamma beta).continuous.continuousAt.tendsto
  have hs := ht.eventually
    (d.eventually_crossedCubicStateMap_crossedActualSourceChart
      (pivot := pivot) hr₀r₁ hr₀a hr₁a hlam hdet)
  filter_upwards [hs] with x hx
  have ha := congrArg Prod.fst hx
  dsimp only [crossedCubicStateMap,
    sixNodeQuadraticGcdCubicStateMap] at ha
  unfold primaryStraightenedChart upperRawCrossedPreChart
  change
      (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot
          (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta x)).1.2 =
          x.1.2 ∧
        (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot
          (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta x)).1.1 = x.2
  change _ = (x.2, x.1.2) at ha
  exact ⟨congrArg Prod.snd ha, congrArg Prod.fst ha⟩

theorem exists_upper_horizontalNormalCrossingChartData_with_chart_eq
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (data : PrimaryStraightenedCrossingAxesData
      (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0
      (fun p : TwoAmplitudeParameter ↦
        upperRawCurveOfParameterizedSource
          (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
            hgb hgp hbp hsum ((p.1.2, p.1.1), p.2)))
      (fun p : TwoAmplitudeParameter ↦
        upperRawCurveOfParameterizedSource
          (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
            hgb hgp hbp hsum ((p.1.2, p.1.1), p.2)))) :
    ∃ chartData : HorizontalNormalCrossingChartData
      (P := ℝ)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦ p.2) 0,
      chartData.chart =
        primaryStraightenedChart
          (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
            lam base gamma beta pivot)
          (sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot) := by
  have hPzeroMixed : sixNodeQuadraticGcdMixedLeft (d.root 0) =
      sixNodeCanonicalCubic lam base := by
    rw [d.mixedLeft_zero, ← d.sameLeft_zero]
    exact hPzero
  have hQzeroMixed : sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [d.mixedRight_zero, ← d.sameRight_zero]
    exact hQzero
  have hsame := d.eventually_rawCrossedAxesAndNormals_sameTwoAmplitude
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
      hdet henergy hdetNext hfixed hPzero hQzero
  have hmixed := d.eventually_rawCrossedAxesAndNormals_mixedTwoAmplitude
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
      hdet henergy hdetNext hfixed hPzeroMixed hQzeroMixed
  let swap : TwoAmplitudeParameter → TwoAmplitudeParameter :=
    fun p ↦ ((p.1.2, p.1.1), p.2)
  have hswapT : Tendsto swap (nhds 0) (nhds 0) := by
    have hc : ContinuousAt swap 0 := by
      dsimp only [swap]
      fun_prop
    have hzero : swap 0 = 0 := by
      dsimp only [swap]
      rfl
    rw [← hzero]
    exact hc.tendsto
  have hsameSwap := hswapT.eventually hsame
  have hmixedSwap := hswapT.eventually hmixed
  have hvalueV : ∀ᶠ pu : (ℝ × ℝ) × ℝ in nhds 0,
      sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot (data.inverse ((pu, 0), 0)) = 0 := by
    filter_upwards [data.inverse_v_axis, hsameSwap] with pu hinv hs
    rw [hinv]
    exact hs.2.2.2.2.2
  have hvalueU : ∀ᶠ pv : (ℝ × ℝ) × ℝ in nhds 0,
      sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot
          (data.inverse (((pv.1, 0), pv.2), 0)) = 0 := by
    filter_upwards [data.inverse_u_axis, hmixedSwap] with pv hinv hm
    rw [hinv]
    exact hm.2.2.2.2.2
  have hopposite : ContDiffAt ℝ 8
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hslots := d.eventually_upper_primaryStraightenedChart_amplitude_slots
    hr₀r₁ hr₀a hr₁a (gamma := gamma) (beta := beta)
      (pivot := pivot) hlam hdet
  have hhorizontal : ∀ᶠ x : SixNodeQuadraticGcdRawSource gamma beta
      in nhds 0,
      x.2 =
        (primaryStraightenedChart
          (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
            lam base gamma beta pivot)
          (sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot) x).1.1.1.2 := by
    filter_upwards [hslots] with x hx
    exact hx.2.symm
  have hprimary : ∀ᶠ x : SixNodeQuadraticGcdRawSource gamma beta
      in nhds 0,
      sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot x =
        (primaryStraightenedChart
          (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
            lam base gamma beta pivot)
          (sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot) x).2 :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  have hinsert : ContDiff ℝ 8
      (fun q : HorizontalNormalCrossingCore ℝ ↦ (q, (0 : ℝ))) := by
    fun_prop
  have hinverseInsert : ContDiffAt ℝ 8
      (fun q : HorizontalNormalCrossingCore ℝ ↦ data.inverse (q, 0)) 0 := by
    exact ContDiffAt.comp
      (f := fun q : HorizontalNormalCrossingCore ℝ ↦ (q, (0 : ℝ)))
      0 data.inverse_contDiffAt hinsert.contDiffAt
  have hg : ContDiffAt ℝ 8
      (fun q : HorizontalNormalCrossingCore ℝ ↦
        sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot (data.inverse (q, 0))) 0 := by
    have hout : ContDiffAt ℝ 8
        (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot) (data.inverse 0) := by
      rw [data.inverse_base]
      exact hopposite
    exact ContDiffAt.comp
      (f := fun q : HorizontalNormalCrossingCore ℝ ↦ data.inverse (q, 0))
      0 hout hinverseInsert
  have hlinear : fderiv ℝ
      (fun q : HorizontalNormalCrossingCore ℝ ↦
        sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot (data.inverse (q, 0))) 0 = 0 :=
    fderiv_horizontalNormalCrossingCore_eq_zero_of_axes
      (hg.differentiableAt (by norm_num)) hvalueV hvalueU
  have hdiagonal := d.eventually_upper_diagonal_scaled_crossing
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp horder
      hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext hPzero data
  have hc : 4 * (lam beta - lam gamma) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr horder.ne')
  exact exists_horizontalNormalCrossingChartData_of_straightenedAxes_scaledDiagonal
    data.chart_contDiffAt data.chart_hasFDerivAt data.chart_base
    data.inverse_contDiffAt data.inverse_base data.inverse_chart hopposite
    hhorizontal hprimary hvalueV hvalueU hlinear
    (d.upperNormalCrossingScale_contDiffAt lam gamma beta)
    (d.upperNormalCrossingScale_ne_zero hr₀r₁ hgb henergy)
    hc hdiagonal

theorem nonempty_quadraticGcd_horizontalNormalCrossingCharts
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∃ lowerChart : HorizontalNormalCrossingChartData (P := ℝ)
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot)
        (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot)
        (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦ p.2) 0,
      ∃ upperChart : HorizontalNormalCrossingChartData (P := ℝ)
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot)
        (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot)
        (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦ p.2) 0,
        (∀ᶠ x : SixNodeQuadraticGcdRawSource gamma beta in nhds 0,
          (lowerChart.chart x).1.1.1.1 = x.1.2 ∧
            (lowerChart.chart x).1.1.1.2 = x.2) ∧
        (∀ᶠ x : SixNodeQuadraticGcdRawSource gamma beta in nhds 0,
          (upperChart.chart x).1.1.1.1 = x.1.2 ∧
            (upperChart.chart x).1.1.1.2 = x.2) := by
  obtain ⟨lowerData, upperData⟩ := d.nonempty_primaryStraightenedCharts
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp horder hbaseGamma hbaseBeta
      hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed
      hG hA hB hPA hQB hcoprime hPzero hQzero
  obtain ⟨lowerChart, hlowerChart⟩ :=
    d.exists_lower_horizontalNormalCrossingChartData_with_chart_eq
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp horder hbaseGamma hbaseBeta
      hsum hdet henergy hdetNext henergyNext hfixed hPzero hQzero lowerData
  obtain ⟨upperChart, hupperChart⟩ :=
    d.exists_upper_horizontalNormalCrossingChartData_with_chart_eq
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp horder hbaseGamma hbaseBeta
      hsum hdet henergy hdetNext henergyNext hfixed hPzero hQzero upperData
  have hlowerSlots :
      ∀ᶠ x : SixNodeQuadraticGcdRawSource gamma beta in nhds 0,
        (lowerChart.chart x).1.1.1.1 = x.1.2 ∧
          (lowerChart.chart x).1.1.1.2 = x.2 := by
    have hslots := d.eventually_lower_primaryStraightenedChart_amplitude_slots
      hr₀r₁ hr₀a hr₁a (gamma := gamma) (beta := beta)
        (pivot := pivot) hlam hdet
    simpa only [hlowerChart] using hslots
  have hupperSlots :
      ∀ᶠ x : SixNodeQuadraticGcdRawSource gamma beta in nhds 0,
        (upperChart.chart x).1.1.1.1 = x.1.2 ∧
          (upperChart.chart x).1.1.1.2 = x.2 := by
    have hslots := d.eventually_upper_primaryStraightenedChart_amplitude_slots
      hr₀r₁ hr₀a hr₁a (gamma := gamma) (beta := beta)
        (pivot := pivot) hlam hdet
    simpa only [hupperChart] using hslots
  exact ⟨lowerChart, upperChart, hlowerSlots, hupperSlots⟩

theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_quadraticGcd_splitRootData
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  obtain ⟨lowerChart, upperChart, _, _⟩ :=
    d.nonempty_quadraticGcd_horizontalNormalCrossingCharts
      hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed
        hG hA hB hPA hQB hcoprime hPzero hQzero
  exact
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_quadraticGcd_normalCrossingCharts
      hlam hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext hfixed hG hA hB hPA hQB hcoprime
        lowerChart upperChart

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
