module

public import ProofProject.SixNodeLinearGcdAllocationBranches

@[expose] public section


/-!
# Reconstructed actual weights on the linear-gcd allocation
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped Topology

set_option maxHeartbeats 4000000

namespace SixNodeLinearGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r a₀ a₁ b₀ b₁ : ℝ}

def endpointFactor
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : Polynomial ℝ :=
  sixNodeQuadraticGcdEndpointFactor lam gamma beta q
    (sixNodeLinearGcdRight (d.root q))

def fixedFactorWeight
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.endpointFactor lam gamma beta q)
    (sixNodeLinearGcdRight (d.root q))

def fixedFactorWeightSwap
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.endpointFactor lam gamma beta q)
    (sixNodeLinearGcdLeft (d.root q))

theorem fixedFactorWeight_zero_of_regular
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam gamma)) * (X - C (lam beta)))
    (hQ : sixNodeLinearGcdRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.fixedFactorWeight lam gamma beta 0 = base := by
  rw [fixedFactorWeight, endpointFactor,
    sixNodeQuadraticGcdEndpointFactor_zero hlam hgb, hQ, ← hK]
  exact sixNodeFixedFactorWeight_explicit_eq_of_regular
    hlam hdet henergy hfixed

theorem endpointFactor_eval_analyticAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hQgamma :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam beta) ≠ 0)
    (x : ℝ) :
    AnalyticAt ℝ (fun q ↦ (d.endpointFactor lam gamma beta q).eval x) 0 := by
  let Qg : ℝ → ℝ := fun q ↦
    (sixNodeLinearGcdRight (d.root q)).eval (lam gamma)
  let Qb : ℝ → ℝ := fun q ↦
    (sixNodeLinearGcdRight (d.root q)).eval (lam beta)
  let zg : ℝ → ℝ := fun q ↦ q ^ 2 /
    (sixNodeNodalWeight lam gamma * Qg q)
  let zb : ℝ → ℝ := fun q ↦ q ^ 2 /
    (sixNodeNodalWeight lam beta * Qb q)
  have hQg : AnalyticAt ℝ Qg 0 := d.right_eval_analyticAt (lam gamma)
  have hQb : AnalyticAt ℝ Qb 0 := d.right_eval_analyticAt (lam beta)
  have hzg : AnalyticAt ℝ zg 0 := by
    apply (analyticAt_id.pow 2).div (analyticAt_const.mul hQg)
    exact mul_ne_zero (sixNode_nodalWeight_ne_zero hlam gamma) hQgamma
  have hzb : AnalyticAt ℝ zb 0 := by
    apply (analyticAt_id.pow 2).div (analyticAt_const.mul hQb)
    exact mul_ne_zero (sixNode_nodalWeight_ne_zero hlam beta) hQbeta
  have hgammaTerm : AnalyticAt ℝ (fun q ↦
      ((zg q - (lam gamma) ^ 2) / (lam gamma - lam beta)) *
        (x - lam beta)) 0 :=
    ((hzg.sub analyticAt_const).div_const).mul analyticAt_const
  have hbetaTerm : AnalyticAt ℝ (fun q ↦
      ((zb q - (lam beta) ^ 2) / (lam beta - lam gamma)) *
        (x - lam gamma)) 0 :=
    ((hzb.sub analyticAt_const).div_const).mul analyticAt_const
  have hexpr : AnalyticAt ℝ (fun q ↦
      x ^ 2 +
        (((zg q - (lam gamma) ^ 2) / (lam gamma - lam beta)) *
            (x - lam beta) +
          ((zb q - (lam beta) ^ 2) / (lam beta - lam gamma)) *
            (x - lam gamma))) 0 :=
    analyticAt_const.add (hgammaTerm.add hbetaTerm)
  simpa [endpointFactor, sixNodeQuadraticGcdEndpointFactor,
    sixNodeMonicQuadraticFromValues, sixNodeAffineFromRootValues,
    zg, zb, Qg, Qb] using hexpr

theorem fixedFactorWeight_analyticAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hQgamma :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam beta) ≠ 0) :
    AnalyticAt ℝ (d.fixedFactorWeight lam gamma beta) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun q ↦
    sixNodeNodalWeight lam i *
      (d.endpointFactor lam gamma beta q).eval (lam i) *
      (sixNodeLinearGcdRight (d.root q)).eval (lam i)) 0
  exact (analyticAt_const.mul
    (d.endpointFactor_eval_analyticAt hlam hgb hQgamma hQbeta (lam i))).mul
      (d.right_eval_analyticAt (lam i))

theorem fixedFactorWeightSwap_analyticAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hQgamma :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam beta) ≠ 0) :
    AnalyticAt ℝ (d.fixedFactorWeightSwap lam gamma beta) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun q ↦
    sixNodeNodalWeight lam i *
      (d.endpointFactor lam gamma beta q).eval (lam i) *
      (sixNodeLinearGcdLeft (d.root q)).eval (lam i)) 0
  exact (analyticAt_const.mul
    (d.endpointFactor_eval_analyticAt hlam hgb hQgamma hQbeta (lam i))).mul
      (d.left_eval_analyticAt (lam i))

theorem eventually_fixedFactorWeight_endpoints
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hQgamma :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam beta) ≠ 0) :
    ∀ᶠ q in nhds 0,
      d.fixedFactorWeight lam gamma beta q gamma = q ^ 2 ∧
        d.fixedFactorWeight lam gamma beta q beta = q ^ 2 := by
  have hQg := (d.right_eval_analyticAt (lam gamma)).continuousAt.tendsto
  have hQb := (d.right_eval_analyticAt (lam beta)).continuousAt.tendsto
  have hQgNe : ∀ᶠ q in nhds 0,
      (sixNodeLinearGcdRight (d.root q)).eval (lam gamma) ≠ 0 :=
    hQg.eventually (eventually_ne_nhds hQgamma)
  have hQbNe : ∀ᶠ q in nhds 0,
      (sixNodeLinearGcdRight (d.root q)).eval (lam beta) ≠ 0 :=
    hQb.eventually (eventually_ne_nhds hQbeta)
  filter_upwards [hQgNe, hQbNe] with q hqg hqb
  exact ⟨sixNodeFixedFactorWeight_endpointFactor_gamma hlam hgb q hqg,
    sixNodeFixedFactorWeight_endpointFactor_beta hlam hgb q hqb⟩

def endpointCoefficients
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : Fin 2 → ℝ :=
  fun j ↦ (d.endpointFactor lam gamma beta q).coeff (j : ℕ)

def lowerRoot
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : ℝ :=
  sixNodeLowerRootOfCoefficients (d.endpointCoefficients lam gamma beta q)

def upperRoot
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : ℝ :=
  sixNodeUpperRootOfCoefficients (d.endpointCoefficients lam gamma beta q)

theorem endpointCoefficients_analyticAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hQgamma :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam beta) ≠ 0) :
    AnalyticAt ℝ (d.endpointCoefficients lam gamma beta) 0 := by
  rw [analyticAt_pi_iff]
  intro j
  change AnalyticAt ℝ (fun q ↦
    (d.endpointFactor lam gamma beta q).coeff (j : ℕ)) 0
  fin_cases j
  · change AnalyticAt ℝ (fun q ↦
      (d.endpointFactor lam gamma beta q).coeff 0) 0
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using
      d.endpointFactor_eval_analyticAt hlam hgb hQgamma hQbeta 0
  · have hzero := d.endpointFactor_eval_analyticAt
      hlam hgb hQgamma hQbeta 0
    have hone := d.endpointFactor_eval_analyticAt
      hlam hgb hQgamma hQbeta 1
    have heq : (fun q ↦ (d.endpointFactor lam gamma beta q).coeff 1) =
        (fun q ↦ (d.endpointFactor lam gamma beta q).eval 1 -
          (d.endpointFactor lam gamma beta q).eval 0 - 1) := by
      funext q
      have h := monicQuadratic_eval_eq_coefficients
        (sixNodeQuadraticGcdEndpointFactor_isMonicOfDegree
          lam gamma beta q (sixNodeLinearGcdRight (d.root q))) 1
      change (d.endpointFactor lam gamma beta q).eval 1 =
        1 ^ 2 + (d.endpointFactor lam gamma beta q).coeff 1 * 1 +
          (d.endpointFactor lam gamma beta q).coeff 0 at h
      rw [Polynomial.coeff_zero_eq_eval_zero] at h
      linarith
    rw [heq]
    change AnalyticAt ℝ
      (((fun q ↦ (sixNodeQuadraticGcdEndpointFactor lam gamma beta q
            (sixNodeLinearGcdRight (d.root q))).eval 1) -
          (fun q ↦ (sixNodeQuadraticGcdEndpointFactor lam gamma beta q
            (sixNodeLinearGcdRight (d.root q))).eval 0)) -
        (fun _ ↦ (1 : ℝ))) 0
    exact (hone.sub hzero).sub analyticAt_const

theorem endpointCoefficients_zero
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta) :
    d.endpointCoefficients lam gamma beta 0 =
      ![lam gamma * lam beta, -(lam gamma + lam beta)] := by
  funext j
  fin_cases j
  · change (d.endpointFactor lam gamma beta 0).coeff 0 = _
    rw [endpointFactor, sixNodeQuadraticGcdEndpointFactor_zero hlam hgb]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  · change (d.endpointFactor lam gamma beta 0).coeff 1 = _
    rw [endpointFactor, sixNodeQuadraticGcdEndpointFactor_zero hlam hgb]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _

@[simp]
theorem lowerRoot_zero
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta) :
    d.lowerRoot lam gamma beta 0 = lam gamma := by
  apply sixNodeLowerRootOfCoefficients_eq
  · rw [d.endpointCoefficients_zero hlam hgb]
    rfl
  · rw [d.endpointCoefficients_zero hlam hgb]
    rfl
  · exact horder

@[simp]
theorem upperRoot_zero
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta) :
    d.upperRoot lam gamma beta 0 = lam beta := by
  apply sixNodeUpperRootOfCoefficients_eq
  · rw [d.endpointCoefficients_zero hlam hgb]
    rfl
  · rw [d.endpointCoefficients_zero hlam hgb]
    rfl
  · exact horder

theorem roots_continuousAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hQgamma :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam beta) ≠ 0) :
    ContinuousAt (d.lowerRoot lam gamma beta) 0 ∧
      ContinuousAt (d.upperRoot lam gamma beta) 0 := by
  have hc := (d.endpointCoefficients_analyticAt
    hlam hgb hQgamma hQbeta).continuousAt
  have hdisc : sixNodeQuadraticDiscriminant
      (d.endpointCoefficients lam gamma beta 0) ≠ 0 := by
    rw [d.endpointCoefficients_zero hlam hgb]
    have heq : sixNodeQuadraticDiscriminant
        ![lam gamma * lam beta, -(lam gamma + lam beta)] =
          (lam beta - lam gamma) ^ 2 := by
      simp [sixNodeQuadraticDiscriminant]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr horder.ne')
  exact ⟨(contDiffAt_sixNodeLowerRootOfCoefficients hdisc).continuousAt.comp hc,
    (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).continuousAt.comp hc⟩

theorem eventually_endpointFactor_rootData
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hQgamma :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam beta) ≠ 0) :
    ∀ᶠ q in nhds 0,
      d.lowerRoot lam gamma beta q < d.upperRoot lam gamma beta q ∧
        d.endpointFactor lam gamma beta q =
          (X - C (d.lowerRoot lam gamma beta q)) *
            (X - C (d.upperRoot lam gamma beta q)) := by
  have hc := d.endpointCoefficients_analyticAt hlam hgb hQgamma hQbeta
  have hdiscCont : ContinuousAt (fun q ↦
      sixNodeQuadraticDiscriminant
        (d.endpointCoefficients lam gamma beta q)) 0 := by
    unfold sixNodeQuadraticDiscriminant
    exact (((continuousAt_apply 1 _).comp hc.continuousAt).pow 2).sub
      (continuousAt_const.mul
        ((continuousAt_apply 0 _).comp hc.continuousAt))
  have hdiscZero : sixNodeQuadraticDiscriminant
      (d.endpointCoefficients lam gamma beta 0) =
        (lam beta - lam gamma) ^ 2 := by
    rw [d.endpointCoefficients_zero hlam hgb]
    simp [sixNodeQuadraticDiscriminant]
    ring
  have hdiscPos : 0 < sixNodeQuadraticDiscriminant
      (d.endpointCoefficients lam gamma beta 0) := by
    rw [hdiscZero]
    exact sq_pos_of_pos (sub_pos.mpr horder)
  have heventDisc : ∀ᶠ q in nhds 0, 0 < sixNodeQuadraticDiscriminant
      (d.endpointCoefficients lam gamma beta q) :=
    hdiscCont.tendsto.eventually (eventually_gt_nhds hdiscPos)
  filter_upwards [heventDisc] with q hq
  have hlowerEq := sixNodeLowerRootOfCoefficients_equation hq.le
  have hupperEq := sixNodeUpperRootOfCoefficients_equation hq.le
  have hKmono : (d.endpointFactor lam gamma beta q).IsMonicOfDegree 2 := by
    simpa only [endpointFactor] using
      sixNodeQuadraticGcdEndpointFactor_isMonicOfDegree
        lam gamma beta q (sixNodeLinearGcdRight (d.root q))
  have hlowerRoot : (d.endpointFactor lam gamma beta q).eval
      (d.lowerRoot lam gamma beta q) = 0 := by
    rw [monicQuadratic_eval_eq_coefficients hKmono]
    exact hlowerEq
  have hupperRoot : (d.endpointFactor lam gamma beta q).eval
      (d.upperRoot lam gamma beta q) = 0 := by
    rw [monicQuadratic_eval_eq_coefficients hKmono]
    exact hupperEq
  have hrs : d.lowerRoot lam gamma beta q <
      d.upperRoot lam gamma beta q := by
    rw [lowerRoot, upperRoot]
    have hsqrt : 0 < Real.sqrt (sixNodeQuadraticDiscriminant
        (d.endpointCoefficients lam gamma beta q)) := Real.sqrt_pos.2 hq
    simp only [sixNodeLowerRootOfCoefficients,
      sixNodeUpperRootOfCoefficients]
    linarith
  exact ⟨hrs, monicQuadratic_eq_of_returnedRootPair hKmono
    ⟨hlowerRoot, hupperRoot, hrs.ne⟩⟩

/-- The actual positive-sheet package carried by the punctured linear-gcd
allocation. -/
structure SixNodeLinearGcdAllocationActualData
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : Prop where
  weight_sum : ∑ i : Fin 6, d.fixedFactorWeight lam gamma beta q i = 1
  endpoint_gamma : d.fixedFactorWeight lam gamma beta q gamma = q ^ 2
  endpoint_beta : d.fixedFactorWeight lam gamma beta q beta = q ^ 2
  retained_pos : ∀ i, i ≠ gamma → i ≠ beta →
    0 < d.fixedFactorWeight lam gamma beta q i
  roots : d.lowerRoot lam gamma beta q < d.upperRoot lam gamma beta q ∧
    sixNodeExplicitRecoveredQuadratic lam
        (d.fixedFactorWeight lam gamma beta q) =
      (X - C (d.lowerRoot lam gamma beta q)) *
        (X - C (d.upperRoot lam gamma beta q))
  fixedSheet : sixNodeCanonicalCubic lam
        (d.fixedFactorWeight lam gamma beta q) *
      sixNodeCanonicalCubic lam
        (threeStepWeightMap lam
          (d.fixedFactorWeight lam gamma beta q)) =
    sixNodeNodalPolynomial lam +
      C (threeStepWeightEnergy lam
        (d.fixedFactorWeight lam gamma beta q))
  coprime_of_ne : q ≠ 0 → IsCoprime
    (sixNodeCanonicalCubic lam
      (d.fixedFactorWeight lam gamma beta q))
    (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam
        (d.fixedFactorWeight lam gamma beta q)))

/-- Reconstruct actual endpoint weights from the punctured linear-gcd
allocation.  All positivity and regularity claims follow by continuity from
the fixed two-face base point. -/
theorem eventually_allocationActualData
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (d : SixNodeLinearGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r a₀ a₁ b₀ b₁)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeLinearGcdLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeLinearGcdRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ q in nhds 0, SixNodeLinearGcdAllocationActualData
      d lam gamma beta q := by
  let W : ℝ → Fin 6 → ℝ := d.fixedFactorWeight lam gamma beta
  let W₁ : ℝ → Fin 6 → ℝ := d.fixedFactorWeightSwap lam gamma beta
  have hKbase := sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
    hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hQgamma :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam gamma) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed gamma
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hQbeta :
      (sixNodeLinearGcdRight (d.root 0)).eval (lam beta) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed beta
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hWanalytic : AnalyticAt ℝ W 0 := by
    simpa only [W] using
      d.fixedFactorWeight_analyticAt hlam hgb hQgamma hQbeta
  have hWzero : W 0 = base := by
    exact d.fixedFactorWeight_zero_of_regular hlam hgb hdet henergy
      hfixed hKbase hQzero
  have hW₁analytic : AnalyticAt ℝ W₁ 0 := by
    simpa only [W₁] using
      d.fixedFactorWeightSwap_analyticAt hlam hgb hQgamma hQbeta
  have hfixedZero : sixNodeLinearGcdLeft (d.root 0) *
        sixNodeLinearGcdRight (d.root 0) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hfixed
  have hdetWzero : (finiteMomentGram 3 lam (W 0)).det ≠ 0 := by
    rw [hWzero]
    exact hdet
  have hmapZeroRaw := threeStepWeightMap_fixedFactorWeight
    hlam (sixNodeLinearGcdLeft_isMonicOfDegree (d.root 0))
      (sixNodeLinearGcdRight_isMonicOfDegree (d.root 0))
      (sixNodeQuadraticGcdEndpointFactor_isMonicOfDegree lam gamma beta 0
        (sixNodeLinearGcdRight (d.root 0)))
      henergy hfixedZero hdetWzero
  have hmapZero : threeStepWeightMap lam (W 0) = W₁ 0 := by
    simpa only [W, W₁, fixedFactorWeight, fixedFactorWeightSwap,
      endpointFactor] using hmapZeroRaw
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    rw [hWzero] at hmapZero
    exact hmapZero.symm
  have hdetEvent : ∀ᶠ q in nhds 0,
      (finiteMomentGram 3 lam (W q)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hWanalytic.continuousAt.tendsto
    have ht' := ht
    rw [hWzero] at ht'
    simpa only [Function.comp_apply] using
      ht'.eventually (eventually_ne_nhds hdet)
  have hdetSwapEvent : ∀ᶠ q in nhds 0,
      (finiteMomentGram 3 lam (W₁ q)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hW₁analytic.continuousAt.tendsto
    have ht' := ht
    rw [hW₁zero] at ht'
    simpa only [Function.comp_apply] using
      ht'.eventually (eventually_ne_nhds hdetNext)
  have henergyEvent : ∀ᶠ q in nhds 0,
      threeStepWeightEnergy lam base - q ^ 2 ≠ 0 := by
    have hc : ContinuousAt
        (fun _ : ℝ ↦ threeStepWeightEnergy lam base) 0 := continuousAt_const
    have hq : ContinuousAt (fun q : ℝ ↦ q ^ 2) 0 := continuousAt_id.pow 2
    have ht := (hc.sub hq).tendsto
    have hev := ht.eventually
      (eventually_ne_nhds (sub_ne_zero.mpr (by simpa using henergy)))
    simpa only [Pi.sub_apply] using hev
  have hretainedEvent : ∀ᶠ q in nhds 0,
      ∀ i, i ≠ gamma → i ≠ beta → 0 < W q i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hig : i = gamma
    · filter_upwards [] with q
      intro hne
      exact (hne hig).elim
    by_cases hib : i = beta
    · filter_upwards [] with q
      intro _ hne
      exact (hne hib).elim
    have hi := (continuousAt_apply i (W 0)).tendsto.comp
      hWanalytic.continuousAt.tendsto
    rw [hWzero] at hi
    have hposRaw := hi.eventually (eventually_gt_nhds
      (hbaseRetained i hig hib))
    have hpos : ∀ᶠ q in nhds 0, 0 < W q i := by
      filter_upwards [hposRaw] with q hq
      exact hq
    filter_upwards [hpos] with q hq
    intro _ _
    exact hq
  have hendpointEvent :=
    d.eventually_fixedFactorWeight_endpoints hlam hgb hQgamma hQbeta
  have hrootEvent :=
    d.eventually_endpointFactor_rootData
      hlam hgb horder hQgamma hQbeta
  have hfixedEvent : ∀ᶠ q in nhds 0,
      sixNodeLinearGcdLeft (d.root q) *
          sixNodeLinearGcdRight (d.root q) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base - q ^ 2) := by
    simpa using d.eventually_allocations_fixedProduct
  have hcoprimeEvent : ∀ᶠ q in nhds 0, q ≠ 0 →
      IsCoprime (sixNodeLinearGcdLeft (d.root q))
        (sixNodeLinearGcdRight (d.root q)) :=
    d.eventually_allocations_coprime_of_ne
  filter_upwards [hdetEvent, hdetSwapEvent, henergyEvent, hretainedEvent,
    hendpointEvent, hrootEvent, hfixedEvent, hcoprimeEvent] with
    q hdetq hdetSwapq hCq hretained hendpoints hroots hfixedq hcoprimeq
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (sixNodeLinearGcdLeft_isMonicOfDegree (d.root q))
      (sixNodeLinearGcdRight_isMonicOfDegree (d.root q))
      (sixNodeQuadraticGcdEndpointFactor_isMonicOfDegree lam gamma beta q
        (sixNodeLinearGcdRight (d.root q))) hCq hfixedq
      (by simpa only [W, fixedFactorWeight, endpointFactor] using hdetq)
      (by simpa only [W₁, fixedFactorWeightSwap, endpointFactor] using
        hdetSwapq)
  rcases hactual with ⟨hsum, _, hcanonical, hcanonicalSwap, henergyEq, _,
    hmap, hKactual, _, _⟩
  change ∑ i : Fin 6, W q i = 1 at hsum
  change sixNodeCanonicalCubic lam (W q) =
    sixNodeLinearGcdLeft (d.root q) at hcanonical
  change sixNodeCanonicalCubic lam (W₁ q) =
    sixNodeLinearGcdRight (d.root q) at hcanonicalSwap
  change threeStepWeightEnergy lam (W q) =
    threeStepWeightEnergy lam base - q ^ 2 at henergyEq
  change threeStepWeightMap lam (W q) = W₁ q at hmap
  change sixNodeExplicitRecoveredQuadratic lam (W q) =
    d.endpointFactor lam gamma beta q at hKactual
  have hfixedActual : sixNodeCanonicalCubic lam (W q) *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)) =
      sixNodeNodalPolynomial lam +
        C (threeStepWeightEnergy lam (W q)) := by
    rw [hcanonical, hmap, hcanonicalSwap, henergyEq]
    exact hfixedq
  refine {
    weight_sum := ?_
    endpoint_gamma := ?_
    endpoint_beta := ?_
    retained_pos := ?_
    roots := ?_
    fixedSheet := ?_
    coprime_of_ne := ?_ }
  · change ∑ i : Fin 6, W q i = 1
    exact hsum
  · simpa only [W] using hendpoints.1
  · simpa only [W] using hendpoints.2
  · simpa only [W] using hretained
  · refine ⟨hroots.1, ?_⟩
    change sixNodeExplicitRecoveredQuadratic lam (W q) = _
    exact hKactual.trans hroots.2
  · simpa only [W] using hfixedActual
  · intro hq0
    rw [show sixNodeCanonicalCubic lam
          (d.fixedFactorWeight lam gamma beta q) =
        sixNodeLinearGcdLeft (d.root q) by
          change sixNodeCanonicalCubic lam (W q) = _
          exact hcanonical,
      show threeStepWeightMap lam
          (d.fixedFactorWeight lam gamma beta q) = W₁ q by
          change threeStepWeightMap lam (W q) = W₁ q
          exact hmap,
      show sixNodeCanonicalCubic lam (W₁ q) =
          sixNodeLinearGcdRight (d.root q) by exact hcanonicalSwap]
    exact hcoprimeq hq0

end SixNodeLinearGcdSplitRootData

end

end ProofProject
