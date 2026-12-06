module

public import ProofProject.SixNodePositiveCubicGcdFourLineChart

@[expose] public section


/-!
# Actual positive weights on the four cubic-gcd allocation lines

The signed-root chart supplies the incoming cubic. Here the two lower
coefficients of the recovered monic quadratic are also allowed to vary.
Whenever the chosen cubic and its opposite signed-root cubic have the
fixed-product identity, the resulting explicit factor weight is exactly the
weight produced by the positive `(q,K)` chart. In particular it is a
positive fixed-sheet point with zero factor normal.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 3000000

/-- Vary the two lower coefficients of the recovered monic quadratic. -/
def sixNodePositiveCubicFreeRecoveredQuadratic
    (lam base : Fin 6 → ℝ) (k : Fin 2 → ℝ) : Polynomial ℝ :=
  generalMonicPolynomial 2 (fun j ↦
    (sixNodeExplicitRecoveredQuadratic lam base).coeff (j : ℕ) + k j)

theorem sixNodePositiveCubicFreeRecoveredQuadratic_isMonicOfDegree
    (lam base : Fin 6 → ℝ) (k : Fin 2 → ℝ) :
    (sixNodePositiveCubicFreeRecoveredQuadratic lam base k).IsMonicOfDegree 2 :=
  generalMonicPolynomial_isMonicOfDegree (by norm_num) _

@[simp] theorem sixNodePositiveCubicFreeRecoveredQuadratic_coeff
    (lam base : Fin 6 → ℝ) (k : Fin 2 → ℝ) (j : Fin 2) :
    (sixNodePositiveCubicFreeRecoveredQuadratic lam base k).coeff (j : ℕ) =
      (sixNodeExplicitRecoveredQuadratic lam base).coeff (j : ℕ) + k j := by
  rw [sixNodePositiveCubicFreeRecoveredQuadratic, generalMonicPolynomial,
    Polynomial.coeff_add]
  have hj : (Polynomial.X ^ 2 : ℝ[X]).coeff (j : ℕ) = 0 := by
    rw [Polynomial.coeff_X_pow, if_neg]
    exact Nat.ne_of_lt j.isLt
  rw [hj, zero_add, finsetSum_coeff]
  classical
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl]
    ring
  · intro i _hi hij
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [if_neg]
    · ring
    · intro hcoe
      apply hij
      exact Fin.ext hcoe.symm
  · simp

@[simp] theorem sixNodePositiveCubicFreeRecoveredQuadratic_zero
    {lam base : Fin 6 → ℝ}
    (hK : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2) :
    sixNodePositiveCubicFreeRecoveredQuadratic lam base 0 =
      sixNodeExplicitRecoveredQuadratic lam base := by
  let K := sixNodeExplicitRecoveredQuadratic lam base
  have hfree := sixNodePositiveCubicFreeRecoveredQuadratic_isMonicOfDegree
    lam base 0
  apply Polynomial.ext
  intro n
  by_cases hn : n < 2
  · let j : Fin 2 := ⟨n, hn⟩
    change (sixNodePositiveCubicFreeRecoveredQuadratic lam base 0).coeff
        (j : ℕ) = K.coeff (j : ℕ)
    rw [sixNodePositiveCubicFreeRecoveredQuadratic_coeff]
    simp [K]
  by_cases heq : n = 2
  · subst n
    exact ((Polynomial.isMonicOfDegree_iff _ 2).mp hfree).2.trans
      ((Polynomial.isMonicOfDegree_iff _ 2).mp hK).2.symm
  · have hlt : 2 < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (hfree.natDegree_eq.trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (hK.natDegree_eq.trans_lt hlt)]

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The explicit factor weight with both recovered-quadratic coefficients
free and with the opposite signed-root cubic as complementary factor. -/
def positiveRootKFixedFactorWeight
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (p : SixNodeCubicGcdPositiveRootKSource) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (sixNodePositiveCubicFreeRecoveredQuadratic lam base p.2)
    (d.oppositeCubic p.1)

/-- The complementary explicit factor weight. -/
def positiveRootKFixedFactorWeightSwap
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (p : SixNodeCubicGcdPositiveRootKSource) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (sixNodePositiveCubicFreeRecoveredQuadratic lam base p.2)
    (d.positiveCubic p.1)

private theorem positiveCubic_eval_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (x : ℝ) :
    ContDiffAt ℝ ⊤ (fun q ↦ (d.positiveCubic q).eval x) 0 := by
  simp only [positiveCubic, eval_mul, eval_sub, eval_X, eval_C]
  have h₀ : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ ↦ d.root (q 0) 0) 0 := by
    change ContDiffAt ℝ ⊤
      ((fun t : ℝ ↦ d.root t 0) ∘ fun q : Fin 3 → ℝ ↦ q 0) 0
    exact (d.root_analyticAt 0).contDiffAt.comp 0 (by fun_prop)
  have h₁ : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ ↦ d.root (q 1) 2) 0 := by
    change ContDiffAt ℝ ⊤
      ((fun t : ℝ ↦ d.root t 2) ∘ fun q : Fin 3 → ℝ ↦ q 1) 0
    exact (d.root_analyticAt 2).contDiffAt.comp 0 (by fun_prop)
  have h₂ : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ ↦ d.root (q 2) 4) 0 := by
    change ContDiffAt ℝ ⊤
      ((fun t : ℝ ↦ d.root t 4) ∘ fun q : Fin 3 → ℝ ↦ q 2) 0
    exact (d.root_analyticAt 4).contDiffAt.comp 0 (by fun_prop)
  exact ((contDiffAt_const.sub h₀).mul
    (contDiffAt_const.sub h₁)).mul (contDiffAt_const.sub h₂)

private theorem oppositeCubic_eval_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (x : ℝ) :
    ContDiffAt ℝ ⊤ (fun q ↦ (d.oppositeCubic q).eval x) 0 := by
  simp only [oppositeCubic, positiveCubic, eval_mul, eval_sub, eval_X,
    eval_C, Pi.neg_apply]
  have h₀ : ContDiffAt ℝ ⊤
      (fun q : Fin 3 → ℝ ↦ d.root (-(q 0)) 0) 0 := by
    have hout : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ d.root t 0)
        (-((0 : Fin 3 → ℝ) 0)) := by
      simpa using (d.root_analyticAt 0).contDiffAt
    have hinner : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ ↦ -(q 0)) 0 := by
      fun_prop
    exact hout.comp (f := fun q : Fin 3 → ℝ ↦ -(q 0)) 0 hinner
  have h₁ : ContDiffAt ℝ ⊤
      (fun q : Fin 3 → ℝ ↦ d.root (-(q 1)) 2) 0 := by
    have hout : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ d.root t 2)
        (-((0 : Fin 3 → ℝ) 1)) := by
      simpa using (d.root_analyticAt 2).contDiffAt
    have hinner : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ ↦ -(q 1)) 0 := by
      fun_prop
    exact hout.comp (f := fun q : Fin 3 → ℝ ↦ -(q 1)) 0 hinner
  have h₂ : ContDiffAt ℝ ⊤
      (fun q : Fin 3 → ℝ ↦ d.root (-(q 2)) 4) 0 := by
    have hout : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ d.root t 4)
        (-((0 : Fin 3 → ℝ) 2)) := by
      simpa using (d.root_analyticAt 4).contDiffAt
    have hinner : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ ↦ -(q 2)) 0 := by
      fun_prop
    exact hout.comp (f := fun q : Fin 3 → ℝ ↦ -(q 2)) 0 hinner
  exact ((contDiffAt_const.sub h₀).mul
    (contDiffAt_const.sub h₁)).mul (contDiffAt_const.sub h₂)

theorem positiveRootKFixedFactorWeight_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) :
    ContDiffAt ℝ ⊤ (d.positiveRootKFixedFactorWeight lam base) 0 := by
  have heq : d.positiveRootKFixedFactorWeight lam base = fun p i ↦
      sixNodeNodalWeight lam i *
        (sixNodePositiveCubicFreeRecoveredQuadratic lam base p.2).eval
          (lam i) *
        (d.oppositeCubic p.1).eval (lam i) := by
    rfl
  rw [heq]
  rw [contDiffAt_pi]
  intro i
  have hK : ContDiffAt ℝ ⊤
      (fun p : SixNodeCubicGcdPositiveRootKSource ↦
        (sixNodePositiveCubicFreeRecoveredQuadratic lam base p.2).eval
          (lam i)) 0 := by
    simp only [sixNodePositiveCubicFreeRecoveredQuadratic,
      generalMonicPolynomial_eval, generalMonicEval, lowerPolynomialEval,
      Fin.sum_univ_two]
    fun_prop
  have hQ : ContDiffAt ℝ ⊤
      (fun p : SixNodeCubicGcdPositiveRootKSource ↦
        (d.oppositeCubic p.1).eval (lam i)) 0 := by
    change ContDiffAt ℝ ⊤
      ((fun q ↦ (d.oppositeCubic q).eval (lam i)) ∘
        fun p : SixNodeCubicGcdPositiveRootKSource ↦ p.1) 0
    exact (d.oppositeCubic_eval_contDiffAt (lam i)).comp 0 (by fun_prop)
  exact (contDiffAt_const.mul hK).mul hQ

theorem positiveRootKFixedFactorWeightSwap_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) :
    ContDiffAt ℝ ⊤ (d.positiveRootKFixedFactorWeightSwap lam base) 0 := by
  have heq : d.positiveRootKFixedFactorWeightSwap lam base = fun p i ↦
      sixNodeNodalWeight lam i *
        (sixNodePositiveCubicFreeRecoveredQuadratic lam base p.2).eval
          (lam i) *
        (d.positiveCubic p.1).eval (lam i) := by
    rfl
  rw [heq]
  rw [contDiffAt_pi]
  intro i
  have hK : ContDiffAt ℝ ⊤
      (fun p : SixNodeCubicGcdPositiveRootKSource ↦
        (sixNodePositiveCubicFreeRecoveredQuadratic lam base p.2).eval
          (lam i)) 0 := by
    simp only [sixNodePositiveCubicFreeRecoveredQuadratic,
      generalMonicPolynomial_eval, generalMonicEval, lowerPolynomialEval,
      Fin.sum_univ_two]
    fun_prop
  have hP : ContDiffAt ℝ ⊤
      (fun p : SixNodeCubicGcdPositiveRootKSource ↦
        (d.positiveCubic p.1).eval (lam i)) 0 := by
    change ContDiffAt ℝ ⊤
      ((fun q ↦ (d.positiveCubic q).eval (lam i)) ∘
        fun p : SixNodeCubicGcdPositiveRootKSource ↦ p.1) 0
    exact (d.positiveCubic_eval_contDiffAt (lam i)).comp 0 (by fun_prop)
  exact (contDiffAt_const.mul hK).mul hP

/-- Actual fixed-sheet information, stated for the local `(q,K)`
weight chart. -/
structure SixNodePositiveCubicGcdRootKActualData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicGcdPositiveRootKSource) : Prop where
  weight_pos : ∀ i, 0 < d.positiveRootKWeightChart
    hlam hbasePos hbaseSum hbaseFixed p i
  canonical_current :
    sixNodeCanonicalCubic lam (d.positiveRootKWeightChart
      hlam hbasePos hbaseSum hbaseFixed p) = d.positiveCubic p.1
  recovered_current :
    sixNodeExplicitRecoveredQuadratic lam (d.positiveRootKWeightChart
      hlam hbasePos hbaseSum hbaseFixed p) =
        sixNodePositiveCubicFreeRecoveredQuadratic lam base p.2
  normal_zero :
    sixNodeExplicitFactorNormal lam (d.positiveRootKWeightChart
      hlam hbasePos hbaseSum hbaseFixed p) = 0
  fixed_sheet :
    sixNodeCanonicalCubic lam (d.positiveRootKWeightChart
        hlam hbasePos hbaseSum hbaseFixed p) *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam
        (d.positiveRootKWeightChart
          hlam hbasePos hbaseSum hbaseFixed p)) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam
        (d.positiveRootKWeightChart
          hlam hbasePos hbaseSum hbaseFixed p))

/-- A fixed-product family through the positive self-dual collision is
eventually represented by the `(q,K)` weight chart. -/
theorem eventually_positiveRootKActualData_along_fixedProduct
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hQzero : d.oppositeCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (e : E → SixNodeCubicGcdPositiveRootKSource) (level : E → ℝ)
    (he : ContDiffAt ℝ ⊤ e 0) (he0 : e 0 = 0)
    (hlevel : ContinuousAt level 0) (hlevel0 : level 0 = 0)
    (hproduct : ∀ᶠ x in nhds 0,
      d.positiveCubic (e x).1 * d.oppositeCubic (e x).1 =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base - level x ^ 2)) :
    ∀ᶠ x in nhds 0,
      SixNodePositiveCubicGcdRootKActualData d lam base
        hlam hbasePos hbaseSum hbaseFixed (e x) := by
  let W₀ := d.positiveRootKFixedFactorWeight lam base
  let W₁ := d.positiveRootKFixedFactorWeightSwap lam base
  let W : E → Fin 6 → ℝ := fun x ↦ W₀ (e x)
  let W₁e : E → Fin 6 → ℝ := fun x ↦ W₁ (e x)
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbasePos
  have henergyPos := sixNode_threeStepWeightEnergy_pos_of_positive
    hlam hbasePos
  have henergy : threeStepWeightEnergy lam base ≠ 0 := henergyPos.ne'
  have hnextPos := sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
    hlam hbasePos hbaseFixed
  have hdetNext := sixNode_finiteMomentGram_three_det_ne_zero
    hlam hnextPos
  have hKmono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hbasePos
  have hW₀zero : W₀ 0 = base := by
    change sixNodeFixedFactorWeight lam
      (sixNodePositiveCubicFreeRecoveredQuadratic lam base 0)
      (d.oppositeCubic 0) = base
    rw [sixNodePositiveCubicFreeRecoveredQuadratic_zero hKmono, hQzero]
    exact sixNodeFixedFactorWeight_explicit_eq_of_regular
      hlam hdet henergy hbaseFixed
  have hfixedZero : d.positiveCubic 0 * d.oppositeCubic 0 =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hbaseFixed
  have hdetW₀zero : (finiteMomentGram 3 lam (W₀ 0)).det ≠ 0 := by
    rw [hW₀zero]
    exact hdet
  have hdetArgument : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam
        (sixNodeExplicitRecoveredQuadratic lam base)
        (d.oppositeCubic 0))).det ≠ 0 := by
    rw [← sixNodePositiveCubicFreeRecoveredQuadratic_zero hKmono]
    change (finiteMomentGram 3 lam (W₀ 0)).det ≠ 0
    exact hdetW₀zero
  have hmapZeroRaw := threeStepWeightMap_fixedFactorWeight
    hlam (d.positiveCubic_isMonicOfDegree 0)
      (d.oppositeCubic_isMonicOfDegree 0) hKmono henergy hfixedZero
      hdetArgument
  have hmapZero : threeStepWeightMap lam (W₀ 0) = W₁ 0 := by
    change threeStepWeightMap lam
      (sixNodeFixedFactorWeight lam
        (sixNodePositiveCubicFreeRecoveredQuadratic lam base 0)
        (d.oppositeCubic 0)) =
      sixNodeFixedFactorWeight lam
        (sixNodePositiveCubicFreeRecoveredQuadratic lam base 0)
        (d.positiveCubic 0)
    rw [sixNodePositiveCubicFreeRecoveredQuadratic_zero hKmono]
    exact hmapZeroRaw
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    rw [hW₀zero] at hmapZero
    exact hmapZero.symm
  have hW₀diff := d.positiveRootKFixedFactorWeight_contDiffAt lam base
  have hW₁diff := d.positiveRootKFixedFactorWeightSwap_contDiffAt lam base
  have hWdiff : ContDiffAt ℝ ⊤ W 0 := by
    change ContDiffAt ℝ ⊤
      (d.positiveRootKFixedFactorWeight lam base ∘ e) 0
    have hout : ContDiffAt ℝ ⊤
        (d.positiveRootKFixedFactorWeight lam base) (e 0) := by
      rw [he0]
      exact hW₀diff
    exact hout.comp (f := e) 0 he
  have hW₁ediff : ContDiffAt ℝ ⊤ W₁e 0 := by
    change ContDiffAt ℝ ⊤
      (d.positiveRootKFixedFactorWeightSwap lam base ∘ e) 0
    have hout : ContDiffAt ℝ ⊤
        (d.positiveRootKFixedFactorWeightSwap lam base) (e 0) := by
      rw [he0]
      exact hW₁diff
    exact hout.comp (f := e) 0 he
  have hWzero : W 0 = base := by simp [W, he0, hW₀zero]
  have hW₁ezero : W₁e 0 = threeStepWeightMap lam base := by
    simp [W₁e, he0, hW₁zero]
  have hWpos : ∀ᶠ x in nhds 0, ∀ i, 0 < W x i := by
    rw [Filter.eventually_all]
    intro i
    have hi := (continuousAt_apply i (W 0)).tendsto.comp
      hWdiff.continuousAt.tendsto
    rw [hWzero] at hi
    simpa only [Function.comp_apply] using
      hi.eventually (eventually_gt_nhds (hbasePos i))
  have hW₁pos : ∀ᶠ x in nhds 0, ∀ i, 0 < W₁e x i := by
    rw [Filter.eventually_all]
    intro i
    have hi := (continuousAt_apply i (W₁e 0)).tendsto.comp
      hW₁ediff.continuousAt.tendsto
    rw [hW₁ezero] at hi
    simpa only [Function.comp_apply] using
      hi.eventually (eventually_gt_nhds (hnextPos i))
  have henergyEvent : ∀ᶠ x in nhds 0,
      threeStepWeightEnergy lam base - level x ^ 2 ≠ 0 := by
    have hc : ContinuousAt (fun _ : E ↦ threeStepWeightEnergy lam base) 0 :=
      continuousAt_const
    have ht : Tendsto
        (fun x ↦ threeStepWeightEnergy lam base - level x ^ 2)
        (nhds 0)
        (nhds (threeStepWeightEnergy lam base - level 0 ^ 2)) :=
      (hc.sub (hlevel.pow 2)).tendsto
    rw [hlevel0, zero_pow (by norm_num), sub_zero] at ht
    exact ht.eventually (eventually_ne_nhds henergy)
  have hsumW (x : E) : ∑ i : Fin 6, W x i = 1 := by
    exact sum_sixNodeFixedFactorWeight_eq_one hlam
      (sixNodePositiveCubicFreeRecoveredQuadratic_isMonicOfDegree
        lam base (e x).2)
      (d.oppositeCubic_isMonicOfDegree (e x).1)
  let z : E → SixNodeProbabilityTangent := fun x ↦
    sixNodeProbabilityTangentBetween (W x) base (hsumW x) hbaseSum
  have hzT : Tendsto z (nhds 0)
      (nhds (0 : SixNodeProbabilityTangent)) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun x ↦ W x - base) (nhds 0)
      (nhds (0 : Fin 6 → ℝ))
    have ht : Tendsto (fun x ↦ W x - base) (nhds 0)
        (nhds (W 0 - base)) :=
      hWdiff.continuousAt.tendsto.sub tendsto_const_nhds
    simpa only [hWzero, sub_self] using ht
  have hleft := eventually_sixNodePositivePKCoordinateInverse_map
    hlam hbasePos hbaseSum hbaseFixed
  have hleftAlong := hzT.eventually hleft
  filter_upwards [hWpos, hW₁pos, henergyEvent, hproduct,
    hleftAlong] with x hWposx hW₁posx hCx hproductx hleftx
  have hdetx : (finiteMomentGram 3 lam (W x)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hWposx
  have hdet₁x : (finiteMomentGram 3 lam (W₁e x)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hW₁posx
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (d.positiveCubic_isMonicOfDegree (e x).1)
      (d.oppositeCubic_isMonicOfDegree (e x).1)
      (sixNodePositiveCubicFreeRecoveredQuadratic_isMonicOfDegree
        lam base (e x).2) hCx hproductx
      (by simpa only [W, W₀, positiveRootKFixedFactorWeight] using hdetx)
      (by simpa only [W₁e, W₁,
        positiveRootKFixedFactorWeightSwap] using hdet₁x)
  rcases hactual with ⟨_hsum, _hsum₁, hcanonical, hcanonical₁,
    henergyEq, _henergy₁Eq, hmap, hKactual, _hKactual₁,
    hnormal⟩
  have hcanonicalW : sixNodeCanonicalCubic lam (W x) =
      d.positiveCubic (e x).1 := by
    simpa only [W, W₀, positiveRootKFixedFactorWeight] using hcanonical
  have hcanonicalW₁ : sixNodeCanonicalCubic lam (W₁e x) =
      d.oppositeCubic (e x).1 := by
    simpa only [W₁e, W₁, positiveRootKFixedFactorWeightSwap] using
      hcanonical₁
  have henergyW : threeStepWeightEnergy lam (W x) =
      threeStepWeightEnergy lam base - level x ^ 2 := by
    simpa only [W, W₀, positiveRootKFixedFactorWeight] using henergyEq
  have hmapW : threeStepWeightMap lam (W x) = W₁e x := by
    simpa only [W, W₀, W₁e, W₁, positiveRootKFixedFactorWeight,
      positiveRootKFixedFactorWeightSwap] using hmap
  have hKactualW : sixNodeExplicitRecoveredQuadratic lam (W x) =
      sixNodePositiveCubicFreeRecoveredQuadratic lam base (e x).2 := by
    simpa only [W, W₀, positiveRootKFixedFactorWeight] using hKactual
  have hnormalW : sixNodeExplicitFactorNormal lam (W x) = 0 := by
    simpa only [W, W₀, positiveRootKFixedFactorWeight] using hnormal
  have hchartW : sixNodeProbabilityAffineChart base (z x) = W x := by
    funext i
    simp only [sixNodeProbabilityAffineChart, z,
      sixNodeProbabilityTangentBetween, Pi.add_apply, Pi.sub_apply]
    ring
  have hcoord : sixNodePositivePKCoordinateMap lam base (z x) =
      d.positiveRootKStateMap (e x) := by
    apply Prod.ext
    · funext j
      change
        (sixNodeCanonicalCubic lam
              (sixNodeProbabilityAffineChart base (z x))).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
          (d.positiveCubic (e x).1).coeff (j : ℕ) -
            (d.positiveCubic 0).coeff (j : ℕ)
      rw [hchartW]
      rw [hcanonicalW, hPzero]
    · funext j
      change
        (sixNodeExplicitRecoveredQuadratic lam
              (sixNodeProbabilityAffineChart base (z x))).coeff (j : ℕ) -
            (sixNodeExplicitRecoveredQuadratic lam base).coeff (j : ℕ) =
          (e x).2 j
      rw [hchartW]
      rw [hKactualW, sixNodePositiveCubicFreeRecoveredQuadratic_coeff]
      ring
  have htangent :
      d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed (e x) = z x := by
    rw [positiveRootKProbabilityTangentChart, ← hcoord]
    exact hleftx
  have hchartEq : d.positiveRootKWeightChart
      hlam hbasePos hbaseSum hbaseFixed (e x) = W x := by
    rw [positiveRootKWeightChart, htangent, hchartW]
  have hfixedActual : sixNodeCanonicalCubic lam (W x) *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam (W x)) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam (W x)) := by
    rw [hcanonicalW, hmapW, hcanonicalW₁, henergyW]
    exact hproductx
  refine {
    weight_pos := ?_
    canonical_current := ?_
    recovered_current := ?_
    normal_zero := ?_
    fixed_sheet := ?_ }
  · rw [hchartEq]
    exact hWposx
  · rw [hchartEq]
    exact hcanonicalW
  · rw [hchartEq]
    exact hKactualW
  · rw [hchartEq]
    exact hnormalW
  · rw [hchartEq]
    exact hfixedActual

private theorem oppositeCubic_zero_eq_canonicalSwap_of_selfDual
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    d.oppositeCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
  rw [d.oppositeCubic_zero, hPzero, hself]

/-- Actual positive root-`K` data on the `a=0,d=0` allocation line. -/
theorem eventually_fourLineAC_rootKActualData
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      SixNodePositiveCubicGcdRootKActualData d lam base
        hlam hbasePos hbaseSum hbaseFixed
        (sixNodeCubicGcdFourLineToRootK
          (((kt.1, kt.2), 0), kt.2)) := by
  apply d.eventually_positiveRootKActualData_along_fixedProduct
    hlam hbasePos hbaseSum hbaseFixed hPzero
      (d.oppositeCubic_zero_eq_canonicalSwap_of_selfDual hPzero hself)
      (fun kt : (Fin 2 → ℝ) × ℝ ↦ sixNodeCubicGcdFourLineToRootK
        (((kt.1, kt.2), 0), kt.2))
      (fun kt : (Fin 2 → ℝ) × ℝ ↦ kt.2)
  · have hins : ContDiff ℝ ⊤ (fun kt : (Fin 2 → ℝ) × ℝ ↦
        ((((kt.1, kt.2), 0), kt.2) : SixNodeCubicGcdFourLineSource)) := by
      fun_prop
    exact (contDiff_sixNodeCubicGcdFourLineToRootK ⊤).contDiffAt.comp
      0 hins.contDiffAt
  · change sixNodeCubicGcdFourLineToRootK 0 = 0
    exact sixNodeCubicGcdFourLineToRootK_zero
  · fun_prop
  · simp
  · simpa only using d.eventually_fourLineAC_fixedProduct

/-- Actual positive root-`K` data on the `a=0,c=0` allocation line. -/
theorem eventually_fourLineAD_rootKActualData
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      SixNodePositiveCubicGcdRootKActualData d lam base
        hlam hbasePos hbaseSum hbaseFixed
        (sixNodeCubicGcdFourLineToRootK
          (((kt.1, 0), kt.2), kt.2)) := by
  apply d.eventually_positiveRootKActualData_along_fixedProduct
    hlam hbasePos hbaseSum hbaseFixed hPzero
      (d.oppositeCubic_zero_eq_canonicalSwap_of_selfDual hPzero hself)
      (fun kt : (Fin 2 → ℝ) × ℝ ↦ sixNodeCubicGcdFourLineToRootK
        (((kt.1, 0), kt.2), kt.2))
      (fun kt : (Fin 2 → ℝ) × ℝ ↦ kt.2)
  · have hins : ContDiff ℝ ⊤ (fun kt : (Fin 2 → ℝ) × ℝ ↦
        ((((kt.1, 0), kt.2), kt.2) : SixNodeCubicGcdFourLineSource)) := by
      fun_prop
    exact (contDiff_sixNodeCubicGcdFourLineToRootK ⊤).contDiffAt.comp
      0 hins.contDiffAt
  · change sixNodeCubicGcdFourLineToRootK 0 = 0
    exact sixNodeCubicGcdFourLineToRootK_zero
  · fun_prop
  · simp
  · simpa only using d.eventually_fourLineAD_fixedProduct

/-- Actual positive root-`K` data on the `b=0,c=0` allocation line. -/
theorem eventually_fourLineBD_rootKActualData
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      SixNodePositiveCubicGcdRootKActualData d lam base
        hlam hbasePos hbaseSum hbaseFixed
        (sixNodeCubicGcdFourLineToRootK
          (((kt.1, 0), kt.2), 0)) := by
  apply d.eventually_positiveRootKActualData_along_fixedProduct
    hlam hbasePos hbaseSum hbaseFixed hPzero
      (d.oppositeCubic_zero_eq_canonicalSwap_of_selfDual hPzero hself)
      (fun kt : (Fin 2 → ℝ) × ℝ ↦ sixNodeCubicGcdFourLineToRootK
        (((kt.1, 0), kt.2), 0))
      (fun kt : (Fin 2 → ℝ) × ℝ ↦ kt.2)
  · have hins : ContDiff ℝ ⊤ (fun kt : (Fin 2 → ℝ) × ℝ ↦
        ((((kt.1, 0), kt.2), 0) : SixNodeCubicGcdFourLineSource)) := by
      fun_prop
    exact (contDiff_sixNodeCubicGcdFourLineToRootK ⊤).contDiffAt.comp
      0 hins.contDiffAt
  · change sixNodeCubicGcdFourLineToRootK 0 = 0
    exact sixNodeCubicGcdFourLineToRootK_zero
  · fun_prop
  · simp
  · simpa only using d.eventually_fourLineBD_fixedProduct

/-- Actual positive root-`K` data on the `b=0,d=0` allocation line. -/
theorem eventually_fourLineBC_rootKActualData
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      SixNodePositiveCubicGcdRootKActualData d lam base
        hlam hbasePos hbaseSum hbaseFixed
        (sixNodeCubicGcdFourLineToRootK
          (((kt.1, kt.2), 0), 0)) := by
  apply d.eventually_positiveRootKActualData_along_fixedProduct
    hlam hbasePos hbaseSum hbaseFixed hPzero
      (d.oppositeCubic_zero_eq_canonicalSwap_of_selfDual hPzero hself)
      (fun kt : (Fin 2 → ℝ) × ℝ ↦ sixNodeCubicGcdFourLineToRootK
        (((kt.1, kt.2), 0), 0))
      (fun kt : (Fin 2 → ℝ) × ℝ ↦ kt.2)
  · have hins : ContDiff ℝ ⊤ (fun kt : (Fin 2 → ℝ) × ℝ ↦
        ((((kt.1, kt.2), 0), 0) : SixNodeCubicGcdFourLineSource)) := by
      fun_prop
    exact (contDiff_sixNodeCubicGcdFourLineToRootK ⊤).contDiffAt.comp
      0 hins.contDiffAt
  · change sixNodeCubicGcdFourLineToRootK 0 = 0
    exact sixNodeCubicGcdFourLineToRootK_zero
  · fun_prop
  · simp
  · simpa only using d.eventually_fourLineBC_fixedProduct

end SixNodeCubicGcdSplitRootData

end

end ProofProject
