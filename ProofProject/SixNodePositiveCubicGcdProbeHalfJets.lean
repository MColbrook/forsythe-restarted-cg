module

public import ProofProject.SixNodePositiveCubicGcdCoefficientDeterminantBridge
public import ProofProject.SixNodeCubicGcdFirstJetObstruction
public import ProofProject.SixNodeActualCurvatureEvaluation
public import ProofProject.SixNodePositiveQuadraticGcdDiagonalCrossing
public import ProofProject.FiveNodeCompletionZeroExternalUnforced

@[expose] public section


/-!
# Concrete cubic-gcd probe half-jets

This file evaluates the current affine-normal half jets along an arbitrary
fixed-`K` signed-root line.  The proof differentiates the exact factor
identity twice.  Its first derivative forces the outgoing cubic jet to be
the negative of the prescribed incoming jet; the second derivative is then
the finite quadratic obstruction from the interpolation module.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 12000000

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- The fixed-`K` scalar signed-root line used below. -/
def positiveRootKScalarLine (q : Fin 3 → ℝ) (t : ℝ) :
    SixNodeCubicGcdPositiveRootKSource :=
  (t • q, 0)

@[simp]
theorem positiveRootKScalarLine_zero (q : Fin 3 → ℝ) :
    positiveRootKScalarLine q 0 = 0 := by
  simp [positiveRootKScalarLine]

private theorem positiveRootKScalarLine_tendsto (q : Fin 3 → ℝ) :
    Tendsto (positiveRootKScalarLine q) (nhds 0) (nhds 0) := by
  have h : ContinuousAt (positiveRootKScalarLine q) 0 := by
    unfold positiveRootKScalarLine
    fun_prop
  simpa using h.tendsto

/-- The local `(P,K)` inverse really gives the prescribed incoming cubic
and the base recovered quadratic along every fixed-`K` signed-root line. -/
theorem eventually_positiveRootKScalarLine_cubic_quadratic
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
    (q : Fin 3 → ℝ) :
    let W : ℝ → Fin 6 → ℝ := fun t ↦
      d.positiveRootKWeightChart
        hlam hbasePos hbaseSum hbaseFixed (positiveRootKScalarLine q t)
    ∀ᶠ t in nhds 0,
      sixNodeCanonicalCubic lam (W t) = d.positiveCubic (t • q) ∧
        sixNodeExplicitRecoveredQuadratic lam (W t) =
          sixNodeExplicitRecoveredQuadratic lam base := by
  dsimp only
  let z : ℝ → SixNodeProbabilityTangent := fun t ↦
    d.positiveRootKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed (positiveRootKScalarLine q t)
  let W : ℝ → Fin 6 → ℝ := fun t ↦
    d.positiveRootKWeightChart
      hlam hbasePos hbaseSum hbaseFixed (positiveRootKScalarLine q t)
  have hpT := positiveRootKScalarLine_tendsto q
  have hstate := hpT.eventually
    (d.eventually_positivePKCoordinateMap_positiveRootKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed)
  have hzT : Tendsto z (nhds 0) (nhds 0) := by
    have hout := (d.positiveRootKProbabilityTangentChart_contDiffAt_twelve
      hlam hbasePos hbaseSum hbaseFixed).continuousAt.tendsto
    have hcomp := hout.comp hpT
    change Tendsto
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed ∘ positiveRootKScalarLine q)
      (nhds 0) (nhds 0)
    simpa using hcomp
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbasePos
  have henergy :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hbasePos).ne'
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam base i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hbasePos hbaseFixed
  have hdetNext := sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
  have henergyNext :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hnextPos).ne'
  have hregular := hzT.eventually
    (eventually_sixNodeProbabilityAffineChart_regular_denominators
      hdet henergy hdetNext henergyNext)
  filter_upwards [hstate, hregular] with t hstateT hreg
  have hstateT' : sixNodePositivePKCoordinateMap lam base (z t) =
      d.positiveRootKStateMap (positiveRootKScalarLine q t) := by
    simpa [z] using hstateT
  have hW : W t = sixNodeProbabilityAffineChart base (z t) := by
    rfl
  constructor
  · apply monicCubic_eq_of_centered_lower_coefficients
      (P₀ := sixNodeCanonicalCubic lam base)
      (Q₀ := d.positiveCubic 0)
      (sixNodeCanonicalCubic_isMonicOfDegree lam _)
      (d.positiveCubic_isMonicOfDegree (t • q))
    · exact hPzero.symm
    · intro j
      have hj := congrFun (congrArg Prod.fst hstateT') j
      dsimp only [sixNodePositivePKCoordinateMap, positiveRootKStateMap,
        positiveCubicCoefficientMap, positiveRootKScalarLine] at hj
      change
        (sixNodeCanonicalCubic lam (W t)).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
          (d.positiveCubic (t • q)).coeff (j : ℕ) -
            (d.positiveCubic 0).coeff (j : ℕ)
      rw [hW]
      exact hj
  · apply monicQuadratic_eq_of_lower_coefficients
      (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hreg.1 hreg.2.1)
      (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
        hlam hbasePos)
    intro j
    have hj := congrFun (congrArg Prod.snd hstateT') j
    dsimp only [sixNodePositivePKCoordinateMap, positiveRootKStateMap,
      positiveRootKScalarLine] at hj
    have hz : (0 : Fin 2 → ℝ) j = 0 := rfl
    rw [hz] at hj
    change
      (sixNodeExplicitRecoveredQuadratic lam (W t)).coeff (j : ℕ) =
        (sixNodeExplicitRecoveredQuadratic lam base).coeff (j : ℕ)
    rw [hW]
    linarith

/-- Half-second current normals on a fixed-`K` signed-root line are the
normalized quadratic obstruction determined by its incoming cubic first
jet. -/
theorem positiveRootKScalarLine_currentNormal_halfJets
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hKfac : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma)
    (q : Fin 3 → ℝ) (p R : ℝ[X])
    (hpFirst : ∀ x,
      deriv (fun t : ℝ ↦ (d.positiveCubic (t • q)).eval x) 0 =
        p.eval x)
    (hRdeg : R.natDegree ≤ 2)
    (hR₀ : R.eval r₀ =
      (sixNodeExplicitRecoveredQuadratic lam base).eval r₀ *
        (p.eval r₀) ^ 2)
    (hR₁ : R.eval r₁ =
      (sixNodeExplicitRecoveredQuadratic lam base).eval r₁ *
        (p.eval r₁) ^ 2)
    (hR₂ : R.eval r₂ =
      (sixNodeExplicitRecoveredQuadratic lam base).eval r₂ *
        (p.eval r₂) ^ 2)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    (hGrho : (sixNodeCanonicalCubic lam base).eval rho ≠ 0)
    (hGsigma : (sixNodeCanonicalCubic lam base).eval sigma ≠ 0)
    (hlowerFirst : deriv (fun t : ℝ ↦
      sixNodePositiveTangentCurrentLowerNormal lam base
        (d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed
            (positiveRootKScalarLine q t))) 0 = 0)
    (hupperFirst : deriv (fun t : ℝ ↦
      sixNodePositiveTangentCurrentUpperNormal lam base
        (d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed
            (positiveRootKScalarLine q t))) 0 = 0) :
    ((2 : ℝ)⁻¹ * iteratedDeriv 2 (fun t : ℝ ↦
          sixNodePositiveTangentCurrentLowerNormal lam base
            (d.positiveRootKProbabilityTangentChart
              hlam hbasePos hbaseSum hbaseFixed
                (positiveRootKScalarLine q t))) 0 =
        sixNodeCubicGcdNormalizedObstruction
          (sixNodeCanonicalCubic lam base) R rho) ∧
      ((2 : ℝ)⁻¹ * iteratedDeriv 2 (fun t : ℝ ↦
          sixNodePositiveTangentCurrentUpperNormal lam base
            (d.positiveRootKProbabilityTangentChart
              hlam hbasePos hbaseSum hbaseFixed
                (positiveRootKScalarLine q t))) 0 =
        sixNodeCubicGcdNormalizedObstruction
          (sixNodeCanonicalCubic lam base) R sigma) := by
  let W : ℝ → Fin 6 → ℝ := fun t ↦
    d.positiveRootKWeightChart
      hlam hbasePos hbaseSum hbaseFixed (positiveRootKScalarLine q t)
  let V : ℝ → Fin 6 → ℝ := fun t ↦
    threeStepWeightMap lam (W t)
  let Kc : ℝ → ℝ[X] := fun t ↦
    sixNodeExplicitRecoveredQuadratic lam (W t)
  let A : ℝ → ℝ[X] := fun t ↦
    sixNodeCanonicalCubic lam (W t)
  let B : ℝ → ℝ[X] := fun t ↦
    sixNodeCanonicalCubic lam (V t)
  let U : ℝ → ℝ[X] := fun t ↦
    sixNodeExplicitFactorNormal lam (W t)
  let Kn : ℝ → ℝ[X] := fun t ↦
    sixNodeExplicitRecoveredQuadratic lam (V t)
  let H : ℝ → ℝ := fun t ↦ threeStepWeightEnergy lam (V t)
  let G := sixNodeCanonicalCubic lam base
  let K := sixNodeExplicitRecoveredQuadratic lam base
  let D := sixNodeNodalPolynomial lam
  let C₀ := threeStepWeightEnergy lam base
  have hpLine : ContDiffAt ℝ 12 (positiveRootKScalarLine q) 0 := by
    unfold positiveRootKScalarLine
    fun_prop
  have hWdiff : ContDiffAt ℝ 12 W 0 := by
    have hout := d.positiveRootKWeightChart_contDiffAt_twelve
      hlam hbasePos hbaseSum hbaseFixed
    have houtAt : ContDiffAt ℝ 12
        (d.positiveRootKWeightChart
          hlam hbasePos hbaseSum hbaseFixed)
        (positiveRootKScalarLine q 0) := by
      simpa using hout
    have hcomp := houtAt.comp 0 hpLine
    simpa [W, Function.comp_def] using hcomp
  have hWzero : W 0 = base := by simp [W]
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbasePos
  have henergy :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hbasePos).ne'
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam base i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hbasePos hbaseFixed
  have hdetNext := sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
  have henergyNext :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hnextPos).ne'
  have hTdiff : ContDiffAt ℝ 12 (threeStepWeightMap lam) base :=
    (contDiffAt_threeStepWeightMap lam hdet henergy).of_le (by norm_num)
  have hVdiff : ContDiffAt ℝ 12 V 0 := by
    have hout : ContDiffAt ℝ 12 (threeStepWeightMap lam) (W 0) := by
      rw [hWzero]
      exact hTdiff
    simpa [V, Function.comp_def] using hout.comp 0 hWdiff
  have hVzero : V 0 = threeStepWeightMap lam base := by
    simp [V, hWzero]
  have hWT : Tendsto W (nhds 0) (nhds base) := by
    simpa only [hWzero] using hWdiff.continuousAt.tendsto
  have hVT : Tendsto V (nhds 0)
      (nhds (threeStepWeightMap lam base)) := by
    simpa only [hVzero] using hVdiff.continuousAt.tendsto
  have hdetT :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp hWT
  have hHT :=
    (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp hWT
  have hdetNextT :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp hVT
  have hHnextT :=
    (contDiffAt_threeStepWeightEnergy lam hdetNext).continuousAt.tendsto.comp hVT
  have hregular : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (W t)).det ≠ 0 ∧
        threeStepWeightEnergy lam (W t) ≠ 0 ∧
        (finiteMomentGram 3 lam (V t)).det ≠ 0 ∧
        threeStepWeightEnergy lam (V t) ≠ 0 := by
    filter_upwards
      [hdetT.eventually (eventually_ne_nhds hdet),
        hHT.eventually (eventually_ne_nhds henergy),
        hdetNextT.eventually (eventually_ne_nhds hdetNext),
        hHnextT.eventually (eventually_ne_nhds henergyNext)] with
        t hd hH hd1 hH1
    exact ⟨hd, hH, hd1, hH1⟩
  have hAK : ∀ᶠ t in nhds (0 : ℝ),
      A t = d.positiveCubic (t • q) ∧ Kc t = K := by
    simpa [A, Kc, K, W] using
      d.eventually_positiveRootKScalarLine_cubic_quadratic
        hlam hbasePos hbaseSum hbaseFixed hPzero q
  have hKmono : ∀ᶠ t in nhds (0 : ℝ),
      (Kc t).IsMonicOfDegree 2 := by
    filter_upwards [hregular] with t ht
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam ht.1 ht.2.1
  have hAmono : ∀ᶠ t in nhds (0 : ℝ),
      (A t).IsMonicOfDegree 3 :=
    Filter.Eventually.of_forall fun t ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam (W t)
  have hBmono : ∀ᶠ t in nhds (0 : ℝ),
      (B t).IsMonicOfDegree 3 :=
    Filter.Eventually.of_forall fun t ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam (V t)
  have hUaffine : ∀ᶠ t in nhds (0 : ℝ), (U t).natDegree ≤ 1 := by
    filter_upwards [hregular] with t ht
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  have hKnmono : ∀ᶠ t in nhds (0 : ℝ),
      (Kn t).IsMonicOfDegree 2 := by
    filter_upwards [hregular] with t ht
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam ht.2.2.1 ht.2.2.2
  have hKdiff (j : Fin 2) : ContDiffAt ℝ 2
      (fun t ↦ (Kc t).coeff (j : ℕ)) 0 := by
    have hout := contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet henergy j
    have houtAt : ContDiffAt ℝ 12
        (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff (j : ℕ))
        (W 0) := by
      rw [hWzero]
      exact hout.of_le (by simp)
    change ContDiffAt ℝ 2
      ((fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff (j : ℕ)) ∘ W) 0
    exact (houtAt.comp 0 hWdiff).of_le (by norm_num)
  have hAdiff (j : Fin 3) : ContDiffAt ℝ 2
      (fun t ↦ (A t).coeff (j : ℕ)) 0 := by
    have hout := contDiffAt_sixNodeCanonicalCubic_coeff hdet j
    have houtAt : ContDiffAt ℝ 12
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) (W 0) := by
      rw [hWzero]
      exact hout.of_le (by simp)
    change ContDiffAt ℝ 2
      ((fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) ∘ W) 0
    exact (houtAt.comp 0 hWdiff).of_le (by norm_num)
  have hBdiff (j : Fin 3) : ContDiffAt ℝ 2
      (fun t ↦ (B t).coeff (j : ℕ)) 0 := by
    have hout := contDiffAt_sixNodeCanonicalCubic_coeff hdetNext j
    have houtAt : ContDiffAt ℝ 12
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) (V 0) := by
      rw [hVzero]
      exact hout.of_le (by simp)
    change ContDiffAt ℝ 2
      ((fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) ∘ V) 0
    exact (houtAt.comp 0 hVdiff).of_le (by norm_num)
  have hUdiff (j : Fin 2) : ContDiffAt ℝ 2
      (fun t ↦ (U t).coeff (j : ℕ)) 0 := by
    have hout := contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houtAt : ContDiffAt ℝ 12
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ)) (W 0) := by
      rw [hWzero]
      exact hout.of_le (by simp)
    change ContDiffAt ℝ 2
      ((fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ)) ∘ W) 0
    exact (houtAt.comp 0 hWdiff).of_le (by norm_num)
  have hKndiff (j : Fin 2) : ContDiffAt ℝ 2
      (fun t ↦ (Kn t).coeff (j : ℕ)) 0 := by
    have hout := contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdetNext henergyNext j
    have houtAt : ContDiffAt ℝ 12
        (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff (j : ℕ))
        (V 0) := by
      rw [hVzero]
      exact hout.of_le (by simp)
    change ContDiffAt ℝ 2
      ((fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff (j : ℕ)) ∘ V) 0
    exact (houtAt.comp 0 hVdiff).of_le (by norm_num)
  have hHdiff : ContDiffAt ℝ 2 H 0 := by
    have hout := contDiffAt_threeStepWeightEnergy lam hdetNext
    have houtAt : ContDiffAt ℝ 12 (threeStepWeightEnergy lam) (V 0) := by
      rw [hVzero]
      exact hout.of_le (by simp)
    change ContDiffAt ℝ 2 ((threeStepWeightEnergy lam) ∘ V) 0
    exact (houtAt.comp 0 hVdiff).of_le (by norm_num)
  have hKzero : Kc 0 = K := by simp [Kc, K, hWzero]
  have hAzero : A 0 = G := by simp [A, G, hWzero]
  have hBzero : B 0 = G := by simp [B, G, hVzero, hself]
  obtain ⟨hHbase, hKnbase, hUbase⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates
      hlam hbasePos hbaseFixed
  have hUzero : U 0 = 0 := by simpa [U, hWzero] using hUbase
  have hKnzero : Kn 0 = K := by simpa [Kn, K, hVzero] using hKnbase
  have hHzero : H 0 = C₀ := by simpa [H, C₀, hVzero] using hHbase
  have hfactor : ∀ᶠ t in nhds (0 : ℝ),
      Kc t * A t * B t = D * (Kc t + U t) + C (H t) * Kn t := by
    filter_upwards [hregular] with t ht
    simpa [Kc, A, B, U, Kn, H, D, V] using
      sixNode_explicit_factor_identity_of_regular
        hlam ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  let kappa := fiveNodeQuadraticFirstJet Kc
  let pA := fiveNodeCubicFirstJet A
  let pB := fiveNodeCubicFirstJet B
  let u := fiveNodeAffineFirstJet U
  let kNext := fiveNodeQuadraticFirstJet Kn
  have hkappa : kappa = 0 := by
    apply Polynomial.funext
    intro x
    rw [← fiveNodeQuadraticFirstJet_eval hKmono
      (fun j ↦ (hKdiff j).differentiableAt (by norm_num))]
    have heq : (fun t ↦ (Kc t).eval x) =ᶠ[nhds 0]
        fun _ ↦ K.eval x := hAK.mono fun t ht ↦ by
          exact congrArg (fun F : ℝ[X] ↦ F.eval x) ht.2
    rw [heq.deriv_eq, deriv_const]
    simp
  have hpA : pA = p := by
    apply Polynomial.funext
    intro x
    rw [← fiveNodeCubicFirstJet_eval hAmono
      (fun j ↦ (hAdiff j).differentiableAt (by norm_num))]
    have heq : (fun t ↦ (A t).eval x) =ᶠ[nhds 0]
        fun t ↦ (d.positiveCubic (t • q)).eval x :=
      hAK.mono fun t ht ↦ by
        exact congrArg (fun F : ℝ[X] ↦ F.eval x) ht.1
    rw [heq.deriv_eq, hpFirst]
  let lower : ℝ → ℝ := fun t ↦
    sixNodePositiveTangentCurrentLowerNormal lam base
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed (positiveRootKScalarLine q t))
  let upper : ℝ → ℝ := fun t ↦
    sixNodePositiveTangentCurrentUpperNormal lam base
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed (positiveRootKScalarLine q t))
  have hcurrentEval : ∀ᶠ t in nhds (0 : ℝ),
      lower t = (U t).eval rho ∧ upper t = (U t).eval sigma := by
    filter_upwards [hAK, hregular] with t hakt ht
    have hKfacT : Kc t = (X - C rho) * (X - C sigma) :=
      hakt.2.trans hKfac
    have hUdeg : (U t).natDegree ≤ 1 :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    have hk0 : (sixNodeExplicitRecoveredQuadraticCoefficients lam (W t)) 0 =
        rho * sigma := by
      change (Kc t).coeff 0 = _
      rw [hKfacT]
      exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
    have hk1 : (sixNodeExplicitRecoveredQuadraticCoefficients lam (W t)) 1 =
        -(rho + sigma) := by
      change (Kc t).coeff 1 = _
      rw [hKfacT]
      exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
    have hlowerRoot : sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam (W t)) = rho :=
      sixNodeLowerRootOfCoefficients_eq hk0 hk1 hrs
    have hupperRoot : sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam (W t)) = sigma :=
      sixNodeUpperRootOfCoefficients_eq hk0 hk1 hrs
    constructor
    · unfold lower sixNodePositiveTangentCurrentLowerNormal
      change sixNodeCleanFactorCoordinateCurrentLowerNormal
        (sixNodeExplicitFactorCoordinates lam (W t)) = (U t).eval rho
      unfold sixNodeCleanFactorCoordinateCurrentLowerNormal
        sixNodeExplicitFactorCoordinates
      rw [hlowerRoot]
      change (U t).coeff 1 * rho + (U t).coeff 0 = (U t).eval rho
      exact (affinePolynomial_eval_eq_coefficients hUdeg rho).symm
    · unfold upper sixNodePositiveTangentCurrentUpperNormal
      change sixNodeCleanFactorCoordinateCurrentUpperNormal
        (sixNodeExplicitFactorCoordinates lam (W t)) = (U t).eval sigma
      unfold sixNodeCleanFactorCoordinateCurrentUpperNormal
        sixNodeExplicitFactorCoordinates
      rw [hupperRoot]
      change (U t).coeff 1 * sigma + (U t).coeff 0 = (U t).eval sigma
      exact (affinePolynomial_eval_eq_coefficients hUdeg sigma).symm
  have huRho : u.eval rho = 0 := by
    rw [← fiveNodeAffineFirstJet_eval hUaffine
      (fun j ↦ (hUdiff j).differentiableAt (by norm_num))]
    have heq : (fun t ↦ (U t).eval rho) =ᶠ[nhds 0] lower :=
      hcurrentEval.mono fun t ht ↦ ht.1.symm
    rw [heq.deriv_eq]
    simpa only [lower] using hlowerFirst
  have huSigma : u.eval sigma = 0 := by
    rw [← fiveNodeAffineFirstJet_eval hUaffine
      (fun j ↦ (hUdiff j).differentiableAt (by norm_num))]
    have heq : (fun t ↦ (U t).eval sigma) =ᶠ[nhds 0] upper :=
      hcurrentEval.mono fun t ht ↦ ht.2.symm
    rw [heq.deriv_eq]
    simpa only [upper] using hupperFirst
  have hu : u = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      (fiveNodeAffineFirstJet_natDegree_le_one U) hrs.ne huRho huSigma
  have hfirstRaw := fiveNode_factor_first_identity
    (D := D) (Kbar := K) (Abar := G) (Bbar := G) (C := C₀)
    (K := Kc) (A := A) (B := B) (U := U) (Knext := Kn) (H := H)
    hKmono hAmono hBmono hUaffine hKnmono hKdiff hAdiff hBdiff
      hUdiff hKndiff hHdiff hKzero hAzero hBzero hUzero hKnzero hHzero
        hfactor
  have hfirst : K * pA * G + K * G * pB =
      C (deriv H 0) * K + C C₀ * kNext := by
    dsimp only [kappa, pA, pB, u, kNext] at hkappa hpA hu ⊢
    rw [hkappa, hu] at hfirstRaw
    simpa only [zero_mul, mul_zero, zero_add, add_zero] using hfirstRaw
  have hGfactor : G = (X - C r₀) * (X - C r₁) * (X - C r₂) := by
    change sixNodeCanonicalCubic lam base = _
    rw [← hPzero]
    exact d.positiveCubic_zero
  have hG₀ : G.eval r₀ = 0 := by simp [hGfactor]
  have hG₁ : G.eval r₁ = 0 := by simp [hGfactor]
  have hG₂ : G.eval r₂ = 0 := by simp [hGfactor]
  have hGne : G ≠ 0 := by
    rw [hGfactor]
    exact mul_ne_zero
      (mul_ne_zero (X_sub_C_ne_zero r₀) (X_sub_C_ne_zero r₁))
      (X_sub_C_ne_zero r₂)
  obtain ⟨hpB, hHfirst⟩ :=
    sixNodeCubicGcd_firstFactorIdentity_forces_opposite
      hfirst
      (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
        hlam hbasePos)
      (fiveNodeQuadraticFirstJet_natDegree_le_one Kn)
      hG₀ hG₁ hG₂ hr₀r₁ hr₀r₂ hr₁r₂ hGne
  have hbaseSquare : D + C C₀ = G ^ 2 := by
    dsimp only [D, C₀, G]
    rw [← hbaseFixed, hself]
    ring
  have hhalfRaw := sixNode_factor_halfSecond_identity
    (D := D) (Kbar := K) (Abar := G) (Bbar := G) (C := C₀)
    (kappa := kappa) (pA := pA) (pB := pB)
    (K := Kc) (A := A) (B := B) (U := U) (Knext := Kn) (H := H)
    hKmono hAmono hBmono hUaffine hKnmono hKdiff hAdiff hBdiff
      hUdiff hKndiff hHdiff hKzero hAzero hBzero hKnzero hHzero
      (fun x ↦ fiveNodeQuadraticFirstJet_eval hKmono
        (fun j ↦ (hKdiff j).differentiableAt (by norm_num)) x)
      (fun x ↦ fiveNodeCubicFirstJet_eval hAmono
        (fun j ↦ (hAdiff j).differentiableAt (by norm_num)) x)
      (fun x ↦ fiveNodeCubicFirstJet_eval hBmono
        (fun j ↦ (hBdiff j).differentiableAt (by norm_num)) x)
      hHfirst hfactor
  let A₂ := sixNodeCubicHalfSecondJet A
  let B₂ := sixNodeCubicHalfSecondJet B
  let U₂ := sixNodeAffineHalfSecondJet U
  let Kn₂ := sixNodeQuadraticHalfSecondJet Kn
  have hKhalf : sixNodeQuadraticHalfSecondJet Kc = 0 := by
    unfold sixNodeQuadraticHalfSecondJet
    have hcoeff (j : Fin 2) : iteratedDeriv 2
        (fun t ↦ (Kc t).coeff (j : ℕ)) 0 = 0 := by
      have heq : (fun t ↦ (Kc t).coeff (j : ℕ)) =ᶠ[nhds 0]
          fun _ ↦ K.coeff (j : ℕ) := hAK.mono fun t ht ↦ by
            exact congrArg (fun F : ℝ[X] ↦ F.coeff (j : ℕ)) ht.2
      rw [heq.iteratedDeriv_eq 2]
      simp [iteratedDeriv_const]
    have hcoeffOne : iteratedDeriv 2 (fun t ↦ (Kc t).coeff 1) 0 = 0 := by
      simpa using hcoeff (1 : Fin 2)
    have hcoeffZero : iteratedDeriv 2 (fun t ↦ (Kc t).coeff 0) 0 = 0 := by
      simpa using hcoeff (0 : Fin 2)
    rw [hcoeffOne, hcoeffZero]
    simp
  have hhalf : K * A₂ * G + K * G * B₂ - K * p ^ 2 =
      D * U₂ + C ((2 : ℝ)⁻¹ * iteratedDeriv 2 H 0) * K +
        C C₀ * Kn₂ := by
    rw [hKhalf, hkappa, hpB, hpA] at hhalfRaw
    dsimp only [A₂, B₂, U₂, Kn₂]
    linear_combination hhalfRaw
  have hKrho : K.eval rho = 0 := by simp [K, hKfac]
  have hKsigma : K.eval sigma = 0 := by simp [K, hKfac]
  have hUevalRho := sixNodeCubicGcd_affineHalfJet_eval_eq_normalizedObstruction
    hbaseSquare hhalf (sixNodeAffineHalfSecondJet_natDegree_le_one U)
    (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hbasePos).natDegree_eq.le
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one Kn) hRdeg
    hr₀r₁ hr₀r₂ hr₁r₂ hG₀ hG₁ hG₂ hR₀ hR₁ hR₂
    hKrho (by simpa [G] using hGrho)
  have hUevalSigma := sixNodeCubicGcd_affineHalfJet_eval_eq_normalizedObstruction
    hbaseSquare hhalf (sixNodeAffineHalfSecondJet_natDegree_le_one U)
    (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hbasePos).natDegree_eq.le
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one Kn) hRdeg
    hr₀r₁ hr₀r₂ hr₁r₂ hG₀ hG₁ hG₂ hR₀ hR₁ hR₂
    hKsigma (by simpa [G] using hGsigma)
  have hcurrentHalfRho :
      (2 : ℝ)⁻¹ * iteratedDeriv 2 lower 0 = U₂.eval rho := by
    have heq : lower =ᶠ[nhds 0] fun t ↦ (U t).eval rho :=
      hcurrentEval.mono fun t ht ↦ ht.1
    rw [heq.iteratedDeriv_eq 2]
    exact (sixNodeAffineHalfSecondJet_eval hUaffine hUdiff rho).symm
  have hcurrentHalfSigma :
      (2 : ℝ)⁻¹ * iteratedDeriv 2 upper 0 = U₂.eval sigma := by
    have heq : upper =ᶠ[nhds 0] fun t ↦ (U t).eval sigma :=
      hcurrentEval.mono fun t ht ↦ ht.2
    rw [heq.iteratedDeriv_eq 2]
    exact (sixNodeAffineHalfSecondJet_eval hUaffine hUdiff sigma).symm
  constructor
  · simpa only [lower, G] using hcurrentHalfRho.trans hUevalRho
  · simpa only [upper, G] using hcurrentHalfSigma.trans hUevalSigma

end SixNodeCubicGcdSplitRootData

end

end ProofProject
