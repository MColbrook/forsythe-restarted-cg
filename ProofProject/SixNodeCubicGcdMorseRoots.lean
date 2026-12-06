module

public import ProofProject.SixNodeQuadraticGcdAllocationBranches

@[expose] public section


/-!
# Signed Morse roots at a cubic-gcd collision

At a fully self-dual six-node fixed sheet the fixed sextic has three
distinct double roots. A positive Morse coordinate at each double root
splits it into the two analytic branches `s_j = ±q`. This module gives
those six branches, their exact opposite-parameter symmetry, their first
jets, and the exact factorization of the nearby fixed sextic.

Unlike the proper quadratic-gcd construction, there are no simple roots to
continue: all three pairs use the same signed level parameter.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

set_option maxHeartbeats 2000000

/-- Six labelled analytic root germs through a cubic-gcd collision.  The
labels `(0,1)`, `(2,3)`, and `(4,5)` are the three opposite Morse pairs. -/
structure SixNodeCubicGcdSplitRootData
    (D : Polynomial ℝ) (C₀ r₀ r₁ r₂ : ℝ) where
  root : ℝ → Fin 6 → ℝ
  root_analyticAt : ∀ i, AnalyticAt ℝ (fun q ↦ root q i) 0
  root_zero : root 0 = ![r₀, r₀, r₁, r₁, r₂, r₂]
  tied_firstJets :
    deriv (fun q ↦ root q 0) 0 ≠ 0 ∧
      deriv (fun q ↦ root q 1) 0 =
        -deriv (fun q ↦ root q 0) 0 ∧
      deriv (fun q ↦ root q 2) 0 ≠ 0 ∧
      deriv (fun q ↦ root q 3) 0 =
        -deriv (fun q ↦ root q 2) 0 ∧
      deriv (fun q ↦ root q 4) 0 ≠ 0 ∧
      deriv (fun q ↦ root q 5) 0 =
        -deriv (fun q ↦ root q 4) 0
  tied_oppositeBranches : ∀ q,
    root (-q) 0 = root q 1 ∧
      root (-q) 2 = root q 3 ∧
      root (-q) 4 = root q 5
  eventually_injective_of_ne :
    ∀ᶠ q in nhds 0, q ≠ 0 → Function.Injective (root q)
  eventually_fixedProduct :
    ∀ᶠ q in nhds 0,
      D + C (C₀ - q ^ 2) = ∏ i : Fin 6, (X - C (root q i))

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

theorem root_tendsto
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (i : Fin 6) :
    Tendsto (fun q ↦ d.root q i) (nhds 0) (nhds (d.root 0 i)) :=
  (d.root_analyticAt i).continuousAt.tendsto

/-- The cubic selecting the positive signed Morse branch in every tied
pair. -/
def positiveCubic
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : Fin 3 → ℝ) : Polynomial ℝ :=
  (X - C (d.root (q 0) 0)) *
    (X - C (d.root (q 1) 2)) *
      (X - C (d.root (q 2) 4))

@[simp]
theorem positiveCubic_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    d.positiveCubic 0 =
      (X - C r₀) * (X - C r₁) * (X - C r₂) := by
  have hroot (i : Fin 6) :
      d.root 0 i = (![r₀, r₀, r₁, r₁, r₂, r₂] : Fin 6 → ℝ) i :=
    congrFun d.root_zero i
  simp [positiveCubic, hroot]

theorem positiveCubic_isMonicOfDegree
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : Fin 3 → ℝ) :
    (d.positiveCubic q).IsMonicOfDegree 3 := by
  simpa [positiveCubic] using
    ((isMonicOfDegree_X_sub_one (d.root (q 0) 0)).mul
      (isMonicOfDegree_X_sub_one (d.root (q 1) 2))).mul
        (isMonicOfDegree_X_sub_one (d.root (q 2) 4))

end SixNodeCubicGcdSplitRootData

/-- Three positive Morse coordinates produce all six signed roots of the
nearby fixed sextic at a cubic-gcd collision. -/
theorem exists_sixNodeCubicGcdSplitRootData
    {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}
    (hD : D.IsMonicOfDegree 6)
    (hbaseFactor :
      D + C C₀ =
        ((X - C r₀) * (X - C r₁) * (X - C r₂)) ^ 2)
    (hD₀ : D.eval r₀ = -C₀)
    (hD₁ : D.eval r₁ = -C₀)
    (hD₂ : D.eval r₂ = -C₀)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    {s₀ s₁ s₂ : ℝ → ℝ}
    (hs₀A : AnalyticAt ℝ s₀ r₀) (hs₀zero : s₀ r₀ = 0)
    (hs₀deriv : deriv s₀ r₀ ≠ 0)
    (hs₀sq : ∀ᶠ t in nhds r₀, D.eval t - D.eval r₀ = s₀ t ^ 2)
    (hs₁A : AnalyticAt ℝ s₁ r₁) (hs₁zero : s₁ r₁ = 0)
    (hs₁deriv : deriv s₁ r₁ ≠ 0)
    (hs₁sq : ∀ᶠ t in nhds r₁, D.eval t - D.eval r₁ = s₁ t ^ 2)
    (hs₂A : AnalyticAt ℝ s₂ r₂) (hs₂zero : s₂ r₂ = 0)
    (hs₂deriv : deriv s₂ r₂ ≠ 0)
    (hs₂sq : ∀ᶠ t in nhds r₂, D.eval t - D.eval r₂ = s₂ t ^ 2) :
    Nonempty (SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) := by
  obtain ⟨r₀p, hr₀pA, hr₀p0, hr₀pT, hr₀pRight⟩ :=
    exists_analyticLocalInverse_zeroBranch hs₀A hs₀zero hs₀deriv
  obtain ⟨r₁p, hr₁pA, hr₁p0, hr₁pT, hr₁pRight⟩ :=
    exists_analyticLocalInverse_zeroBranch hs₁A hs₁zero hs₁deriv
  obtain ⟨r₂p, hr₂pA, hr₂p0, hr₂pT, hr₂pRight⟩ :=
    exists_analyticLocalInverse_zeroBranch hs₂A hs₂zero hs₂deriv
  let r₀m : ℝ → ℝ := fun q ↦ r₀p (-q)
  let r₁m : ℝ → ℝ := fun q ↦ r₁p (-q)
  let r₂m : ℝ → ℝ := fun q ↦ r₂p (-q)
  let root : ℝ → Fin 6 → ℝ :=
    fun q ↦ ![r₀p q, r₀m q, r₁p q, r₁m q, r₂p q, r₂m q]
  have hnegA : AnalyticAt ℝ (fun q : ℝ ↦ -q) 0 := analyticAt_id.neg
  have hr₀mA : AnalyticAt ℝ r₀m 0 :=
    hr₀pA.comp_of_eq hnegA (by norm_num)
  have hr₁mA : AnalyticAt ℝ r₁m 0 :=
    hr₁pA.comp_of_eq hnegA (by norm_num)
  have hr₂mA : AnalyticAt ℝ r₂m 0 :=
    hr₂pA.comp_of_eq hnegA (by norm_num)
  have hr₀m0 : r₀m 0 = r₀ := by simp [r₀m, hr₀p0]
  have hr₁m0 : r₁m 0 = r₁ := by simp [r₁m, hr₁p0]
  have hr₂m0 : r₂m 0 = r₂ := by simp [r₂m, hr₂p0]
  have hr₀mT : Tendsto r₀m (nhds 0) (nhds r₀) := by
    simpa only [hr₀m0] using hr₀mA.continuousAt.tendsto
  have hr₁mT : Tendsto r₁m (nhds 0) (nhds r₁) := by
    simpa only [hr₁m0] using hr₁mA.continuousAt.tendsto
  have hr₂mT : Tendsto r₂m (nhds 0) (nhds r₂) := by
    simpa only [hr₂m0] using hr₂mA.continuousAt.tendsto
  have hnegT : Tendsto (fun q : ℝ ↦ -q) (nhds 0) (nhds 0) := by
    simpa using hnegA.continuousAt.tendsto
  have hr₀mRight : ∀ᶠ q in nhds 0, s₀ (r₀m q) = -q := by
    simpa only [r₀m] using hnegT.eventually hr₀pRight
  have hr₁mRight : ∀ᶠ q in nhds 0, s₁ (r₁m q) = -q := by
    simpa only [r₁m] using hnegT.eventually hr₁pRight
  have hr₂mRight : ∀ᶠ q in nhds 0, s₂ (r₂m q) = -q := by
    simpa only [r₂m] using hnegT.eventually hr₂pRight
  have hr₀pSq := hr₀pT.eventually hs₀sq
  have hr₀mSq := hr₀mT.eventually hs₀sq
  have hr₁pSq := hr₁pT.eventually hs₁sq
  have hr₁mSq := hr₁mT.eventually hs₁sq
  have hr₂pSq := hr₂pT.eventually hs₂sq
  have hr₂mSq := hr₂mT.eventually hs₂sq
  have hrootEvals : ∀ᶠ q in nhds 0,
      ∀ i : Fin 6, (D + C (C₀ - q ^ 2)).eval (root q i) = 0 := by
    filter_upwards [hr₀pRight, hr₀mRight, hr₁pRight, hr₁mRight,
      hr₂pRight, hr₂mRight, hr₀pSq, hr₀mSq, hr₁pSq,
      hr₁mSq, hr₂pSq, hr₂mSq] with
      q h0p h0m h1p h1m h2p h2m h0ps h0ms h1ps h1ms h2ps h2ms
    intro i
    fin_cases i
    · simp [root]
      have he : D.eval (r₀p q) = D.eval r₀ + s₀ (r₀p q) ^ 2 := by
        linarith
      rw [he, hD₀, h0p]
      ring
    · simp [root]
      have he : D.eval (r₀m q) = D.eval r₀ + s₀ (r₀m q) ^ 2 := by
        linarith
      rw [he, hD₀, h0m]
      ring
    · simp [root]
      have he : D.eval (r₁p q) = D.eval r₁ + s₁ (r₁p q) ^ 2 := by
        linarith
      rw [he, hD₁, h1p]
      ring
    · simp [root]
      have he : D.eval (r₁m q) = D.eval r₁ + s₁ (r₁m q) ^ 2 := by
        linarith
      rw [he, hD₁, h1m]
      ring
    · simp [root]
      have he : D.eval (r₂p q) = D.eval r₂ + s₂ (r₂p q) ^ 2 := by
        linarith
      rw [he, hD₂, h2p]
      ring
    · simp [root]
      have he : D.eval (r₂m q) = D.eval r₂ + s₂ (r₂m q) ^ 2 := by
        linarith
      rw [he, hD₂, h2m]
      ring
  have hr₀pm : ∀ᶠ q in nhds 0, q ≠ 0 → r₀p q ≠ r₀m q := by
    filter_upwards [hr₀pRight, hr₀mRight] with q hp hm hq heq
    have h := congrArg s₀ heq
    rw [hp, hm] at h
    exact hq (by linarith)
  have hr₁pm : ∀ᶠ q in nhds 0, q ≠ 0 → r₁p q ≠ r₁m q := by
    filter_upwards [hr₁pRight, hr₁mRight] with q hp hm hq heq
    have h := congrArg s₁ heq
    rw [hp, hm] at h
    exact hq (by linarith)
  have hr₂pm : ∀ᶠ q in nhds 0, q ≠ 0 → r₂p q ≠ r₂m q := by
    filter_upwards [hr₂pRight, hr₂mRight] with q hp hm hq heq
    have h := congrArg s₂ heq
    rw [hp, hm] at h
    exact hq (by linarith)
  have h02 := eventually_ne_of_tendsto_nhds_ne hr₀pT hr₁pT hr₀r₁
  have h03 := eventually_ne_of_tendsto_nhds_ne hr₀pT hr₁mT hr₀r₁
  have h12 := eventually_ne_of_tendsto_nhds_ne hr₀mT hr₁pT hr₀r₁
  have h13 := eventually_ne_of_tendsto_nhds_ne hr₀mT hr₁mT hr₀r₁
  have h04 := eventually_ne_of_tendsto_nhds_ne hr₀pT hr₂pT hr₀r₂
  have h05 := eventually_ne_of_tendsto_nhds_ne hr₀pT hr₂mT hr₀r₂
  have h14 := eventually_ne_of_tendsto_nhds_ne hr₀mT hr₂pT hr₀r₂
  have h15 := eventually_ne_of_tendsto_nhds_ne hr₀mT hr₂mT hr₀r₂
  have h24 := eventually_ne_of_tendsto_nhds_ne hr₁pT hr₂pT hr₁r₂
  have h25 := eventually_ne_of_tendsto_nhds_ne hr₁pT hr₂mT hr₁r₂
  have h34 := eventually_ne_of_tendsto_nhds_ne hr₁mT hr₂pT hr₁r₂
  have h35 := eventually_ne_of_tendsto_nhds_ne hr₁mT hr₂mT hr₁r₂
  have hinjective : ∀ᶠ q in nhds 0,
      q ≠ 0 → Function.Injective (root q) := by
    filter_upwards [hr₀pm, hr₁pm, hr₂pm, h02, h03, h12, h13,
      h04, h05, h14, h15, h24, h25, h34, h35] with
      q h01 h23 h45 h02q h03q h12q h13q h04q h05q h14q h15q h24q h25q
        h34q h35q
    intro hq i j hij
    fin_cases i <;> fin_cases j <;> simp_all [root]
  have hfixedProduct : ∀ᶠ q in nhds 0,
      D + C (C₀ - q ^ 2) = ∏ i : Fin 6, (X - C (root q i)) := by
    filter_upwards [hrootEvals, hinjective] with q heval hinj
    by_cases hq : q = 0
    · subst q
      calc
        D + C (C₀ - 0 ^ 2) = D + C C₀ := by norm_num
        _ = ((X - C r₀) * (X - C r₁) * (X - C r₂)) ^ 2 :=
          hbaseFactor
        _ = ∏ i : Fin 6, (X - C (root 0 i)) := by
          simp [root, r₀m, r₁m, r₂m, hr₀p0, hr₁p0, hr₂p0,
            Fin.prod_univ_succ]
          ring
    · have hconst : (C (C₀ - q ^ 2)).natDegree < 6 := by
        rw [natDegree_C]
        norm_num
      exact monicSextic_eq_prod_X_sub_C_of_injective_roots
        (hD.add_right hconst) (root q) (hinj hq) heval
  have hr₀pDerivNe : deriv r₀p 0 ≠ 0 := by
    have hcomp := HasDerivAt.scomp_of_eq (𝕜 := ℝ)
      (x := (0 : ℝ)) (y := r₀)
      hs₀A.differentiableAt.hasDerivAt
        hr₀pA.differentiableAt.hasDerivAt hr₀p0.symm
    have heq : (fun q : ℝ ↦ q) =ᶠ[nhds 0] (fun q ↦ s₀ (r₀p q)) := by
      filter_upwards [hr₀pRight] with q hq
      exact hq.symm
    have honeRaw := (hcomp.congr_of_eventuallyEq heq).unique
      (hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ)))
    have hone : deriv s₀ r₀ * deriv r₀p 0 = 1 := by
      simpa only [smul_eq_mul, mul_comm] using honeRaw
    exact fun hz ↦ by simp [hz] at hone
  have hr₁pDerivNe : deriv r₁p 0 ≠ 0 := by
    have hcomp := HasDerivAt.scomp_of_eq (𝕜 := ℝ)
      (x := (0 : ℝ)) (y := r₁)
      hs₁A.differentiableAt.hasDerivAt
        hr₁pA.differentiableAt.hasDerivAt hr₁p0.symm
    have heq : (fun q : ℝ ↦ q) =ᶠ[nhds 0] (fun q ↦ s₁ (r₁p q)) := by
      filter_upwards [hr₁pRight] with q hq
      exact hq.symm
    have honeRaw := (hcomp.congr_of_eventuallyEq heq).unique
      (hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ)))
    have hone : deriv s₁ r₁ * deriv r₁p 0 = 1 := by
      simpa only [smul_eq_mul, mul_comm] using honeRaw
    exact fun hz ↦ by simp [hz] at hone
  have hr₂pDerivNe : deriv r₂p 0 ≠ 0 := by
    have hcomp := HasDerivAt.scomp_of_eq (𝕜 := ℝ)
      (x := (0 : ℝ)) (y := r₂)
      hs₂A.differentiableAt.hasDerivAt
        hr₂pA.differentiableAt.hasDerivAt hr₂p0.symm
    have heq : (fun q : ℝ ↦ q) =ᶠ[nhds 0] (fun q ↦ s₂ (r₂p q)) := by
      filter_upwards [hr₂pRight] with q hq
      exact hq.symm
    have honeRaw := (hcomp.congr_of_eventuallyEq heq).unique
      (hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ)))
    have hone : deriv s₂ r₂ * deriv r₂p 0 = 1 := by
      simpa only [smul_eq_mul, mul_comm] using honeRaw
    exact fun hz ↦ by simp [hz] at hone
  have hr₀mDeriv : deriv r₀m 0 = -deriv r₀p 0 := by
    have hraw := HasDerivAt.scomp_of_eq (𝕜 := ℝ)
      (x := (0 : ℝ)) (y := (0 : ℝ))
      hr₀pA.differentiableAt.hasDerivAt
        (hasDerivAt_neg (𝕜 := ℝ) (0 : ℝ)) (by norm_num)
    have heq : (fun q : ℝ ↦ r₀p (-q)) =ᶠ[nhds 0]
        (r₀p ∘ fun q : ℝ ↦ -q) := Filter.Eventually.of_forall fun _ ↦ rfl
    simpa only [r₀m, neg_smul, one_smul] using
      (hraw.congr_of_eventuallyEq heq).deriv
  have hr₁mDeriv : deriv r₁m 0 = -deriv r₁p 0 := by
    have hraw := HasDerivAt.scomp_of_eq (𝕜 := ℝ)
      (x := (0 : ℝ)) (y := (0 : ℝ))
      hr₁pA.differentiableAt.hasDerivAt
        (hasDerivAt_neg (𝕜 := ℝ) (0 : ℝ)) (by norm_num)
    have heq : (fun q : ℝ ↦ r₁p (-q)) =ᶠ[nhds 0]
        (r₁p ∘ fun q : ℝ ↦ -q) := Filter.Eventually.of_forall fun _ ↦ rfl
    simpa only [r₁m, neg_smul, one_smul] using
      (hraw.congr_of_eventuallyEq heq).deriv
  have hr₂mDeriv : deriv r₂m 0 = -deriv r₂p 0 := by
    have hraw := HasDerivAt.scomp_of_eq (𝕜 := ℝ)
      (x := (0 : ℝ)) (y := (0 : ℝ))
      hr₂pA.differentiableAt.hasDerivAt
        (hasDerivAt_neg (𝕜 := ℝ) (0 : ℝ)) (by norm_num)
    have heq : (fun q : ℝ ↦ r₂p (-q)) =ᶠ[nhds 0]
        (r₂p ∘ fun q : ℝ ↦ -q) := Filter.Eventually.of_forall fun _ ↦ rfl
    simpa only [r₂m, neg_smul, one_smul] using
      (hraw.congr_of_eventuallyEq heq).deriv
  refine ⟨⟨root, ?_, ?_, ?_, ?_, hinjective, hfixedProduct⟩⟩
  · intro i
    fin_cases i
    · exact hr₀pA
    · exact hr₀mA
    · exact hr₁pA
    · exact hr₁mA
    · exact hr₂pA
    · exact hr₂mA
  · funext i
    fin_cases i <;> simp [root, r₀m, r₁m, r₂m, hr₀p0, hr₁p0, hr₂p0]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hr₀pDerivNe
    · exact hr₀mDeriv
    · exact hr₁pDerivNe
    · exact hr₁mDeriv
    · exact hr₂pDerivNe
    · exact hr₂mDeriv
  · intro q
    simp [root, r₀m, r₁m, r₂m]

/-! ## Construction from a positive self-dual fixed sheet -/

/-- A positive fully self-dual fixed sheet has three labelled double roots,
and the preceding signed Morse package may be chosen so that its positive
cubic at the origin is the canonical incoming cubic. -/
theorem exists_sixNodeCubicGcdSplitRootData_of_selfDualFixedSheet
    {lam base : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base)) :
    ∃ r₀ ∈ Set.Ioo (lam 0) (lam 1),
      ∃ r₁ ∈ Set.Ioo (lam 2) (lam 3),
        ∃ r₂ ∈ Set.Ioo (lam 4) (lam 5),
          ∃ split : SixNodeCubicGcdSplitRootData
              (sixNodeNodalPolynomial lam)
                (threeStepWeightEnergy lam base) r₀ r₁ r₂,
            split.positiveCubic 0 = sixNodeCanonicalCubic lam base := by
  obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, hPfactor⟩ :=
    monicCubic_factor_of_sixNodeFixedSheetCubicSigns hord
      (sixNodeCanonicalCubic_isMonicOfDegree lam base) hPsign
  let D := sixNodeNodalPolynomial lam
  let C₀ := threeStepWeightEnergy lam base
  have hC₀pos : 0 < C₀ := by
    simpa only [C₀] using henergy
  have hbaseFactor : D + C C₀ =
      ((X - C r₀) * (X - C r₁) * (X - C r₂)) ^ 2 := by
    calc
      D + C C₀ = sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
        simpa only [D, C₀] using hfixed.symm
      _ = sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam base := by rw [hself]
      _ = ((X - C r₀) * (X - C r₁) * (X - C r₂)) ^ 2 := by
        rw [hPfactor]
        ring
  have hD₀ : D.eval r₀ = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval r₀) hbaseFactor
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
      sub_self, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    linarith
  have hD₁ : D.eval r₁ = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval r₁) hbaseFactor
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
      sub_self, zero_mul, mul_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    linarith
  have hD₂ : D.eval r₂ = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval r₂) hbaseFactor
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
      sub_self, zero_mul, mul_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    linarith
  have hPr₀ : (sixNodeCanonicalCubic lam base).eval r₀ = 0 := by
    rw [hPfactor]
    simp
  have hPr₁ : (sixNodeCanonicalCubic lam base).eval r₁ = 0 := by
    rw [hPfactor]
    simp
  have hPr₂ : (sixNodeCanonicalCubic lam base).eval r₂ = 0 := by
    rw [hPfactor]
    simp
  have hQr₀ : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam base)).eval r₀ = 0 := by
    rw [hself]
    exact hPr₀
  have hQr₁ : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam base)).eval r₁ = 0 := by
    rw [hself]
    exact hPr₁
  have hQr₂ : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam base)).eval r₂ = 0 := by
    rw [hself]
    exact hPr₂
  obtain ⟨H₀, s₀, _hH₀factor, _hH₀pos, hs₀A, hs₀zero,
      hs₀strict, hs₀slope, hs₀sq⟩ :=
    exists_sixNode_commonRoot_positiveMorseCoordinate
      hfixed hC₀pos hPr₀ hQr₀
  obtain ⟨H₁, s₁, _hH₁factor, _hH₁pos, hs₁A, hs₁zero,
      hs₁strict, hs₁slope, hs₁sq⟩ :=
    exists_sixNode_commonRoot_positiveMorseCoordinate
      hfixed hC₀pos hPr₁ hQr₁
  obtain ⟨H₂, s₂, _hH₂factor, _hH₂pos, hs₂A, hs₂zero,
      hs₂strict, hs₂slope, hs₂sq⟩ :=
    exists_sixNode_commonRoot_positiveMorseCoordinate
      hfixed hC₀pos hPr₂ hQr₂
  have hs₀deriv : deriv s₀ r₀ ≠ 0 := by
    rw [hs₀strict.hasDerivAt.deriv]
    exact hs₀slope
  have hs₁deriv : deriv s₁ r₁ ≠ 0 := by
    rw [hs₁strict.hasDerivAt.deriv]
    exact hs₁slope
  have hs₂deriv : deriv s₂ r₂ ≠ 0 := by
    rw [hs₂strict.hasDerivAt.deriv]
    exact hs₂slope
  have hr₀r₁lt : r₀ < r₁ :=
    hr₀.2.trans (hord.2.1.trans hr₁.1)
  have hr₁r₂lt : r₁ < r₂ :=
    hr₁.2.trans (hord.2.2.2.1.trans hr₂.1)
  have hr₀r₁ : r₀ ≠ r₁ := ne_of_lt hr₀r₁lt
  have hr₁r₂ : r₁ ≠ r₂ := ne_of_lt hr₁r₂lt
  have hr₀r₂ : r₀ ≠ r₂ := ne_of_lt (hr₀r₁lt.trans hr₁r₂lt)
  obtain ⟨split⟩ := exists_sixNodeCubicGcdSplitRootData
    (sixNodeNodalPolynomial_isMonicOfDegree lam) hbaseFactor hD₀ hD₁ hD₂
      hr₀r₁ hr₀r₂ hr₁r₂ hs₀A hs₀zero hs₀deriv hs₀sq
        hs₁A hs₁zero hs₁deriv hs₁sq hs₂A hs₂zero hs₂deriv hs₂sq
  refine ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, split, ?_⟩
  rw [split.positiveCubic_zero, ← hPfactor]

/-- Positive-support wrapper for the energy self-dual split theorem. -/
theorem exists_sixNodeCubicGcdSplitRootData_of_positiveSelfDualFixedSheet
    {lam base : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbasePos : ∀ i, 0 < base i)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base)) :
    ∃ r₀ ∈ Set.Ioo (lam 0) (lam 1),
      ∃ r₁ ∈ Set.Ioo (lam 2) (lam 3),
        ∃ r₂ ∈ Set.Ioo (lam 4) (lam 5),
          ∃ split : SixNodeCubicGcdSplitRootData
              (sixNodeNodalPolynomial lam)
                (threeStepWeightEnergy lam base) r₀ r₁ r₂,
            split.positiveCubic 0 = sixNodeCanonicalCubic lam base := by
  exact exists_sixNodeCubicGcdSplitRootData_of_selfDualFixedSheet
    hord (sixNode_threeStepWeightEnergy_pos_of_positive
      hord.injective hbasePos) hfixed hself hPsign

end

end ProofProject
