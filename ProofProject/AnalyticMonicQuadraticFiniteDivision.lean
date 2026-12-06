module

public import ProofProject.AnalyticMonicQuadraticScaledCompanion

@[expose] public section


/-!
# Convergent monic-quadratic division in four real coordinates

This file turns the scaled companion algebra into an analytic division
theorem.  The first three coordinates are passive and the fourth is the
distinguished variable.  The coefficient functions depend only on the
passive coordinates.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

set_option maxHeartbeats 1000000

/-- Drop the final coordinate of a four-vector. -/
def finFourBase (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![x 0, x 1, x 2]

/-- Append a distinguished final coordinate to a three-vector. -/
def finFourJoin (u : Fin 3 → ℝ) (b : ℝ) : Fin 4 → ℝ :=
  ![u 0, u 1, u 2, b]

@[simp]
theorem finFourBase_join (u : Fin 3 → ℝ) (b : ℝ) :
    finFourBase (finFourJoin u b) = u := by
  funext i
  fin_cases i <;> simp [finFourBase, finFourJoin]

@[simp]
theorem finFourJoin_base_last (x : Fin 4 → ℝ) :
    finFourJoin (finFourBase x) (x 3) = x := by
  funext i
  fin_cases i <;> simp [finFourJoin, finFourBase]

@[simp]
theorem finFourBase_zero : finFourBase (0 : Fin 4 → ℝ) = 0 := by
  funext i
  fin_cases i <;> simp [finFourBase]

@[simp]
theorem finFourJoin_zero :
    finFourJoin (0 : Fin 3 → ℝ) 0 = 0 := by
  funext i
  fin_cases i <;> simp [finFourJoin]

@[simp]
theorem finFourJoin_apply_last (u : Fin 3 → ℝ) (b : ℝ) :
    finFourJoin u b 3 = b := by
  simp [finFourJoin]

@[simp]
theorem finFourJoin_apply_castSucc
    (u : Fin 3 → ℝ) (b : ℝ) (i : Fin 3) :
    finFourJoin u b i.castSucc = u i := by
  fin_cases i <;> simp [finFourJoin]

/-- The companion input ignores the distinguished scalar coordinate. -/
theorem scaledCompanionEndInput_eq_join_base
    (x : Fin 4 → ℝ) (a beta lambda : ℝ) :
    scaledMonicQuadraticCompanionEndInput x a beta lambda =
      scaledMonicQuadraticCompanionEndInput
        (finFourJoin (finFourBase x) 0) a beta lambda := by
  funext i
  fin_cases i <;>
    simp [scaledMonicQuadraticCompanionEndInput,
      scaledMonicQuadraticCompanionInput, finFourBase, finFourJoin]

/-- The base companion-input curve tends to zero with its fixed scale. -/
theorem scaledCompanionEndInput_zero_tendsto :
    Tendsto
      (fun lambda : ℝ ↦
        scaledMonicQuadraticCompanionEndInput 0 0 0 lambda)
      (nhds 0) (nhds 0) := by
  have hc : ContinuousAt
      (fun lambda : ℝ ↦
        scaledMonicQuadraticCompanionEndInput 0 0 0 lambda) 0 := by
    unfold scaledMonicQuadraticCompanionEndInput
    rw [continuousAt_pi]
    intro i
    unfold scaledMonicQuadraticCompanionInput
    by_cases hi : i = 3
    · simp only [hi, if_true]
      apply (matrixEndEquiv 2).continuous.continuousAt.comp
      rw [show scaledMonicQuadraticCompanion 0 0 =
          (fun lambda : ℝ ↦ !![(0 : ℝ), 0; lambda, 0]) by
        funext lambda
        ext j k
        fin_cases j <;> fin_cases k <;>
          simp [scaledMonicQuadraticCompanion]]
      fun_prop (disch := aesop)
    · simp only [hi, if_false]
      exact continuousAt_const
  have hzero :
      scaledMonicQuadraticCompanionEndInput 0 0 0 0 = 0 := by
    funext i
    by_cases hi : i = 3
    · simp only [scaledMonicQuadraticCompanionEndInput,
        scaledMonicQuadraticCompanionInput, hi, if_true]
      rw [show scaledMonicQuadraticCompanion 0 0 0 = 0 by
        ext j k
        fin_cases j <;> fin_cases k <;>
          simp [scaledMonicQuadraticCompanion]]
      exact matrixEnd_zero
    · simp [scaledMonicQuadraticCompanionEndInput,
      scaledMonicQuadraticCompanionInput,
      hi, matrixEnd]
  simpa only [hzero] using hc.tendsto

/-- The base divided-difference input also tends to zero when both scales
are chosen equal and tend to zero. -/
theorem scaledDividedDifferenceEndInput_zero_tendsto :
    Tendsto
      (fun r : ℝ ↦
        scaledMonicQuadraticDividedDifferenceEndInput 0 0 0 r r)
      (nhds 0) (nhds 0) := by
  have hc : ContinuousAt
      (fun r : ℝ ↦
        scaledMonicQuadraticDividedDifferenceEndInput 0 0 0 r r) 0 := by
    unfold scaledMonicQuadraticDividedDifferenceEndInput
    rw [continuousAt_pi]
    intro i
    unfold scaledMonicQuadraticDividedDifferenceInput
    by_cases hi : i = 3
    · simp only [hi, if_true]
      apply (matrixEndEquiv 3).continuous.continuousAt.comp
      rw [show (fun r : ℝ ↦
          scaledMonicQuadraticDividedDifferenceMatrix 0 0
            ((0 : Fin 4 → ℝ) 3) r r) =
          (fun r : ℝ ↦
            !![(0 : ℝ), 0, r; 0, 0, 0; 0, r, 0]) by
        funext r
        ext j k
        fin_cases j <;> fin_cases k <;>
          simp [scaledMonicQuadraticDividedDifferenceMatrix]]
      fun_prop (disch := aesop)
    · simp only [hi, if_false]
      exact continuousAt_const
  have hzero :
      scaledMonicQuadraticDividedDifferenceEndInput 0 0 0 0 0 = 0 := by
    funext i
    by_cases hi : i = 3
    · simp only [scaledMonicQuadraticDividedDifferenceEndInput,
        scaledMonicQuadraticDividedDifferenceInput, hi, if_true,
        Pi.zero_apply]
      rw [show scaledMonicQuadraticDividedDifferenceMatrix 0 0 0 0 0 = 0 by
        ext j k
        fin_cases j <;> fin_cases k <;>
          simp [scaledMonicQuadraticDividedDifferenceMatrix]]
      exact matrixEnd_zero
    · simp [scaledMonicQuadraticDividedDifferenceEndInput,
      scaledMonicQuadraticDividedDifferenceInput,
      hi, matrixEnd]
  simpa only [hzero] using hc.tendsto

/-- A common nonzero scale at which both lifted matrix series converge at
their base inputs. -/
theorem exists_nonzero_scaledCompanion_inputs_mem_radius
    (p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ)
    (hp : 0 < p.radius) :
    ∃ r : ℝ, r ≠ 0 ∧
      scaledMonicQuadraticCompanionEndInput 0 0 0 r ∈
        Metric.eball 0 (freeLift (A := RealEnd 2) p).radius ∧
      scaledMonicQuadraticDividedDifferenceEndInput 0 0 0 r r ∈
        Metric.eball 0 (freeLift (A := RealEnd 3) p).radius := by
  have hr2 : 0 < (freeLift (A := RealEnd 2) p).radius :=
    freeLift_radius_pos (A := RealEnd 2) p hp
  have hr3 : 0 < (freeLift (A := RealEnd 3) p).radius :=
    freeLift_radius_pos (A := RealEnd 3) p hp
  have h2 : ∀ᶠ r : ℝ in nhds 0,
      scaledMonicQuadraticCompanionEndInput 0 0 0 r ∈
        Metric.eball 0 (freeLift (A := RealEnd 2) p).radius :=
    scaledCompanionEndInput_zero_tendsto.eventually
      (Metric.eball_mem_nhds 0 hr2)
  have h3 : ∀ᶠ r : ℝ in nhds 0,
      scaledMonicQuadraticDividedDifferenceEndInput 0 0 0 r r ∈
        Metric.eball 0 (freeLift (A := RealEnd 3) p).radius :=
    scaledDividedDifferenceEndInput_zero_tendsto.eventually
      (Metric.eball_mem_nhds 0 hr3)
  have hgood : ∀ᶠ r : ℝ in nhds 0,
      scaledMonicQuadraticCompanionEndInput 0 0 0 r ∈
          Metric.eball 0 (freeLift (A := RealEnd 2) p).radius ∧
        scaledMonicQuadraticDividedDifferenceEndInput 0 0 0 r r ∈
          Metric.eball 0 (freeLift (A := RealEnd 3) p).radius :=
    h2.and h3
  have hgoodSet : {r : ℝ |
      scaledMonicQuadraticCompanionEndInput 0 0 0 r ∈
          Metric.eball 0 (freeLift (A := RealEnd 2) p).radius ∧
        scaledMonicQuadraticDividedDifferenceEndInput 0 0 0 r r ∈
          Metric.eball 0 (freeLift (A := RealEnd 3) p).radius} ∈ nhds 0 :=
    hgood
  rw [Metric.mem_nhds_iff] at hgoodSet
  obtain ⟨epsilon, hepsilon, hball⟩ := hgoodSet
  let r : ℝ := epsilon / 2
  have hrpos : 0 < r := by
    dsimp only [r]
    linarith
  have hrball : r ∈ Metric.ball (0 : ℝ) epsilon := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp only [r]
    rw [sub_zero, abs_of_pos hrpos]
    change epsilon / 2 < epsilon
    linarith
  exact ⟨r, hrpos.ne', hball hrball⟩

theorem analyticAt_finFourBase (x : Fin 4 → ℝ) :
    AnalyticAt ℝ finFourBase x := by
  unfold finFourBase
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · change AnalyticAt ℝ (fun y : Fin 4 → ℝ ↦ y 0) x
    exact (ContinuousLinearMap.proj (R := ℝ) 0).analyticAt x
  · change AnalyticAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x
    exact (ContinuousLinearMap.proj (R := ℝ) 1).analyticAt x
  · change AnalyticAt ℝ (fun y : Fin 4 → ℝ ↦ y 2) x
    exact (ContinuousLinearMap.proj (R := ℝ) 2).analyticAt x

theorem analyticAt_finFourJoin_const (b : ℝ) (u : Fin 3 → ℝ) :
    AnalyticAt ℝ (fun v : Fin 3 → ℝ ↦ finFourJoin v b) u := by
  unfold finFourJoin
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · change AnalyticAt ℝ (fun v : Fin 3 → ℝ ↦ v 0) u
    exact (ContinuousLinearMap.proj (R := ℝ) 0).analyticAt u
  · change AnalyticAt ℝ (fun v : Fin 3 → ℝ ↦ v 1) u
    exact (ContinuousLinearMap.proj (R := ℝ) 1).analyticAt u
  · change AnalyticAt ℝ (fun v : Fin 3 → ℝ ↦ v 2) u
    exact (ContinuousLinearMap.proj (R := ℝ) 2).analyticAt u
  · exact analyticAt_const

theorem matrixEnd_scaledMonicQuadraticCompanion
    (a beta lambda : ℝ) :
    matrixEnd (scaledMonicQuadraticCompanion a beta lambda) =
      (-beta / lambda) • matrixEnd (!![(0 : ℝ), 1; 0, 0]) +
      lambda • matrixEnd (!![(0 : ℝ), 0; 1, 0]) +
      a • matrixEnd (!![(0 : ℝ), 0; 0, 1]) := by
  ext v i
  fin_cases i <;>
    simp [matrixEnd, scaledMonicQuadraticCompanion,
      Matrix.mulVec, Fin.sum_univ_two] <;> ring

theorem matrixEnd_scaledMonicQuadraticDividedDifferenceMatrix
    (a beta b delta lambda : ℝ) :
    matrixEnd
        (scaledMonicQuadraticDividedDifferenceMatrix
          a beta b delta lambda) =
      b • matrixEnd (!![(1 : ℝ), 0, 0; 0, 0, 0; 0, 0, 0]) +
      delta • matrixEnd (!![(0 : ℝ), 0, 1; 0, 0, 0; 0, 0, 0]) +
      (-beta / lambda) •
        matrixEnd (!![(0 : ℝ), 0, 0; 0, 0, 1; 0, 0, 0]) +
      lambda • matrixEnd (!![(0 : ℝ), 0, 0; 0, 0, 0; 0, 1, 0]) +
      a • matrixEnd (!![(0 : ℝ), 0, 0; 0, 0, 0; 0, 0, 1]) := by
  ext v i
  fin_cases i <;>
    simp [matrixEnd, scaledMonicQuadraticDividedDifferenceMatrix,
      Matrix.mulVec, Fin.sum_univ_three] <;> ring

/-- General analytic substitution into the scaled companion input. -/
theorem analyticAt_scaledCompanionEndInput_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xmap : E → (Fin 4 → ℝ)} {a beta : E → ℝ} {z : E}
    (hx : AnalyticAt ℝ xmap z)
    (ha : AnalyticAt ℝ a z) (hbeta : AnalyticAt ℝ beta z)
    (lambda : ℝ) :
    AnalyticAt ℝ
      (fun y ↦ scaledMonicQuadraticCompanionEndInput
        (xmap y) (a y) (beta y) lambda) z := by
  apply AnalyticAt.pi
  intro i
  unfold scaledMonicQuadraticCompanionEndInput
  unfold scaledMonicQuadraticCompanionInput
  by_cases hi : i = 3
  · simp only [hi, if_true]
    simp_rw [matrixEnd_scaledMonicQuadraticCompanion]
    have hE01 : AnalyticAt ℝ
        (fun _ : E ↦ matrixEnd (!![(0 : ℝ), 1; 0, 0])) z :=
      analyticAt_const
    have hE10 : AnalyticAt ℝ
        (fun _ : E ↦ matrixEnd (!![(0 : ℝ), 0; 1, 0])) z :=
      analyticAt_const
    have hE11 : AnalyticAt ℝ
        (fun _ : E ↦ matrixEnd (!![(0 : ℝ), 0; 0, 1])) z :=
      analyticAt_const
    have hlambda : AnalyticAt ℝ (fun _ : E ↦ lambda) z :=
      analyticAt_const
    exact ((hbeta.neg.div_const.smul hE01).add
      (hlambda.smul hE10)).add (ha.smul hE11)
  · simp only [hi, if_false]
    simp_rw [matrixEnd_smul, matrixEnd_one]
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    have hp : AnalyticAt ℝ (fun x : Fin 4 → ℝ ↦ proj x) (xmap z) :=
      proj.analyticAt _
    have hc : AnalyticAt ℝ (fun y ↦ xmap y i) z := by
      simpa only [proj, Function.comp_def,
        ContinuousLinearMap.proj_apply] using
        AnalyticAt.comp (f := xmap) hp hx
    have hOne : AnalyticAt ℝ (fun _ : E ↦ (1 : RealEnd 2)) z :=
      analyticAt_const
    exact hc.smul hOne

/-- General analytic substitution into the divided-difference input. -/
theorem analyticAt_scaledDividedDifferenceEndInput_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xmap : E → (Fin 4 → ℝ)} {a beta : E → ℝ} {z : E}
    (hx : AnalyticAt ℝ xmap z)
    (ha : AnalyticAt ℝ a z) (hbeta : AnalyticAt ℝ beta z)
    (delta lambda : ℝ) :
    AnalyticAt ℝ
      (fun y ↦ scaledMonicQuadraticDividedDifferenceEndInput
        (xmap y) (a y) (beta y) delta lambda) z := by
  apply AnalyticAt.pi
  intro i
  unfold scaledMonicQuadraticDividedDifferenceEndInput
  unfold scaledMonicQuadraticDividedDifferenceInput
  by_cases hi : i = 3
  · simp only [hi, if_true]
    simp_rw [matrixEnd_scaledMonicQuadraticDividedDifferenceMatrix]
    let proj3 : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)
    have hp3 : AnalyticAt ℝ (fun x : Fin 4 → ℝ ↦ proj3 x) (xmap z) :=
      proj3.analyticAt _
    have hb : AnalyticAt ℝ (fun y ↦ xmap y 3) z := by
      simpa only [proj3, Function.comp_def,
        ContinuousLinearMap.proj_apply] using
        AnalyticAt.comp (f := xmap) hp3 hx
    have hE00 : AnalyticAt ℝ
        (fun _ : E ↦
          matrixEnd (!![(1 : ℝ), 0, 0; 0, 0, 0; 0, 0, 0])) z :=
      analyticAt_const
    have hE02 : AnalyticAt ℝ
        (fun _ : E ↦
          matrixEnd (!![(0 : ℝ), 0, 1; 0, 0, 0; 0, 0, 0])) z :=
      analyticAt_const
    have hE12 : AnalyticAt ℝ
        (fun _ : E ↦
          matrixEnd (!![(0 : ℝ), 0, 0; 0, 0, 1; 0, 0, 0])) z :=
      analyticAt_const
    have hE21 : AnalyticAt ℝ
        (fun _ : E ↦
          matrixEnd (!![(0 : ℝ), 0, 0; 0, 0, 0; 0, 1, 0])) z :=
      analyticAt_const
    have hE22 : AnalyticAt ℝ
        (fun _ : E ↦
          matrixEnd (!![(0 : ℝ), 0, 0; 0, 0, 0; 0, 0, 1])) z :=
      analyticAt_const
    have hdelta : AnalyticAt ℝ (fun _ : E ↦ delta) z :=
      analyticAt_const
    have hlambda : AnalyticAt ℝ (fun _ : E ↦ lambda) z :=
      analyticAt_const
    exact ((((hb.smul hE00).add (hdelta.smul hE02)).add
      (hbeta.neg.div_const.smul hE12)).add
      (hlambda.smul hE21)).add (ha.smul hE22)
  · simp only [hi, if_false]
    simp_rw [matrixEnd_smul, matrixEnd_one]
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    have hp : AnalyticAt ℝ (fun x : Fin 4 → ℝ ↦ proj x) (xmap z) :=
      proj.analyticAt _
    have hc : AnalyticAt ℝ (fun y ↦ xmap y i) z := by
      simpa only [proj, Function.comp_def,
        ContinuousLinearMap.proj_apply] using
        AnalyticAt.comp (f := xmap) hp hx
    have hOne : AnalyticAt ℝ (fun _ : E ↦ (1 : RealEnd 3)) z :=
      analyticAt_const
    exact hc.smul hOne

/-- Analyticity of the companion input after substituting analytic passive
coefficient functions. -/
theorem analyticAt_scaledCompanionEndInput
    {a beta : (Fin 3 → ℝ) → ℝ}
    (ha : AnalyticAt ℝ a 0) (hbeta : AnalyticAt ℝ beta 0)
    (lambda : ℝ) :
    AnalyticAt ℝ
      (fun u : Fin 3 → ℝ ↦
        scaledMonicQuadraticCompanionEndInput
          (finFourJoin u 0) (a u) (beta u) lambda) 0 := by
  apply AnalyticAt.pi
  intro i
  unfold scaledMonicQuadraticCompanionEndInput
  unfold scaledMonicQuadraticCompanionInput
  by_cases hi : i = 3
  · simp only [hi, if_true]
    simp_rw [matrixEnd_scaledMonicQuadraticCompanion]
    have hE01 : AnalyticAt ℝ
        (fun _ : Fin 3 → ℝ ↦
          matrixEnd (!![(0 : ℝ), 1; 0, 0])) 0 := analyticAt_const
    have hE10 : AnalyticAt ℝ
        (fun _ : Fin 3 → ℝ ↦
          matrixEnd (!![(0 : ℝ), 0; 1, 0])) 0 := analyticAt_const
    have hE11 : AnalyticAt ℝ
        (fun _ : Fin 3 → ℝ ↦
          matrixEnd (!![(0 : ℝ), 0; 0, 1])) 0 := analyticAt_const
    have hlambda : AnalyticAt ℝ
        (fun _ : Fin 3 → ℝ ↦ lambda) 0 := analyticAt_const
    exact ((hbeta.neg.div_const.smul hE01).add
      (hlambda.smul hE10)).add (ha.smul hE11)
  · simp only [hi, if_false]
    simp_rw [matrixEnd_smul, matrixEnd_one]
    have hc' : AnalyticAt ℝ
        (fun u : Fin 3 → ℝ ↦ finFourJoin u 0 i) 0 := by
      fin_cases i
      · change AnalyticAt ℝ (fun u : Fin 3 → ℝ ↦ u 0) 0
        exact (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).analyticAt
            (0 : Fin 3 → ℝ)
      · change AnalyticAt ℝ (fun u : Fin 3 → ℝ ↦ u 1) 0
        exact (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)).analyticAt
            (0 : Fin 3 → ℝ)
      · change AnalyticAt ℝ (fun u : Fin 3 → ℝ ↦ u 2) 0
        exact (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).analyticAt
            (0 : Fin 3 → ℝ)
      · simp at hi
    exact hc'.smul analyticAt_const

/-- Analyticity of the divided-difference input with analytic passive
coefficient functions. -/
theorem analyticAt_scaledDividedDifferenceEndInput
    {a beta : (Fin 3 → ℝ) → ℝ}
    (ha : AnalyticAt ℝ a 0) (hbeta : AnalyticAt ℝ beta 0)
    (delta lambda : ℝ) :
    AnalyticAt ℝ
      (fun x : Fin 4 → ℝ ↦
        scaledMonicQuadraticDividedDifferenceEndInput
          x (a (finFourBase x)) (beta (finFourBase x))
          delta lambda) 0 := by
  have hab : AnalyticAt ℝ (fun x : Fin 4 → ℝ ↦ a (finFourBase x)) 0 :=
    by
      have ha' : AnalyticAt ℝ a (finFourBase (0 : Fin 4 → ℝ)) := by
        simpa using ha
      simpa only [Function.comp_def] using
        ha'.comp (analyticAt_finFourBase 0)
  have hbetab :
      AnalyticAt ℝ (fun x : Fin 4 → ℝ ↦ beta (finFourBase x)) 0 :=
    by
      have hbeta' :
          AnalyticAt ℝ beta (finFourBase (0 : Fin 4 → ℝ)) := by
        simpa using hbeta
      simpa only [Function.comp_def] using
        hbeta'.comp (analyticAt_finFourBase 0)
  apply AnalyticAt.pi
  intro i
  unfold scaledMonicQuadraticDividedDifferenceEndInput
  unfold scaledMonicQuadraticDividedDifferenceInput
  by_cases hi : i = 3
  · simp only [hi, if_true]
    simp_rw [matrixEnd_scaledMonicQuadraticDividedDifferenceMatrix]
    have hb : AnalyticAt ℝ (fun x : Fin 4 → ℝ ↦ x 3) 0 := by
      exact (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)).analyticAt
          (0 : Fin 4 → ℝ)
    have hE00 : AnalyticAt ℝ
        (fun _ : Fin 4 → ℝ ↦
          matrixEnd (!![(1 : ℝ), 0, 0; 0, 0, 0; 0, 0, 0])) 0 :=
      analyticAt_const
    have hE02 : AnalyticAt ℝ
        (fun _ : Fin 4 → ℝ ↦
          matrixEnd (!![(0 : ℝ), 0, 1; 0, 0, 0; 0, 0, 0])) 0 :=
      analyticAt_const
    have hE12 : AnalyticAt ℝ
        (fun _ : Fin 4 → ℝ ↦
          matrixEnd (!![(0 : ℝ), 0, 0; 0, 0, 1; 0, 0, 0])) 0 :=
      analyticAt_const
    have hE21 : AnalyticAt ℝ
        (fun _ : Fin 4 → ℝ ↦
          matrixEnd (!![(0 : ℝ), 0, 0; 0, 0, 0; 0, 1, 0])) 0 :=
      analyticAt_const
    have hE22 : AnalyticAt ℝ
        (fun _ : Fin 4 → ℝ ↦
          matrixEnd (!![(0 : ℝ), 0, 0; 0, 0, 0; 0, 0, 1])) 0 :=
      analyticAt_const
    have hdelta : AnalyticAt ℝ
        (fun _ : Fin 4 → ℝ ↦ delta) 0 := analyticAt_const
    have hlambda : AnalyticAt ℝ
        (fun _ : Fin 4 → ℝ ↦ lambda) 0 := analyticAt_const
    exact ((((hb.smul hE00).add (hdelta.smul hE02)).add
      (hbetab.neg.div_const.smul hE12)).add
      (hlambda.smul hE21)).add (hab.smul hE22)
  · simp only [hi, if_false]
    simp_rw [matrixEnd_smul, matrixEnd_one]
    have hc : AnalyticAt ℝ (fun x : Fin 4 → ℝ ↦ x i) 0 := by
      exact (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 ↦ ℝ) i).analyticAt (0 : Fin 4 → ℝ)
    have hOne : AnalyticAt ℝ
        (fun _ : Fin 4 → ℝ ↦ (1 : RealEnd 3)) 0 := analyticAt_const
    exact hc.smul hOne

theorem scaledCompanionEndInput_coeff_zero
    {a beta : (Fin 3 → ℝ) → ℝ}
    (ha0 : a 0 = 0) (hbeta0 : beta 0 = 0) (lambda : ℝ) :
    scaledMonicQuadraticCompanionEndInput
        (finFourJoin 0 0) (a 0) (beta 0) lambda =
      scaledMonicQuadraticCompanionEndInput 0 0 0 lambda := by
  rw [ha0, hbeta0, finFourJoin_zero]

theorem scaledDividedDifferenceEndInput_coeff_zero
    {a beta : (Fin 3 → ℝ) → ℝ}
    (ha0 : a 0 = 0) (hbeta0 : beta 0 = 0)
    (delta lambda : ℝ) :
    scaledMonicQuadraticDividedDifferenceEndInput
        0 (a (finFourBase 0)) (beta (finFourBase 0)) delta lambda =
      scaledMonicQuadraticDividedDifferenceEndInput
        0 0 0 delta lambda := by
  rw [finFourBase_zero, ha0, hbeta0]

/-- Read one standard-matrix entry directly from a continuous
endomorphism. -/
def endEntryCLM {n : ℕ} (i j : Fin n) : RealEnd n →L[ℝ] ℝ :=
  (matrixEntryCLM i j).comp
    (matrixEndEquiv n).symm.toContinuousLinearMap

@[simp]
theorem endEntryCLM_apply {n : ℕ} (i j : Fin n) (T : RealEnd n) :
    endEntryCLM i j T = endMatrix T i j := by
  rfl

/-- Parametric analytic division by a monic quadratic whose two
coefficients depend on the three passive coordinates. -/
theorem exists_analyticAt_finFour_monicQuadratic_division
    {f : (Fin 4 → ℝ) → ℝ}
    {a beta : (Fin 3 → ℝ) → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (ha : AnalyticAt ℝ a 0) (hbeta : AnalyticAt ℝ beta 0)
    (ha0 : a 0 = 0) (hbeta0 : beta 0 = 0) :
    ∃ (q : (Fin 4 → ℝ) → ℝ)
      (r0 r1 : (Fin 3 → ℝ) → ℝ),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ r0 0 ∧
        AnalyticAt ℝ r1 0 ∧
        ∀ᶠ x in nhds (0 : Fin 4 → ℝ),
          f x = (x 3 ^ 2 - a (finFourBase x) * x 3 +
              beta (finFourBase x)) * q x +
            r0 (finFourBase x) + x 3 * r1 (finFourBase x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨r, hr, hbase2, hbase3⟩ :=
    exists_nonzero_scaledCompanion_inputs_mem_radius p hp.radius_pos
  let C : (Fin 3 → ℝ) → (Fin 4 → RealEnd 2) :=
    fun u ↦ scaledMonicQuadraticCompanionEndInput
      (finFourJoin u 0) (a u) (beta u) r
  let D : (Fin 4 → ℝ) → (Fin 4 → RealEnd 3) :=
    fun x ↦ scaledMonicQuadraticDividedDifferenceEndInput
      x (a (finFourBase x)) (beta (finFourBase x)) r r
  let q : (Fin 4 → ℝ) → ℝ :=
    fun x ↦ endEntryCLM 0 1
      ((freeLift (A := RealEnd 3) p).sum (D x)) / (r * r)
  let r0 : (Fin 3 → ℝ) → ℝ :=
    fun u ↦ endEntryCLM 0 0
      ((freeLift (A := RealEnd 2) p).sum (C u))
  let r1 : (Fin 3 → ℝ) → ℝ :=
    fun u ↦ endEntryCLM 1 0
      ((freeLift (A := RealEnd 2) p).sum (C u)) / r
  have hC : AnalyticAt ℝ C 0 := by
    simpa only [C] using analyticAt_scaledCompanionEndInput ha hbeta r
  have hD : AnalyticAt ℝ D 0 := by
    simpa only [D] using
      analyticAt_scaledDividedDifferenceEndInput ha hbeta r r
  have hC0 : C 0 =
      scaledMonicQuadraticCompanionEndInput 0 0 0 r := by
    simpa only [C] using
      scaledCompanionEndInput_coeff_zero ha0 hbeta0 r
  have hD0 : D 0 =
      scaledMonicQuadraticDividedDifferenceEndInput 0 0 0 r r := by
    simpa only [D] using
      scaledDividedDifferenceEndInput_coeff_zero ha0 hbeta0 r r
  have hfree2 := (freeLift (A := RealEnd 2) p).hasFPowerSeriesOnBall
    (freeLift_radius_pos (A := RealEnd 2) p hp.radius_pos)
  have hfree3 := (freeLift (A := RealEnd 3) p).hasFPowerSeriesOnBall
    (freeLift_radius_pos (A := RealEnd 3) p hp.radius_pos)
  have houter2 : AnalyticAt ℝ
      (freeLift (A := RealEnd 2) p).sum (C 0) := by
    apply hfree2.analyticAt_of_mem
    rw [hC0]
    exact hbase2
  have houter3 : AnalyticAt ℝ
      (freeLift (A := RealEnd 3) p).sum (D 0) := by
    apply hfree3.analyticAt_of_mem
    rw [hD0]
    exact hbase3
  have hsumC : AnalyticAt ℝ
      (fun u ↦ (freeLift (A := RealEnd 2) p).sum (C u)) 0 := by
    simpa only [Function.comp_def] using houter2.comp hC
  have hsumD : AnalyticAt ℝ
      (fun x ↦ (freeLift (A := RealEnd 3) p).sum (D x)) 0 := by
    simpa only [Function.comp_def] using houter3.comp hD
  have hq : AnalyticAt ℝ q 0 := by
    have he : AnalyticAt ℝ
        (fun x ↦ endEntryCLM 0 1
          ((freeLift (A := RealEnd 3) p).sum (D x))) 0 := by
      have ho := (endEntryCLM (n := 3) 0 1).analyticAt
        ((freeLift (A := RealEnd 3) p).sum (D 0))
      simpa only [Function.comp_def] using
        AnalyticAt.comp
          (f := fun x ↦ (freeLift (A := RealEnd 3) p).sum (D x))
          ho hsumD
    simpa only [q] using he.div_const
  have hr0 : AnalyticAt ℝ r0 0 := by
    have ho := (endEntryCLM (n := 2) 0 0).analyticAt
      ((freeLift (A := RealEnd 2) p).sum (C 0))
    simpa only [r0, Function.comp_def] using
      AnalyticAt.comp
        (f := fun u ↦ (freeLift (A := RealEnd 2) p).sum (C u))
        ho hsumC
  have hr1 : AnalyticAt ℝ r1 0 := by
    have he : AnalyticAt ℝ
        (fun u ↦ endEntryCLM 1 0
          ((freeLift (A := RealEnd 2) p).sum (C u))) 0 := by
      have ho := (endEntryCLM (n := 2) 1 0).analyticAt
        ((freeLift (A := RealEnd 2) p).sum (C 0))
      simpa only [Function.comp_def] using
        AnalyticAt.comp
          (f := fun u ↦ (freeLift (A := RealEnd 2) p).sum (C u))
          ho hsumC
    simpa only [r1] using he.div_const
  refine ⟨q, r0, r1, hq, hr0, hr1, ?_⟩
  have hs : ∀ᶠ x : Fin 4 → ℝ in nhds 0,
      HasSum (fun n ↦ p n (fun _ ↦ x)) (f x) := by
    simpa only [zero_add] using hp.eventually_hasSum
  have hCmemU : ∀ᶠ u : Fin 3 → ℝ in nhds 0,
      C u ∈ Metric.eball 0
        (freeLift (A := RealEnd 2) p).radius := by
    have hopen : IsOpen (Metric.eball
        (0 : Fin 4 → RealEnd 2)
        (freeLift (A := RealEnd 2) p).radius) :=
      Metric.isOpen_eball
    have hmem : C 0 ∈ Metric.eball 0
        (freeLift (A := RealEnd 2) p).radius := by
      rw [hC0]
      exact hbase2
    exact hC.continuousAt.tendsto.eventually (hopen.mem_nhds hmem)
  have hbaseTendsto : Tendsto finFourBase
      (nhds (0 : Fin 4 → ℝ)) (nhds (0 : Fin 3 → ℝ)) := by
    simpa using (analyticAt_finFourBase 0).continuousAt.tendsto
  have hCmem := hbaseTendsto.eventually hCmemU
  have hDmem : ∀ᶠ x : Fin 4 → ℝ in nhds 0,
      D x ∈ Metric.eball 0
        (freeLift (A := RealEnd 3) p).radius := by
    have hopen : IsOpen (Metric.eball
        (0 : Fin 4 → RealEnd 3)
        (freeLift (A := RealEnd 3) p).radius) :=
      Metric.isOpen_eball
    have hmem : D 0 ∈ Metric.eball 0
        (freeLift (A := RealEnd 3) p).radius := by
      rw [hD0]
      exact hbase3
    exact hD.continuousAt.tendsto.eventually (hopen.mem_nhds hmem)
  filter_upwards [hs, hCmem, hDmem] with x hsx hcx hdx
  have hcompActual :
      scaledMonicQuadraticCompanionEndInput
          x (a (finFourBase x)) (beta (finFourBase x)) r ∈
        Metric.eball 0 (freeLift (A := RealEnd 2) p).radius := by
    rw [scaledCompanionEndInput_eq_join_base]
    exact hcx
  have hrel :=
    isScaledMonicQuadraticDividedDifference_freeLift_sum
      (p := p) x (a (finFourBase x)) (beta (finFourBase x))
        r r hr hsx hcompActual hdx
  have hidentity := hrel.division_identity hr hr
  rw [scaledCompanionEndInput_eq_join_base] at hidentity
  simpa only [q, r0, r1, C, D, endEntryCLM_apply] using hidentity

end

end ProofProject
