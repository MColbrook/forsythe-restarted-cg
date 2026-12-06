module

public import ProofProject.RestartFourExactRescaledReturn
public import ProofProject.GeneralSquaredWeightAnalyticity

@[expose] public section


/-!
# An explicit affine restart-four weight chart

The selected eight-node weight simplex has dimension seven, so no local
inverse-function construction is needed.  The first fixed-sheet core weight
is affine in the recovery root and has nonzero slope.  We use it to recover
that root, use four further core coordinates as affine normal coordinates,
and use the last core weight to impose mass one.

This is the concrete chart used by the simplified counterexample proof.  It
removes the abstract `chartToWeight` / `weightToChart` gap left in
`RestartFourExactRescaledReturn`.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- Recover the fixed-sheet root from the first core weight. -/
def restartFourAffineChartRecovery
    (d : RestartFourAlgebraicData) (q : ℝ)
    (w : RestartFourWeight) : ℝ :=
  let xi := restartFourCoreRoot d q 0
  xi - w 0 * (restartFourDelta d q).derivative.eval xi /
    (restartFourQ q).eval xi

/-- Explicit seven-coordinate chart into the mass-one eight-weight
hyperplane.  The centre `b` is the three-component fixed-sheet coordinate
used by the weighted scaling. -/
def restartFourAffineChartToWeight
    (d : RestartFourAlgebraicData) (q : ℝ) (b : Fin 3 → ℝ)
    (c : RestartFourState) : RestartFourWeight :=
  let a := c 0
  ![restartFourWeightP d q a 0,
    restartFourWeightP d q a 1 + c 1,
    restartFourWeightP d q a 2 + (c 2 - b 0),
    restartFourWeightP d q a 3 + (c 3 - b 1),
    restartFourWeightP d q a 4 + (c 4 - b 2),
    restartFourWeightP d q a 5 - c 1 - (c 2 - b 0) -
      (c 3 - b 1) - (c 4 - b 2) - c 5 - c 6,
    c 5,
    c 6]

/-- Explicit inverse coordinates on the mass-one hyperplane. -/
def restartFourAffineWeightToChart
    (d : RestartFourAlgebraicData) (q : ℝ) (b : Fin 3 → ℝ)
    (w : RestartFourWeight) : RestartFourState :=
  let a := restartFourAffineChartRecovery d q w
  ![a,
    w 1 - restartFourWeightP d q a 1,
    b 0 + (w 2 - restartFourWeightP d q a 2),
    b 1 + (w 3 - restartFourWeightP d q a 3),
    b 2 + (w 4 - restartFourWeightP d q a 4),
    w 6,
    w 7]

theorem restartFourAffineChartRecovery_toWeight
    {d : RestartFourAlgebraicData} {q : ℝ} {b : Fin 3 → ℝ}
    (hQ : (restartFourQ q).eval (restartFourCoreRoot d q 0) ≠ 0)
    (hDelta : (restartFourDelta d q).derivative.eval
      (restartFourCoreRoot d q 0) ≠ 0)
    (c : RestartFourState) :
    restartFourAffineChartRecovery d q
        (restartFourAffineChartToWeight d q b c) = c 0 := by
  simp [restartFourAffineChartRecovery,
    restartFourAffineChartToWeight, restartFourWeightP]
  field_simp [hQ, hDelta]
  ring

theorem restartFourAffineWeightToChart_toWeight
    {d : RestartFourAlgebraicData} {q : ℝ} {b : Fin 3 → ℝ}
    (hQ : (restartFourQ q).eval (restartFourCoreRoot d q 0) ≠ 0)
    (hDelta : (restartFourDelta d q).derivative.eval
      (restartFourCoreRoot d q 0) ≠ 0)
    (c : RestartFourState) :
    restartFourAffineWeightToChart d q b
        (restartFourAffineChartToWeight d q b c) = c := by
  have ha := restartFourAffineChartRecovery_toWeight
    (d := d) (q := q) (b := b) hQ hDelta c
  funext i
  fin_cases i <;>
    simp only [restartFourAffineWeightToChart] <;>
    rw [ha] <;>
    simp [restartFourAffineChartToWeight] <;>
    ring

theorem restartFourAffineChartToWeight_recovery
    {d : RestartFourAlgebraicData} {q : ℝ}
    (hQ : (restartFourQ q).eval (restartFourCoreRoot d q 0) ≠ 0)
    (hDelta : (restartFourDelta d q).derivative.eval
      (restartFourCoreRoot d q 0) ≠ 0)
    (w : RestartFourWeight) :
    restartFourWeightP d q (restartFourAffineChartRecovery d q w) 0 =
      w 0 := by
  simp only [restartFourAffineChartRecovery, restartFourWeightP]
  field_simp [hQ, hDelta]
  ring

/-- The explicit chart is a right inverse on exactly the hyperplane on which
the squared-weight dynamics lives. -/
theorem restartFourAffineChartToWeight_weightToChart
    {d : RestartFourAlgebraicData} {q : ℝ} {b : Fin 3 → ℝ}
    (hQ : (restartFourQ q).eval (restartFourCoreRoot d q 0) ≠ 0)
    (hDelta : (restartFourDelta d q).derivative.eval
      (restartFourCoreRoot d q 0) ≠ 0)
    (hsumP : ∀ a : ℝ, ∑ i : Fin 6, restartFourWeightP d q a i = 1)
    {w : RestartFourWeight} (hw : ∑ i, w i = 1) :
    restartFourAffineChartToWeight d q b
        (restartFourAffineWeightToChart d q b w) = w := by
  let a := restartFourAffineChartRecovery d q w
  have hzero : restartFourWeightP d q a 0 = w 0 := by
    exact restartFourAffineChartToWeight_recovery hQ hDelta w
  have hbase := hsumP a
  simp [Fin.sum_univ_succ] at hbase
  have hw' := hw
  simp [Fin.sum_univ_succ] at hw'
  funext i
  fin_cases i <;>
    simp [restartFourAffineChartToWeight,
      restartFourAffineWeightToChart, a, hzero] <;>
    linarith [hbase, hw']

/-- Every chart point has mass one. -/
theorem restartFourAffineChartToWeight_sum
    {d : RestartFourAlgebraicData} {q : ℝ} {b : Fin 3 → ℝ}
    (hsumP : ∀ a : ℝ, ∑ i : Fin 6, restartFourWeightP d q a i = 1)
    (c : RestartFourState) :
    ∑ i, restartFourAffineChartToWeight d q b c i = 1 := by
  have hbase := hsumP (c 0)
  simp [Fin.sum_univ_succ] at hbase
  simp [restartFourAffineChartToWeight, Fin.sum_univ_succ]
  linarith

/-! ## Analyticity of the explicit chart and its exact return -/

theorem restartFourAffineChartToWeight_analyticAt
    (d : RestartFourAlgebraicData) (q : ℝ) (b : Fin 3 → ℝ)
    (c : RestartFourState) :
    AnalyticAt ℝ (restartFourAffineChartToWeight d q b) c := by
  have hadd {f g : RestartFourState → ℝ}
      (hf : AnalyticAt ℝ f c) (hg : AnalyticAt ℝ g c) :
      AnalyticAt ℝ (fun x ↦ f x + g x) c := by
    apply (hf.add hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hsub {f g : RestartFourState → ℝ}
      (hf : AnalyticAt ℝ f c) (hg : AnalyticAt ℝ g c) :
      AnalyticAt ℝ (fun x ↦ f x - g x) c := by
    apply (hf.sub hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hmul {f g : RestartFourState → ℝ}
      (hf : AnalyticAt ℝ f c) (hg : AnalyticAt ℝ g c) :
      AnalyticAt ℝ (fun x ↦ f x * g x) c := by
    apply (hf.mul hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hc (i : Fin 7) : AnalyticAt ℝ (fun x : RestartFourState ↦ x i) c :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt c
  have hp (i : Fin 6) : AnalyticAt ℝ
      (fun x : RestartFourState ↦ restartFourWeightP d q (x 0) i) c := by
    simp only [restartFourWeightP, div_eq_mul_inv]
    exact hmul (hmul (hsub analyticAt_const (hc 0)) analyticAt_const)
      analyticAt_const
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourAffineChartToWeight] using hp 0
  · simpa [restartFourAffineChartToWeight] using hadd (hp 1) (hc 1)
  · simpa [restartFourAffineChartToWeight] using
      hadd (hp 2) (hsub (hc 2) analyticAt_const)
  · simpa [restartFourAffineChartToWeight] using
      hadd (hp 3) (hsub (hc 3) analyticAt_const)
  · simpa [restartFourAffineChartToWeight] using
      hadd (hp 4) (hsub (hc 4) analyticAt_const)
  · simpa [restartFourAffineChartToWeight] using
      hsub (hsub (hsub
        (hsub (hsub (hsub (hp 5) (hc 1))
          (hsub (hc 2) analyticAt_const))
          (hsub (hc 3) analyticAt_const))
          (hsub (hc 4) analyticAt_const)) (hc 5)) (hc 6)
  · simpa [restartFourAffineChartToWeight] using hc 5
  · simpa [restartFourAffineChartToWeight] using hc 6

theorem restartFourAffineWeightToChart_analyticAt
    (d : RestartFourAlgebraicData) (q : ℝ) (b : Fin 3 → ℝ)
    (w : RestartFourWeight) :
    AnalyticAt ℝ (restartFourAffineWeightToChart d q b) w := by
  have hadd {f g : RestartFourWeight → ℝ}
      (hf : AnalyticAt ℝ f w) (hg : AnalyticAt ℝ g w) :
      AnalyticAt ℝ (fun x ↦ f x + g x) w := by
    apply (hf.add hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hsub {f g : RestartFourWeight → ℝ}
      (hf : AnalyticAt ℝ f w) (hg : AnalyticAt ℝ g w) :
      AnalyticAt ℝ (fun x ↦ f x - g x) w := by
    apply (hf.sub hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hmul {f g : RestartFourWeight → ℝ}
      (hf : AnalyticAt ℝ f w) (hg : AnalyticAt ℝ g w) :
      AnalyticAt ℝ (fun x ↦ f x * g x) w := by
    apply (hf.mul hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hw (i : Fin 8) : AnalyticAt ℝ (fun x : RestartFourWeight ↦ x i) w :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w
  have ha : AnalyticAt ℝ (restartFourAffineChartRecovery d q) w := by
    unfold restartFourAffineChartRecovery
    dsimp only
    simp only [div_eq_mul_inv]
    exact hsub analyticAt_const
      (hmul (hmul (hw 0) analyticAt_const) analyticAt_const)
  have hp (i : Fin 6) : AnalyticAt ℝ
      (fun x : RestartFourWeight ↦ restartFourWeightP d q
        (restartFourAffineChartRecovery d q x) i) w := by
    have hpScalar : AnalyticAt ℝ (fun a : ℝ ↦ restartFourWeightP d q a i)
        (restartFourAffineChartRecovery d q w) := by
      simp only [restartFourWeightP, div_eq_mul_inv]
      exact ((analyticAt_const.sub analyticAt_id).mul analyticAt_const).mul
        analyticAt_const
    exact hpScalar.comp ha
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourAffineWeightToChart] using ha
  · simpa [restartFourAffineWeightToChart] using hsub (hw 1) (hp 1)
  · simpa [restartFourAffineWeightToChart] using
      hadd analyticAt_const (hsub (hw 2) (hp 2))
  · simpa [restartFourAffineWeightToChart] using
      hadd analyticAt_const (hsub (hw 3) (hp 3))
  · simpa [restartFourAffineWeightToChart] using
      hadd analyticAt_const (hsub (hw 4) (hp 4))
  · simpa [restartFourAffineWeightToChart] using hw 6
  · simpa [restartFourAffineWeightToChart] using hw 7

/-- The canonical two-block return, conjugated by the explicit
affine chart, is analytic at every point whose two canonical phases are
regular and have nonzero normalization and energy. -/
theorem restartFourAffineExactChartReturn_analyticAt
    {d : RestartFourAlgebraicData} {q : ℝ} {b : Fin 3 → ℝ}
    {c : RestartFourState}
    (hdet : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourAffineChartToWeight d q b c)).det ≠ 0)
    (hzero : (canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q)
      (restartFourAffineChartToWeight d q b c)).eval 0 ≠ 0)
    (henergy : canonicalResidualEnergy 4
      (restartFourSelectedSpectrum d q)
      (restartFourAffineChartToWeight d q b c) ≠ 0)
    (hdetNext : (finiteMomentGram 4
      (restartFourSelectedSpectrum d q)
      (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (restartFourAffineChartToWeight d q b c))).det ≠ 0)
    (hzeroNext : (canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q)
      (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (restartFourAffineChartToWeight d q b c))).eval 0 ≠ 0)
    (henergyNext : canonicalResidualEnergy 4
      (restartFourSelectedSpectrum d q)
      (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (restartFourAffineChartToWeight d q b c)) ≠ 0) :
    AnalyticAt ℝ
      (fun x ↦ restartFourExactChartReturn d q
        (restartFourAffineChartToWeight d q b)
        (restartFourAffineWeightToChart d q b) x) c := by
  have hchart := restartFourAffineChartToWeight_analyticAt d q b c
  have hreturn := analyticAt_generalSquaredWeightReturn 4
    (restartFourSelectedSpectrum d q) hdet hzero henergy
      hdetNext hzeroNext henergyNext
  have hcomposed := hreturn.comp hchart
  have hinverse : AnalyticAt ℝ
      (restartFourAffineWeightToChart d q b)
      (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
          (restartFourAffineChartToWeight d q b c))) :=
    restartFourAffineWeightToChart_analyticAt d q b _
  have hfull := hinverse.comp
    (f := (fun v ↦ generalSquaredWeightMap 4
      (restartFourSelectedSpectrum d q)
        (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q) v)) ∘
      restartFourAffineChartToWeight d q b) hcomposed
  simpa [restartFourExactChartReturn,
    restartFourSelectedSquaredWeightReturn, Function.comp_def] using
      hfull

end

end ProofProject
