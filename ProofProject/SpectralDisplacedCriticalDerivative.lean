module

public import ProofProject.SpectralDisplacedCriticalGerm

@[expose] public section


/-!
# Derivative of the displaced critical germ

The three critical equations have the column-scaled Jacobian encoded by the
raw coefficients. This calculation is independent of the freely
chosen quadratic `U²` coefficients.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators

set_option maxHeartbeats 5000000

namespace SpectralRawLeadingData

/-- Differentiation of the actual tangent contraction commutes with the
fixed factor-coordinate functional. -/
theorem rateSum_hasDerivAt_dLinear_mul_qLinear {r : ℕ}
    (data : SpectralRawLeadingData r) (q : ℝ) (h : Fin 2)
    (htangent : ∀ g : Fin 2, ∀ j : Fin (r - 1),
      DifferentiableAt ℝ (fun a ↦ data.germ.tangent q a g j)
        (data.germ.recovery q)) :
    HasDerivAt (fun t ↦ ∑ g : Fin 2, data.germ.amplitude q g *
      scalarHopfDApply data.restart_ge_two data.germ.coreRoot
        data.germ.externalRoot data.C0 q h
        (data.germ.tangent q (data.germ.recovery q + t) g))
      (∑ j : Fin (r - 1), data.dLinear q h j * data.qLinear q j) 0 := by
  let rate : ℝ → ℝ := fun t ↦
    ∑ g : Fin 2, data.germ.amplitude q g *
      scalarHopfDApply data.restart_ge_two data.germ.coreRoot
        data.germ.externalRoot data.C0 q h
        (data.germ.tangent q (data.germ.recovery q + t) g)
  let expanded : ℝ → ℝ := fun t ↦
    ∑ j : Fin (r - 1), data.dLinear q h j *
      (∑ g : Fin 2, data.germ.amplitude q g *
        data.germ.tangent q (data.germ.recovery q + t) g j)
  have hfun : rate = expanded := by
    funext t
    dsimp only [rate, expanded]
    calc
      (∑ g : Fin 2, data.germ.amplitude q g *
          scalarHopfDApply data.restart_ge_two data.germ.coreRoot
            data.germ.externalRoot data.C0 q h
            (data.germ.tangent q (data.germ.recovery q + t) g)) =
          ∑ g : Fin 2, data.germ.amplitude q g *
            (∑ j : Fin (r - 1), data.dLinear q h j *
              data.germ.tangent q (data.germ.recovery q + t) g j) := by
        apply Finset.sum_congr rfl
        intro g _
        rw [scalarHopfDApply_eq_sum_basis]
        rfl
      _ = ∑ j : Fin (r - 1), data.dLinear q h j *
          (∑ g : Fin 2, data.germ.amplitude q g *
            data.germ.tangent q (data.germ.recovery q + t) g j) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro g _
        ring
  have hexpanded : HasDerivAt expanded
      (∑ j : Fin (r - 1), data.dLinear q h j * data.qLinear q j) 0 := by
    dsimp only [expanded]
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin (r - 1))))
      fun j _ ↦ (data.tangentSum_hasDerivAt_qLinear q j
        (fun g ↦ htangent g j)).const_mul (data.dLinear q h j)
    have hfunction :
        (fun t ↦ ∑ j : Fin (r - 1), data.dLinear q h j *
          (∑ g : Fin 2, data.germ.amplitude q g *
            data.germ.tangent q (data.germ.recovery q + t) g j)) =
        ∑ j : Fin (r - 1), fun t ↦ data.dLinear q h j *
          (∑ g : Fin 2, data.germ.amplitude q g *
            data.germ.tangent q (data.germ.recovery q + t) g j) := by
      funext t
      simp
    rw [hfunction]
    exact hsum
  rw [show (fun t ↦ ∑ g : Fin 2, data.germ.amplitude q g *
      scalarHopfDApply data.restart_ge_two data.germ.coreRoot
        data.germ.externalRoot data.C0 q h
        (data.germ.tangent q (data.germ.recovery q + t) g)) = rate by rfl,
    hfun]
  exact hexpanded

theorem dLinear_mul_weightedTangent {r : ℕ}
    (data : SpectralRawLeadingData r) (q : ℝ) (h g : Fin 2) :
    (∑ j : Fin (r - 1), data.dLinear q h j *
      data.weightedTangent q j g) =
      data.germ.amplitude q g *
        scalarHopfDApply data.restart_ge_two data.germ.coreRoot
          data.germ.externalRoot data.C0 q h
          (data.germ.tangent q (data.germ.recovery q) g) := by
  rw [scalarHopfDApply_eq_sum_basis]
  unfold dLinear weightedTangent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end SpectralRawLeadingData

namespace SpectralDisplacedAnalyticFullRootGerm

@[simp] theorem criticalCurve_eq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) : germ.criticalCurve q =
      ![germ.recovery q, germ.amplitude q 0, germ.amplitude q 1] := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem criticalCurve_one
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) : germ.criticalCurve q 1 = germ.amplitude q 0 := rfl

@[simp] theorem criticalCurve_two
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) : germ.criticalCurve q 2 = germ.amplitude q 1 := rfl

/-- The column-scaled actual critical Jacobian written in raw coefficients. -/
def rawScaledCriticalJacobian
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let data := germ.rawLeadingData beta qTwo
  ![![data.pLinear q, data.weightedNormal q 0,
      data.weightedNormal q 1],
    ![∑ j, data.dLinear q 0 j * data.qLinear q j,
      ∑ j, data.dLinear q 0 j * data.weightedTangent q j 0,
      ∑ j, data.dLinear q 0 j * data.weightedTangent q j 1],
    ![∑ j, data.dLinear q 1 j * data.qLinear q j,
      ∑ j, data.dLinear q 1 j * data.weightedTangent q j 0,
      ∑ j, data.dLinear q 1 j * data.weightedTangent q j 1]]

theorem actualCriticalPartial_recoveryColumn
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (q : ℝ)
    (hactual : DifferentiableAt ℝ germ.actualCriticalMapAt
      (q, germ.criticalCurve q))
    (htangent : ∀ g : Fin 2, ∀ j : Fin ((r + 1) - 1),
      DifferentiableAt ℝ (fun a ↦ germ.tangent q a g j)
        (germ.recovery q)) :
    (fderiv ℝ germ.actualCriticalMapAt (q, germ.criticalCurve q) ∘L
      ContinuousLinearMap.inr ℝ ℝ SpectralCriticalVariable)
        (Pi.single (0 : Fin 3) 1) =
      ![(germ.rawLeadingData beta qTwo).pLinear q,
        ∑ j, (germ.rawLeadingData beta qTwo).dLinear q 0 j *
          (germ.rawLeadingData beta qTwo).qLinear q j,
        ∑ j, (germ.rawLeadingData beta qTwo).dLinear q 1 j *
          (germ.rawLeadingData beta qTwo).qLinear q j] := by
  let data := germ.rawLeadingData beta qTwo
  let H := germ.actualCriticalMapAt
  let x := germ.criticalCurve q
  let v : SpectralCriticalVariable := Pi.single (0 : Fin 3) 1
  let w : SpectralCriticalVariable :=
    ![data.pLinear q,
      ∑ j, data.dLinear q 0 j * data.qLinear q j,
      ∑ j, data.dLinear q 1 j * data.qLinear q j]
  let line : ℝ → ℝ × SpectralCriticalVariable :=
    fun t ↦ (q, x + t • v)
  have hv : v = ![(1 : ℝ), 0, 0] := by
    funext i
    fin_cases i <;> simp [v]
  have hstate : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add x
  have hline : HasDerivAt line ((0 : ℝ), v) 0 := by
    simpa [line] using
      (hasDerivAt_const (x := (0 : ℝ)) (c := q)).prodMk hstate
  have hcomp : HasDerivAt (H ∘ line)
      (fderiv ℝ H (q, x) ((0 : ℝ), v)) 0 :=
    hactual.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line, x])
  have hnormalDiff : DifferentiableAt ℝ
      (fun t ↦ data.normalBalance q (data.germ.recovery q + t)) 0 := by
    have hcoord := (hasDerivAt_pi.1 hcomp (0 : Fin 3)).differentiableAt
    simpa [H, line, x, hv, data,
      actualCriticalMapAt, rawLeadingData,
      SpectralDisplacedAnalyticFullRootGerm.leadingGerm,
      SpectralRawLeadingData.normalBalance,
      spectralCriticalAmplitudes, Fin.sum_univ_two] using hcoord
  have htarget : HasDerivAt (H ∘ line) w 0 := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · simpa [H, line, x, hv, w, data,
        actualCriticalMapAt, rawLeadingData,
        SpectralDisplacedAnalyticFullRootGerm.leadingGerm,
        spectralCriticalAmplitudes, Fin.sum_univ_two,
        SpectralRawLeadingData.normalBalance,
        SpectralRawLeadingData.pLinear] using
          hnormalDiff.hasDerivAt
    · have hrate := data.rateSum_hasDerivAt_dLinear_mul_qLinear q 0
        (by simpa [data, rawLeadingData,
          SpectralDisplacedAnalyticFullRootGerm.leadingGerm] using htangent)
      simpa [H, line, x, hv, w, data,
        actualCriticalMapAt, rawLeadingData,
        SpectralDisplacedAnalyticFullRootGerm.leadingGerm,
        spectralCriticalAmplitudes, Fin.sum_univ_two] using
          hrate.sub_const 2
    · have hrate := data.rateSum_hasDerivAt_dLinear_mul_qLinear q 1
        (by simpa [data, rawLeadingData,
          SpectralDisplacedAnalyticFullRootGerm.leadingGerm] using htangent)
      simpa [H, line, x, hv, w, data,
        actualCriticalMapAt, rawLeadingData,
        SpectralDisplacedAnalyticFullRootGerm.leadingGerm,
        spectralCriticalAmplitudes, Fin.sum_univ_two] using
          hrate.sub_const 2
  have heq := hcomp.unique htarget
  simpa [H, x, v, w, data, ContinuousLinearMap.comp_apply] using heq

theorem actualCriticalPartial_scaledAmplitudeColumn
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (q : ℝ) (g : Fin 2)
    (hactual : DifferentiableAt ℝ germ.actualCriticalMapAt
      (q, germ.criticalCurve q)) :
    (fderiv ℝ germ.actualCriticalMapAt (q, germ.criticalCurve q) ∘L
      ContinuousLinearMap.inr ℝ ℝ SpectralCriticalVariable)
        ((germ.rawLeadingData beta qTwo).germ.amplitude q g •
          Pi.single (spectralCriticalAmplitudeIndex g) 1) =
      ![(germ.rawLeadingData beta qTwo).weightedNormal q g,
        ∑ j, (germ.rawLeadingData beta qTwo).dLinear q 0 j *
          (germ.rawLeadingData beta qTwo).weightedTangent q j g,
        ∑ j, (germ.rawLeadingData beta qTwo).dLinear q 1 j *
          (germ.rawLeadingData beta qTwo).weightedTangent q j g] := by
  let data := germ.rawLeadingData beta qTwo
  let H := germ.actualCriticalMapAt
  let x := germ.criticalCurve q
  let v : SpectralCriticalVariable :=
    data.germ.amplitude q g •
      Pi.single (spectralCriticalAmplitudeIndex g) 1
  let w : SpectralCriticalVariable :=
    ![data.weightedNormal q g,
      data.germ.amplitude q g *
        scalarHopfDApply data.restart_ge_two data.germ.coreRoot
          data.germ.externalRoot data.C0 q 0
          (data.germ.tangent q (data.germ.recovery q) g),
      data.germ.amplitude q g *
        scalarHopfDApply data.restart_ge_two data.germ.coreRoot
          data.germ.externalRoot data.C0 q 1
          (data.germ.tangent q (data.germ.recovery q) g)]
  let line : ℝ → ℝ × SpectralCriticalVariable :=
    fun t ↦ (q, x + t • v)
  have hv : v = ![0,
      if g = (0 : Fin 2) then data.germ.amplitude q g else 0,
      if g = (1 : Fin 2) then data.germ.amplitude q g else 0] := by
    funext i
    fin_cases i <;> fin_cases g <;>
      simp [v, spectralCriticalAmplitudeIndex]
  have hstate : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add x
  have hline : HasDerivAt line ((0 : ℝ), v) 0 := by
    simpa [line] using
      (hasDerivAt_const (x := (0 : ℝ)) (c := q)).prodMk hstate
  have hcomp : HasDerivAt (H ∘ line)
      (fderiv ℝ H (q, x) ((0 : ℝ), v)) 0 :=
    hactual.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line, x])
  have hformula : H ∘ line = fun t : ℝ ↦ H (q, x) + t • w := by
    funext t
    funext i
    fin_cases i
    · fin_cases g <;>
        simp [H, line, x, hv, w, data,
          actualCriticalMapAt, rawLeadingData,
          SpectralDisplacedAnalyticFullRootGerm.leadingGerm,
          spectralCriticalAmplitudes,
          SpectralRawLeadingData.weightedNormal,
          Fin.sum_univ_two] <;> ring
    · fin_cases g
      · simp [H, line, x, hv, w, data, rawLeadingData,
          SpectralDisplacedAnalyticFullRootGerm.leadingGerm, actualCriticalMapAt,
          spectralCriticalAmplitudes, Fin.sum_univ_two]
        ring
      · simp [H, line, x, hv, w, data, rawLeadingData,
          SpectralDisplacedAnalyticFullRootGerm.leadingGerm, actualCriticalMapAt,
          spectralCriticalAmplitudes, Fin.sum_univ_two]
        ring
    · fin_cases g
      · simp [H, line, x, hv, w, data, rawLeadingData,
          SpectralDisplacedAnalyticFullRootGerm.leadingGerm, actualCriticalMapAt,
          spectralCriticalAmplitudes, Fin.sum_univ_two]
        ring
      · simp [H, line, x, hv, w, data, rawLeadingData,
          SpectralDisplacedAnalyticFullRootGerm.leadingGerm, actualCriticalMapAt,
          spectralCriticalAmplitudes, Fin.sum_univ_two]
        ring
  have hsimple : HasDerivAt (fun t : ℝ ↦ H (q, x) + t • w) w 0 := by
    have h := ((hasDerivAt_id (x := (0 : ℝ))).smul_const w).const_add
      (H (q, x))
    change HasDerivAt (fun t : ℝ ↦ H (q, x) + t • w) (1 • w) 0 at h
    simpa using h
  rw [hformula] at hcomp
  have heq := hcomp.unique hsimple
  change (fderiv ℝ H (q, x)) ((0 : ℝ), v) = _
  calc
    _ = w := heq
    _ = ![data.weightedNormal q g,
        ∑ j, data.dLinear q 0 j * data.weightedTangent q j g,
        ∑ j, data.dLinear q 1 j * data.weightedTangent q j g] := by
      funext i
      fin_cases i
      · rfl
      · simpa [w] using
          (data.dLinear_mul_weightedTangent q 0 g).symm
      · simpa [w] using
          (data.dLinear_mul_weightedTangent q 1 g).symm

/-- The amplitude-column-scaled derivative of the displaced critical
map. -/
def actualScaledCriticalJacobian
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let L := fderiv ℝ germ.actualCriticalMapAt
      (q, germ.criticalCurve q) ∘L
        ContinuousLinearMap.inr ℝ ℝ SpectralCriticalVariable
  fun i j ↦ L (Pi.single j 1) i *
    ![1, germ.criticalCurve q 1, germ.criticalCurve q 2] j

/-- The amplitude-column-scaled unknown-variable derivative of the displaced critical map is exactly the raw matrix. -/
theorem actualScaledCriticalJacobian_eq_rawScaledCriticalJacobian
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (q : ℝ)
    (hactual : DifferentiableAt ℝ germ.actualCriticalMapAt
      (q, germ.criticalCurve q))
    (htangent : ∀ g : Fin 2, ∀ j : Fin ((r + 1) - 1),
      DifferentiableAt ℝ (fun a ↦ germ.tangent q a g j)
        (germ.recovery q)) :
    germ.actualScaledCriticalJacobian q =
      germ.rawScaledCriticalJacobian beta qTwo q := by
  let data := germ.rawLeadingData beta qTwo
  ext i j
  simp only [actualScaledCriticalJacobian]
  fin_cases j
  · have hcolumn := germ.actualCriticalPartial_recoveryColumn
      beta qTwo q hactual htangent
    have hentry := congrFun hcolumn i
    fin_cases i <;>
      simpa [rawScaledCriticalJacobian, data,
        ContinuousLinearMap.comp_apply] using hentry
  · have hcolumn := germ.actualCriticalPartial_scaledAmplitudeColumn
      beta qTwo q 0 hactual
    have hentry := congrFun hcolumn i
    fin_cases i <;>
      simpa [rawScaledCriticalJacobian, data, rawLeadingData,
        SpectralDisplacedAnalyticFullRootGerm.leadingGerm,
        spectralCriticalAmplitudeIndex,
        ContinuousLinearMap.comp_apply, mul_comm] using hentry
  · have hcolumn := germ.actualCriticalPartial_scaledAmplitudeColumn
      beta qTwo q 1 hactual
    have hentry := congrFun hcolumn i
    fin_cases i <;>
      simpa [rawScaledCriticalJacobian, data, rawLeadingData,
        SpectralDisplacedAnalyticFullRootGerm.leadingGerm,
        spectralCriticalAmplitudeIndex,
        ContinuousLinearMap.comp_apply, mul_comm] using hentry

end SpectralDisplacedAnalyticFullRootGerm

end

end ProofProject
