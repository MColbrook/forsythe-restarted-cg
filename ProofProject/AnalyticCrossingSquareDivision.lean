module

public import ProofProject.AnalyticCrossingHadamardDivision

@[expose] public section


/-!
# Analytic square division at a coordinate crossing

An analytic germ with zero first jet on both axes of a coordinate crossing
is divisible, in the analytic category, by the square of the crossing
equation.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Zero value and the corresponding transverse derivative on both axes
force analytic divisibility by `(u*v)^2` in coordinates `((p,u),v)`. -/
theorem exists_analyticAt_crossing_sq_factor_of_axis_jets
    {g : (P × ℝ) × ℝ → ℝ}
    (hg : AnalyticAt ℝ g 0)
    (hvalueLast : ∀ᶠ pu : P × ℝ in nhds 0, g (pu, 0) = 0)
    (hlinearLast : ∀ᶠ pu : P × ℝ in nhds 0,
      fderiv ℝ g (pu, 0) (0, 1) = 0)
    (hvalueMiddle : ∀ᶠ pv : P × ℝ in nhds 0,
      g ((pv.1, 0), pv.2) = 0)
    (hlinearMiddle : ∀ᶠ pv : P × ℝ in nhds 0,
      fderiv ℝ g ((pv.1, 0), pv.2) (((0 : P), 1), 0) = 0) :
    ∃ q : (P × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ x in nhds (0 : (P × ℝ) × ℝ),
        g x = (x.1.2 * x.2) ^ 2 * q x := by
  obtain ⟨qLast, hqLast, hfactorLast⟩ :=
    exists_analyticAt_sq_factor_last
      (P := P × ℝ) hg hvalueLast hlinearLast
  let insertMiddleL : (P × ℝ) →L[ℝ] ((P × ℝ) × ℝ) :=
    ((ContinuousLinearMap.fst ℝ P ℝ).prod 0).prod
      (ContinuousLinearMap.snd ℝ P ℝ)
  let insertMiddle : P × ℝ → (P × ℝ) × ℝ := insertMiddleL
  have hinsertA : AnalyticAt ℝ insertMiddle 0 := insertMiddleL.analyticAt 0
  have hinsertT : Tendsto insertMiddle (nhds (0 : P × ℝ))
      (nhds (0 : (P × ℝ) × ℝ)) := by
    have hzero : insertMiddle 0 = (0 : (P × ℝ) × ℝ) := by
      ext <;> simp [insertMiddle]
    simpa only [hzero] using hinsertA.continuousAt.tendsto
  let qMiddle : P × ℝ → ℝ := fun pv ↦ qLast (insertMiddle pv)
  have hqMiddle : AnalyticAt ℝ qMiddle 0 := by
    exact AnalyticAt.comp (f := insertMiddle) (g := qLast)
      hqLast hinsertA
  have hmiddleProduct : ∀ᶠ pv in nhds (0 : P × ℝ),
      pv.2 ^ 2 * qMiddle pv = 0 := by
    filter_upwards [hinsertT.eventually hfactorLast, hvalueMiddle]
      with pv hfac hzero
    change g (insertMiddle pv) = pv.2 ^ 2 * qLast (insertMiddle pv) at hfac
    change g (insertMiddle pv) = 0 at hzero
    change pv.2 ^ 2 * qMiddle pv = 0
    rw [← hfac, hzero]
  have hqMiddleZero : ∀ᶠ pv in nhds (0 : P × ℝ),
      qMiddle pv = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      (P := P) (p₀ := (0 : P)) (n := ⊤)
        hqMiddle.contDiffAt hmiddleProduct

  have hqLastDiff : ∀ᶠ x in nhds (0 : (P × ℝ) × ℝ),
      DifferentiableAt ℝ qLast x :=
    hqLast.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hfactorDeriv : fderiv ℝ g =ᶠ[nhds (0 : (P × ℝ) × ℝ)]
      fderiv ℝ (fun x ↦ x.2 ^ 2 * qLast x) := by
    have heq : g =ᶠ[nhds (0 : (P × ℝ) × ℝ)]
        fun x ↦ x.2 ^ 2 * qLast x := hfactorLast
    exact heq.fderiv
  have hmiddleLinearProduct : ∀ᶠ pv in nhds (0 : P × ℝ),
      pv.2 ^ 2 *
        fderiv ℝ qLast (insertMiddle pv) (((0 : P), 1), 0) = 0 := by
    filter_upwards [hinsertT.eventually hfactorDeriv,
        hinsertT.eventually hqLastDiff, hlinearMiddle]
      with pv hderiv hdiff hzero
    have hrhs :
        fderiv ℝ (fun x : (P × ℝ) × ℝ ↦ x.2 ^ 2 * qLast x)
            (insertMiddle pv) (((0 : P), 1), 0) =
          pv.2 ^ 2 *
            fderiv ℝ qLast (insertMiddle pv) (((0 : P), 1), 0) := by
      have hcoordZero :
          fderiv ℝ (fun x : (P × ℝ) × ℝ ↦ x.2 ^ 2)
              (insertMiddle pv) (((0 : P), 1), 0) = 0 := by
        have hcoord :=
          (hasFDerivAt_snd (p := insertMiddle pv) (𝕜 := ℝ)).pow 2
        rw [hcoord.fderiv]
        simp [insertMiddle]
      rw [fderiv_fun_mul (by fun_prop) hdiff]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hcoordZero]
      have hcoordVal : (insertMiddle pv).2 = pv.2 := rfl
      rw [hcoordVal, mul_zero, add_zero]
    change fderiv ℝ g (insertMiddle pv) (((0 : P), 1), 0) = 0 at hzero
    rw [hderiv, hrhs] at hzero
    exact hzero
  let direction : (P × ℝ) × ℝ := (((0 : P), 1), 0)
  let evalDirection : (((P × ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ direction
  let qMiddleDeriv : P × ℝ → ℝ := fun pv ↦
    fderiv ℝ qLast (insertMiddle pv) direction
  have hqMiddleDeriv : AnalyticAt ℝ qMiddleDeriv 0 := by
    have hdf : AnalyticAt ℝ (fderiv ℝ qLast)
        (0 : (P × ℝ) × ℝ) := hqLast.fderiv
    have hcomp : AnalyticAt ℝ
        (fun pv ↦ fderiv ℝ qLast (insertMiddle pv)) 0 :=
      AnalyticAt.comp (f := insertMiddle) (g := fderiv ℝ qLast)
        hdf hinsertA
    exact (evalDirection.analyticAt _).comp hcomp
  have hmiddleLinearProduct' : ∀ᶠ pv in nhds (0 : P × ℝ),
      pv.2 ^ 2 * qMiddleDeriv pv = 0 := by
    simpa only [qMiddleDeriv, direction] using hmiddleLinearProduct
  have hqMiddleDerivZero : ∀ᶠ pv in nhds (0 : P × ℝ),
      qMiddleDeriv pv = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      (P := P) (p₀ := (0 : P)) (n := ⊤)
        hqMiddleDeriv.contDiffAt hmiddleLinearProduct'

  let qSwap : (P × ℝ) × ℝ → ℝ := fun x ↦
    qLast (analyticCrossingSwap x)
  have hqSwap : AnalyticAt ℝ qSwap 0 := by
    exact AnalyticAt.comp (f := analyticCrossingSwap)
      (g := qLast) hqLast analyticAt_analyticCrossingSwap
  have hqSwapFace : ∀ᶠ pv in nhds (0 : P × ℝ),
      qSwap (pv, 0) = 0 := by
    filter_upwards [hqMiddleZero] with pv hpv
    change qLast (analyticCrossingSwap (pv, 0)) = 0
    rw [analyticCrossingSwap_apply]
    change qLast (insertMiddle pv) = 0
    exact hpv
  have hqSwapLinear : ∀ᶠ pv in nhds (0 : P × ℝ),
      fderiv ℝ qSwap (pv, 0) (0, 1) = 0 := by
    have hqLastDiffMiddle := hinsertT.eventually hqLastDiff
    filter_upwards [hqMiddleDerivZero, hqLastDiffMiddle]
      with pv hzero hdiff
    have hcomp := hdiff.hasFDerivAt.comp (pv, 0)
      (analyticCrossingSwapLinear (P := P)).hasFDerivAt
    have hcomp' : HasFDerivAt qSwap
        (fderiv ℝ qLast (insertMiddle pv) ∘L
          analyticCrossingSwapLinear) (pv, 0) := by
      simpa only [qSwap, analyticCrossingSwap, analyticCrossingSwap_apply,
        insertMiddle, Function.comp_def] using hcomp
    change fderiv ℝ qSwap (pv, 0) (0, 1) = 0
    rw [hcomp'.fderiv, ContinuousLinearMap.comp_apply]
    have hmap : analyticCrossingSwapLinear (P := P) (0, 1) = direction := by
      rfl
    rw [hmap]
    exact hzero
  obtain ⟨qSwapQuot, hqSwapQuot, hfactorSwap⟩ :=
    exists_analyticAt_sq_factor_last
      (P := P × ℝ) hqSwap hqSwapFace hqSwapLinear
  let q : (P × ℝ) × ℝ → ℝ := fun x ↦
    qSwapQuot (analyticCrossingSwap x)
  have hq : AnalyticAt ℝ q 0 :=
    AnalyticAt.comp (f := analyticCrossingSwap)
      (g := qSwapQuot) hqSwapQuot analyticAt_analyticCrossingSwap
  have hswapT : Tendsto (analyticCrossingSwap (P := P))
      (nhds (0 : (P × ℝ) × ℝ)) (nhds 0) :=
    (analyticAt_analyticCrossingSwap (P := P)).continuousAt.tendsto
  have hfactorMiddle : ∀ᶠ x in nhds (0 : (P × ℝ) × ℝ),
      qLast x = x.1.2 ^ 2 * q x := by
    filter_upwards [hswapT.eventually hfactorSwap] with x hx
    change qSwap (analyticCrossingSwap x) =
      (analyticCrossingSwap x).2 ^ 2 *
        qSwapQuot (analyticCrossingSwap x) at hx
    change qLast (analyticCrossingSwap (analyticCrossingSwap x)) =
      (analyticCrossingSwap x).2 ^ 2 *
        qSwapQuot (analyticCrossingSwap x) at hx
    rw [analyticCrossingSwap_self] at hx
    change qLast x = x.1.2 ^ 2 * q x at hx
    exact hx
  refine ⟨q, hq, ?_⟩
  filter_upwards [hfactorLast, hfactorMiddle] with x hv hu
  rw [hv, hu]
  ring

end

end ProofProject
