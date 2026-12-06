module

public import ProofProject.FourLineCompleteIntersectionSquareDivision

@[expose] public section


/-!
# Four-line square division from zero first jets

This module gives the exact bridge used at the triply tied fixed set. Once
a germ has been divided by the square of the first normal pair, zero value
and zero full first derivative on the other two fixed branches force the six
coefficient-axis identities required by
`exists_contDiffAt_fourLine_pair_sq_decomposition_of_coefficient_axis_data`.

The cancellation through the branch crossing is purely topological and uses
continuity of the relevant coefficient germs; no analytic local-ring input is
used.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 3000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Zero full first jets on all four lines, together with a square
decomposition for one opposite pair, imply the ordinary square
decomposition for the natural complete-intersection generators.

Coordinates are `(((p,c),d),b)`, with `a=b-c-d` and `t=c*d`.  The first
decomposition is `f=a²A+a*t*B+t²C`; the four zero-jet branches are the two
axes of `t` in each of `a=0` and `b=0`.  Only the `b=0` branches are explicit
here, since the `a=0` pair has already produced the displayed decomposition.
-/
theorem exists_contDiffAt_fourLine_pair_sq_decomposition_of_zero_jets
    {f A B C : ((P × ℝ) × ℝ) × ℝ → ℝ} {p₀ : P}
    (hA : ContDiffAt ℝ 5 A (((p₀, 0), 0), 0))
    (hB : ContDiffAt ℝ 2 B (((p₀, 0), 0), 0))
    (hC : ContDiffAt ℝ 1 C (((p₀, 0), 0), 0))
    (hf : ∀ᶠ x in nhds (((p₀, 0), 0), 0),
      f x = (x.2 - x.1.1.2 - x.1.2) ^ 2 * A x +
        (x.2 - x.1.1.2 - x.1.2) * (x.1.1.2 * x.1.2) * B x +
        (x.1.1.2 * x.1.2) ^ 2 * C x)
    (hvalueD : ∀ᶠ pd in nhds (p₀, 0),
      f (((pd.1, 0), pd.2), 0) = 0)
    (hlinearD : ∀ᶠ pd in nhds (p₀, 0),
      fderiv ℝ f (((pd.1, 0), pd.2), 0) = 0)
    (hvalueC : ∀ᶠ pc in nhds (p₀, 0),
      f (((pc.1, pc.2), 0), 0) = 0)
    (hlinearC : ∀ᶠ pc in nhds (p₀, 0),
      fderiv ℝ f (((pc.1, pc.2), 0), 0) = 0) :
    ∃ quad cross opposite : ((P × ℝ) × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ 0 quad (((p₀, 0), 0), 0) ∧
      ContDiffAt ℝ 0 cross (((p₀, 0), 0), 0) ∧
      ContDiffAt ℝ 0 opposite (((p₀, 0), 0), 0) ∧
      ∀ᶠ x in nhds (((p₀, 0), 0), 0),
        f x =
          ((x.2 - x.1.1.2 - x.1.2) * x.2) ^ 2 * quad x +
          ((x.2 - x.1.1.2 - x.1.2) * x.2) *
              (x.1.1.2 * x.1.2) * cross x +
          (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
  let X := ((P × ℝ) × ℝ) × ℝ
  let base : X := (((p₀, 0), 0), 0)
  let a : X → ℝ := fun x ↦ x.2 - x.1.1.2 - x.1.2
  let t : X → ℝ := fun x ↦ x.1.1.2 * x.1.2
  let rhs : X → ℝ := fun x ↦
    a x ^ 2 * A x + a x * t x * B x + t x ^ 2 * C x
  let insertD : P × ℝ → X := fun pd ↦ (((pd.1, 0), pd.2), 0)
  let insertC : P × ℝ → X := fun pc ↦ (((pc.1, pc.2), 0), 0)
  let eB : X := (0, 1)
  let eC : X := ((((0 : P), 1), 0), 0)
  let eD : X := ((((0 : P), 0), 1), 0)
  have hinsertD : ContDiff ℝ 5 insertD := by
    dsimp only [insertD]
    fun_prop
  have hinsertC : ContDiff ℝ 5 insertC := by
    dsimp only [insertC]
    fun_prop
  have hinsertD0 : insertD (p₀, 0) = base := rfl
  have hinsertC0 : insertC (p₀, 0) = base := rfl
  have hinsertDT : Tendsto insertD (nhds (p₀, 0)) (nhds base) := by
    rw [← hinsertD0]
    exact hinsertD.continuous.continuousAt.tendsto
  have hinsertCT : Tendsto insertC (nhds (p₀, 0)) (nhds base) := by
    rw [← hinsertC0]
    exact hinsertC.continuous.continuousAt.tendsto
  have hfEq : f =ᶠ[nhds base] rhs := by
    filter_upwards [hf] with x hx
    change f x = rhs x
    change f x =
      (x.2 - x.1.1.2 - x.1.2) ^ 2 * A x +
        (x.2 - x.1.1.2 - x.1.2) * (x.1.1.2 * x.1.2) * B x +
        (x.1.1.2 * x.1.2) ^ 2 * C x
    exact hx
  have hAinsertD : ContDiffAt ℝ 5 (fun pd ↦ A (insertD pd)) (p₀, 0) := by
    have hout : ContDiffAt ℝ 5 A (insertD (p₀, 0)) := by
      rw [hinsertD0]
      simpa only [base] using hA
    exact hout.comp (p₀, 0) hinsertD.contDiffAt
  have hAinsertC : ContDiffAt ℝ 5 (fun pc ↦ A (insertC pc)) (p₀, 0) := by
    have hout : ContDiffAt ℝ 5 A (insertC (p₀, 0)) := by
      rw [hinsertC0]
      simpa only [base] using hA
    exact hout.comp (p₀, 0) hinsertC.contDiffAt
  have hAvalueDProduct : ∀ᶠ pd in nhds (p₀, 0),
      pd.2 ^ 2 * A (insertD pd) = 0 := by
    have hpull := hinsertDT.eventually hfEq
    filter_upwards [hpull, hvalueD] with pd hfac hzero
    change f (insertD pd) = rhs (insertD pd) at hfac
    change f (insertD pd) = 0 at hzero
    have hrhs : rhs (insertD pd) = pd.2 ^ 2 * A (insertD pd) := by
      simp [rhs, a, t, insertD]
    rw [hzero, hrhs] at hfac
    exact hfac.symm
  have hAvalueCProduct : ∀ᶠ pc in nhds (p₀, 0),
      pc.2 ^ 2 * A (insertC pc) = 0 := by
    have hpull := hinsertCT.eventually hfEq
    filter_upwards [hpull, hvalueC] with pc hfac hzero
    change f (insertC pc) = rhs (insertC pc) at hfac
    change f (insertC pc) = 0 at hzero
    have hrhs : rhs (insertC pc) = pc.2 ^ 2 * A (insertC pc) := by
      simp [rhs, a, t, insertC]
    rw [hzero, hrhs] at hfac
    exact hfac.symm
  have hAvalueD' : ∀ᶠ pd in nhds (p₀, 0),
      A (insertD pd) = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      hAinsertD hAvalueDProduct
  have hAvalueC' : ∀ᶠ pc in nhds (p₀, 0),
      A (insertC pc) = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      hAinsertC hAvalueCProduct
  have hderivEq : fderiv ℝ f =ᶠ[nhds base] fderiv ℝ rhs := hfEq.fderiv
  have hADiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ A x :=
    (hA.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt (by norm_num)
  have hBDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ B x :=
    (hB.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt (by norm_num)
  have hCDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ C x :=
    (hC.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt (by norm_num)
  let bL : X →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ((P × ℝ) × ℝ) ℝ
  let dL : X →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (P × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ)
  let cL : X →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ P ℝ).comp
      ((ContinuousLinearMap.fst ℝ (P × ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ))
  have haFD (x : X) : HasFDerivAt a (bL - cL - dL) x := by
    have hb : HasFDerivAt (fun y : X ↦ y.2) bL x := by
      exact hasFDerivAt_snd
    have hc : HasFDerivAt (fun y : X ↦ y.1.1.2) cL x := by
      exact hasFDerivAt_snd.comp x
        (hasFDerivAt_fst.comp x hasFDerivAt_fst)
    have hd : HasFDerivAt (fun y : X ↦ y.1.2) dL x := by
      exact hasFDerivAt_snd.comp x hasFDerivAt_fst
    change HasFDerivAt
      (((fun y : X ↦ y.2) - fun y ↦ y.1.1.2) - fun y ↦ y.1.2)
        (bL - cL - dL) x
    exact (hb.sub hc).sub hd
  have htFD (x : X) :
      HasFDerivAt t (x.1.1.2 • dL + x.1.2 • cL) x := by
    have hc : HasFDerivAt (fun y : X ↦ y.1.1.2) cL x := by
      exact hasFDerivAt_snd.comp x
        (hasFDerivAt_fst.comp x hasFDerivAt_fst)
    have hd : HasFDerivAt (fun y : X ↦ y.1.2) dL x := by
      exact hasFDerivAt_snd.comp x hasFDerivAt_fst
    change HasFDerivAt
      ((fun y : X ↦ y.1.1.2) * fun y ↦ y.1.2)
        (x.1.1.2 • dL + x.1.2 • cL) x
    exact hc.mul hd
  have haDiff (x : X) : DifferentiableAt ℝ a x := (haFD x).differentiableAt
  have htDiff (x : X) : DifferentiableAt ℝ t x := (htFD x).differentiableAt
  have hAderivBInsertD : ContDiffAt ℝ 0
      (fun pd ↦ fderiv ℝ A (insertD pd) eB) (p₀, 0) := by
    have hdf : ContDiffAt ℝ 4 (fderiv ℝ A) base :=
      hA.fderiv_right (m := 4) (by norm_num)
    have hcomp : ContDiffAt ℝ 4
        (fun pd ↦ fderiv ℝ A (insertD pd)) (p₀, 0) := by
      have hout : ContDiffAt ℝ 4 (fderiv ℝ A) (insertD (p₀, 0)) := by
        rw [hinsertD0]
        exact hdf
      exact hout.comp (p₀, 0) (hinsertD.of_le (by norm_num)).contDiffAt
    exact ((by fun_prop : ContDiff ℝ 4
      (fun L : X →L[ℝ] ℝ ↦ L eB)).contDiffAt.comp
        (p₀, 0) hcomp).of_le (by norm_num)
  have hAderivBInsertC : ContDiffAt ℝ 0
      (fun pc ↦ fderiv ℝ A (insertC pc) eB) (p₀, 0) := by
    have hdf : ContDiffAt ℝ 4 (fderiv ℝ A) base :=
      hA.fderiv_right (m := 4) (by norm_num)
    have hcomp : ContDiffAt ℝ 4
        (fun pc ↦ fderiv ℝ A (insertC pc)) (p₀, 0) := by
      have hout : ContDiffAt ℝ 4 (fderiv ℝ A) (insertC (p₀, 0)) := by
        rw [hinsertC0]
        exact hdf
      exact hout.comp (p₀, 0) (hinsertC.of_le (by norm_num)).contDiffAt
    exact ((by fun_prop : ContDiff ℝ 4
      (fun L : X →L[ℝ] ℝ ↦ L eB)).contDiffAt.comp
        (p₀, 0) hcomp).of_le (by norm_num)
  have hlastDProduct : ∀ᶠ pd in nhds (p₀, 0),
      pd.2 ^ 2 * fderiv ℝ A (insertD pd) eB = 0 := by
    have hdeq := hinsertDT.eventually hderivEq
    have haD := hinsertDT.eventually hADiff
    have hbD := hinsertDT.eventually hBDiff
    have hcD := hinsertDT.eventually hCDiff
    filter_upwards [hdeq, haD, hbD, hcD, hAvalueD', hlinearD] with
      pd hdeq haD hbD hcD hAval hzero
    have hrhsFD :=
      ((((haDiff (insertD pd)).hasFDerivAt.pow 2).mul haD.hasFDerivAt).add
        (((haDiff (insertD pd)).hasFDerivAt.mul
          (htDiff (insertD pd)).hasFDerivAt).mul hbD.hasFDerivAt)).add
            (((htDiff (insertD pd)).hasFDerivAt.pow 2).mul hcD.hasFDerivAt)
    have hrhsFDeriv := hrhsFD.fderiv
    change fderiv ℝ rhs (insertD pd) = _ at hrhsFDeriv
    have haB : fderiv ℝ a (insertD pd) eB = 1 := by
      rw [(haFD (insertD pd)).fderiv]
      change eB.2 - eB.1.1.2 - eB.1.2 = 1
      simp [eB]
    have htB : fderiv ℝ t (insertD pd) eB = 0 := by
      rw [(htFD (insertD pd)).fderiv]
      change (insertD pd).1.1.2 * eB.1.2 +
        (insertD pd).1.2 * eB.1.1.2 = 0
      simp [insertD, eB]
    have hcalc : fderiv ℝ rhs (insertD pd) eB =
        pd.2 ^ 2 * fderiv ℝ A (insertD pd) eB := by
      rw [hrhsFDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [haB, htB]
      simp [rhs, a, t, insertD, hAval] <;> ring
    have hzeroB := congrArg (fun L : X →L[ℝ] ℝ ↦ L eB) hzero
    rw [hdeq, hcalc] at hzeroB
    simpa using hzeroB
  have hlastCProduct : ∀ᶠ pc in nhds (p₀, 0),
      pc.2 ^ 2 * fderiv ℝ A (insertC pc) eB = 0 := by
    have hdeq := hinsertCT.eventually hderivEq
    have haC := hinsertCT.eventually hADiff
    have hbC := hinsertCT.eventually hBDiff
    have hcC := hinsertCT.eventually hCDiff
    filter_upwards [hdeq, haC, hbC, hcC, hAvalueC', hlinearC] with
      pc hdeq haC hbC hcC hAval hzero
    have hrhsFD :=
      ((((haDiff (insertC pc)).hasFDerivAt.pow 2).mul haC.hasFDerivAt).add
        (((haDiff (insertC pc)).hasFDerivAt.mul
          (htDiff (insertC pc)).hasFDerivAt).mul hbC.hasFDerivAt)).add
            (((htDiff (insertC pc)).hasFDerivAt.pow 2).mul hcC.hasFDerivAt)
    have hrhsFDeriv := hrhsFD.fderiv
    change fderiv ℝ rhs (insertC pc) = _ at hrhsFDeriv
    have haB : fderiv ℝ a (insertC pc) eB = 1 := by
      rw [(haFD (insertC pc)).fderiv]
      change eB.2 - eB.1.1.2 - eB.1.2 = 1
      simp [eB]
    have htB : fderiv ℝ t (insertC pc) eB = 0 := by
      rw [(htFD (insertC pc)).fderiv]
      change (insertC pc).1.1.2 * eB.1.2 +
        (insertC pc).1.2 * eB.1.1.2 = 0
      simp [insertC, eB]
    have hcalc : fderiv ℝ rhs (insertC pc) eB =
        pc.2 ^ 2 * fderiv ℝ A (insertC pc) eB := by
      rw [hrhsFDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [haB, htB]
      simp [rhs, a, t, insertC, hAval] <;> ring
    have hzeroB := congrArg (fun L : X →L[ℝ] ℝ ↦ L eB) hzero
    rw [hdeq, hcalc] at hzeroB
    simpa using hzeroB
  have hlastD' : ∀ᶠ pd in nhds (p₀, 0),
      fderiv ℝ A (insertD pd) eB = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      hAderivBInsertD hlastDProduct
  have hlastC' : ∀ᶠ pc in nhds (p₀, 0),
      fderiv ℝ A (insertC pc) eB = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      hAderivBInsertC hlastCProduct
  let crossD : P × ℝ → ℝ := fun pd ↦
    fderiv ℝ A (insertD pd) eC - B (insertD pd)
  let crossC : P × ℝ → ℝ := fun pc ↦
    fderiv ℝ A (insertC pc) eD - B (insertC pc)
  have hcrossDDiff : ContDiffAt ℝ 0 crossD (p₀, 0) := by
    have hdf : ContDiffAt ℝ 4 (fderiv ℝ A) base :=
      hA.fderiv_right (m := 4) (by norm_num)
    have hcompA : ContDiffAt ℝ 4
        (fun pd ↦ fderiv ℝ A (insertD pd)) (p₀, 0) := by
      have hout : ContDiffAt ℝ 4 (fderiv ℝ A) (insertD (p₀, 0)) := by
        rw [hinsertD0]
        exact hdf
      exact hout.comp (p₀, 0) (hinsertD.of_le (by norm_num)).contDiffAt
    have heval : ContDiffAt ℝ 2
        (fun pd ↦ fderiv ℝ A (insertD pd) eC) (p₀, 0) :=
      ((by fun_prop : ContDiff ℝ 4
        (fun L : X →L[ℝ] ℝ ↦ L eC)).contDiffAt.comp
          (p₀, 0) hcompA).of_le (by norm_num)
    have hBcomp : ContDiffAt ℝ 2 (fun pd ↦ B (insertD pd)) (p₀, 0) := by
      have hout : ContDiffAt ℝ 2 B (insertD (p₀, 0)) := by
        rw [hinsertD0]
        simpa only [base] using hB
      exact hout.comp (p₀, 0) (hinsertD.of_le (by norm_num)).contDiffAt
    exact (heval.sub hBcomp).of_le (by norm_num)
  have hcrossCDiff : ContDiffAt ℝ 0 crossC (p₀, 0) := by
    have hdf : ContDiffAt ℝ 4 (fderiv ℝ A) base :=
      hA.fderiv_right (m := 4) (by norm_num)
    have hcompA : ContDiffAt ℝ 4
        (fun pc ↦ fderiv ℝ A (insertC pc)) (p₀, 0) := by
      have hout : ContDiffAt ℝ 4 (fderiv ℝ A) (insertC (p₀, 0)) := by
        rw [hinsertC0]
        exact hdf
      exact hout.comp (p₀, 0) (hinsertC.of_le (by norm_num)).contDiffAt
    have heval : ContDiffAt ℝ 2
        (fun pc ↦ fderiv ℝ A (insertC pc) eD) (p₀, 0) :=
      ((by fun_prop : ContDiff ℝ 4
        (fun L : X →L[ℝ] ℝ ↦ L eD)).contDiffAt.comp
          (p₀, 0) hcompA).of_le (by norm_num)
    have hBcomp : ContDiffAt ℝ 2 (fun pc ↦ B (insertC pc)) (p₀, 0) := by
      have hout : ContDiffAt ℝ 2 B (insertC (p₀, 0)) := by
        rw [hinsertC0]
        simpa only [base] using hB
      exact hout.comp (p₀, 0) (hinsertC.of_le (by norm_num)).contDiffAt
    exact (heval.sub hBcomp).of_le (by norm_num)
  have hcrossDProduct : ∀ᶠ pd in nhds (p₀, 0),
      pd.2 ^ 2 * crossD pd = 0 := by
    have hdeq := hinsertDT.eventually hderivEq
    have haD := hinsertDT.eventually hADiff
    have hbD := hinsertDT.eventually hBDiff
    have hcD := hinsertDT.eventually hCDiff
    filter_upwards [hdeq, haD, hbD, hcD, hAvalueD', hlinearD] with
      pd hdeq haD hbD hcD hAval hzero
    have hrhsFD :=
      ((((haDiff (insertD pd)).hasFDerivAt.pow 2).mul haD.hasFDerivAt).add
        (((haDiff (insertD pd)).hasFDerivAt.mul
          (htDiff (insertD pd)).hasFDerivAt).mul hbD.hasFDerivAt)).add
            (((htDiff (insertD pd)).hasFDerivAt.pow 2).mul hcD.hasFDerivAt)
    have hrhsFDeriv := hrhsFD.fderiv
    change fderiv ℝ rhs (insertD pd) = _ at hrhsFDeriv
    have haC : fderiv ℝ a (insertD pd) eC = -1 := by
      rw [(haFD (insertD pd)).fderiv]
      change eC.2 - eC.1.1.2 - eC.1.2 = -1
      simp [eC]
    have htC : fderiv ℝ t (insertD pd) eC = pd.2 := by
      rw [(htFD (insertD pd)).fderiv]
      change (insertD pd).1.1.2 * eC.1.2 +
        (insertD pd).1.2 * eC.1.1.2 = pd.2
      simp [insertD, eC]
    have hcalc : fderiv ℝ rhs (insertD pd) eC =
        pd.2 ^ 2 * crossD pd := by
      rw [hrhsFDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [haC, htC]
      simp [rhs, a, t, insertD, crossD, hAval] <;> ring
    have hzeroC := congrArg (fun L : X →L[ℝ] ℝ ↦ L eC) hzero
    rw [hdeq, hcalc] at hzeroC
    simpa using hzeroC
  have hcrossCProduct : ∀ᶠ pc in nhds (p₀, 0),
      pc.2 ^ 2 * crossC pc = 0 := by
    have hdeq := hinsertCT.eventually hderivEq
    have haCdiff := hinsertCT.eventually hADiff
    have hbC := hinsertCT.eventually hBDiff
    have hcC := hinsertCT.eventually hCDiff
    filter_upwards [hdeq, haCdiff, hbC, hcC, hAvalueC', hlinearC] with
      pc hdeq haCdiff hbC hcC hAval hzero
    have hrhsFD :=
      ((((haDiff (insertC pc)).hasFDerivAt.pow 2).mul haCdiff.hasFDerivAt).add
        (((haDiff (insertC pc)).hasFDerivAt.mul
          (htDiff (insertC pc)).hasFDerivAt).mul hbC.hasFDerivAt)).add
            (((htDiff (insertC pc)).hasFDerivAt.pow 2).mul hcC.hasFDerivAt)
    have hrhsFDeriv := hrhsFD.fderiv
    change fderiv ℝ rhs (insertC pc) = _ at hrhsFDeriv
    have haD : fderiv ℝ a (insertC pc) eD = -1 := by
      rw [(haFD (insertC pc)).fderiv]
      change eD.2 - eD.1.1.2 - eD.1.2 = -1
      simp [eD]
    have htD : fderiv ℝ t (insertC pc) eD = pc.2 := by
      rw [(htFD (insertC pc)).fderiv]
      change (insertC pc).1.1.2 * eD.1.2 +
        (insertC pc).1.2 * eD.1.1.2 = pc.2
      simp [insertC, eD]
    have hcalc : fderiv ℝ rhs (insertC pc) eD =
        pc.2 ^ 2 * crossC pc := by
      rw [hrhsFDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [haD, htD]
      simp [rhs, a, t, insertC, crossC, hAval] <;> ring
    have hzeroD := congrArg (fun L : X →L[ℝ] ℝ ↦ L eD) hzero
    rw [hdeq, hcalc] at hzeroD
    simpa using hzeroD
  have hcrossDZero : ∀ᶠ pd in nhds (p₀, 0), crossD pd = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      hcrossDDiff hcrossDProduct
  have hcrossCZero : ∀ᶠ pc in nhds (p₀, 0), crossC pc = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      hcrossCDiff hcrossCProduct
  apply exists_contDiffAt_fourLine_pair_sq_decomposition_of_coefficient_axis_data
    (P := P) hA hB (hC.of_le (by norm_num)) hf
  · simpa only [insertD] using hAvalueD'
  · simpa only [insertC] using hAvalueC'
  · simpa only [insertD, eB] using hlastD'
  · simpa only [insertC, eB] using hlastC'
  · filter_upwards [hcrossDZero] with pd hpd
    dsimp only [crossD] at hpd
    linarith
  · filter_upwards [hcrossCZero] with pc hpc
    dsimp only [crossC] at hpc
    linarith

end

end ProofProject
