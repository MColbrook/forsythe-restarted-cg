module

public import ProofProject.AnalyticImplicitFunction
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section


/-!
# A local real spectral branch through a simple Hopf root

The quadratic spectral reduction naturally supplies the real part and the
signed imaginary part of `theta = lambda * (lambda - 1)`.  This module
solves the resulting two real equations for `lambda = sigma + i omega` near
a pure imaginary root.  The state Jacobian is the elementary matrix
`[-1,-2 omega; 2 omega,-1]` and is invertible for every real `omega`.
-/

namespace ProofProject

noncomputable section

open Filter

/-- State derivative of the real two-equation spectral system at a pure
imaginary root. -/
def hopfSpectralStateLinearization (omega : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (-x.1 - 2 * omega * x.2,
        2 * omega * x.1 - x.2)
      map_add' := by
        intro x y
        ext <;> dsimp <;> ring
      map_smul' := by
        intro c x
        ext <;> dsimp <;> ring }

@[simp] theorem hopfSpectralStateLinearization_apply
    (omega : ℝ) (x : ℝ × ℝ) :
    hopfSpectralStateLinearization omega x =
      (-x.1 - 2 * omega * x.2, 2 * omega * x.1 - x.2) := by
  rfl

/-- Explicit inverse of the Hopf spectral state derivative. -/
def hopfSpectralStateLinearizationInverse (omega : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let den := 1 + 4 * omega ^ 2
  LinearMap.toContinuousLinearMap
    { toFun := fun y =>
        ((-y.1 + 2 * omega * y.2) / den,
          (-2 * omega * y.1 - y.2) / den)
      map_add' := by
        intro x y
        ext <;> dsimp [den] <;> ring
      map_smul' := by
        intro c x
        ext <;> dsimp [den] <;> ring }

@[simp] theorem hopfSpectralStateLinearizationInverse_apply
    (omega : ℝ) (y : ℝ × ℝ) :
    hopfSpectralStateLinearizationInverse omega y =
      ((-y.1 + 2 * omega * y.2) / (1 + 4 * omega ^ 2),
        (-2 * omega * y.1 - y.2) / (1 + 4 * omega ^ 2)) := by
  rfl

theorem hopfSpectralStateLinearization_isInvertible (omega : ℝ) :
    (hopfSpectralStateLinearization omega).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := hopfSpectralStateLinearizationInverse omega)
  · apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,
      hopfSpectralStateLinearization_apply,
      hopfSpectralStateLinearizationInverse_apply]
    have hden : 1 + 4 * omega ^ 2 ≠ 0 := by positivity
    ext <;> dsimp <;> field_simp [hden] <;> ring
  · apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,
      hopfSpectralStateLinearization_apply,
      hopfSpectralStateLinearizationInverse_apply]
    have hden : 1 + 4 * omega ^ 2 ≠ 0 := by positivity
    ext <;> dsimp <;> field_simp [hden] <;> ring

/-- The real spectral equations.  Here `tau` is the sum of the two conjugate
`theta` roots and `rho` is the positive quantity `sqrt (-discriminant)`.
The selected root has negative `theta` imaginary part. -/
def hopfSpectralEquation (tau rho : ℝ → ℝ) :
    ℝ × (ℝ × ℝ) → (ℝ × ℝ) :=
  fun qso =>
    let q := qso.1
    let sigma := qso.2.1
    let omega := qso.2.2
    (sigma ^ 2 - sigma - omega ^ 2 - tau q / 2,
      omega * (2 * sigma - 1) + rho q / 2)

theorem hopfSpectralEquation_analyticAt
    (tau rho : ℝ → ℝ) (omega₀ : ℝ)
    (htau : AnalyticAt ℝ tau 0) (hrho : AnalyticAt ℝ rho 0) :
    AnalyticAt ℝ (hopfSpectralEquation tau rho)
      ((0 : ℝ), ((0 : ℝ), omega₀)) := by
  let base : ℝ × (ℝ × ℝ) := (0, (0, omega₀))
  have hq : AnalyticAt ℝ (fun qso : ℝ × (ℝ × ℝ) => qso.1) base :=
    analyticAt_fst
  have hso : AnalyticAt ℝ (fun qso : ℝ × (ℝ × ℝ) => qso.2) base :=
    analyticAt_snd
  have hsigma : AnalyticAt ℝ
      (fun qso : ℝ × (ℝ × ℝ) => qso.2.1) base :=
    analyticAt_fst.comp hso
  have homega : AnalyticAt ℝ
      (fun qso : ℝ × (ℝ × ℝ) => qso.2.2) base :=
    analyticAt_snd.comp hso
  have htau' : AnalyticAt ℝ
      (fun qso : ℝ × (ℝ × ℝ) => tau qso.1) base :=
    htau.comp (f := fun qso : ℝ × (ℝ × ℝ) => qso.1) hq
  have hrho' : AnalyticAt ℝ
      (fun qso : ℝ × (ℝ × ℝ) => rho qso.1) base :=
    hrho.comp (f := fun qso : ℝ × (ℝ × ℝ) => qso.1) hq
  have htauDiv : AnalyticAt ℝ
      (fun qso : ℝ × (ℝ × ℝ) => tau qso.1 / (2 : ℝ)) base :=
    htau'.div_const
  have hrhoDiv : AnalyticAt ℝ
      (fun qso : ℝ × (ℝ × ℝ) => rho qso.1 / (2 : ℝ)) base :=
    hrho'.div_const
  have htwoSigma : AnalyticAt ℝ
      (fun qso : ℝ × (ℝ × ℝ) => 2 * qso.2.1) base :=
    analyticAt_const.mul hsigma
  have hfirst : AnalyticAt ℝ
      (fun qso : ℝ × (ℝ × ℝ) =>
        qso.2.1 * qso.2.1 - qso.2.1 - qso.2.2 * qso.2.2 -
          tau qso.1 / 2) base :=
    (((hsigma.mul hsigma).sub hsigma).sub (homega.mul homega)).sub htauDiv
  have hsecond : AnalyticAt ℝ
      (fun qso : ℝ × (ℝ × ℝ) =>
        qso.2.2 * (2 * qso.2.1 - 1) + rho qso.1 / 2) base :=
    (homega.mul (htwoSigma.sub analyticAt_const)).add hrhoDiv
  change AnalyticAt ℝ
    (fun qso : ℝ × (ℝ × ℝ) =>
      (qso.2.1 ^ 2 - qso.2.1 - qso.2.2 ^ 2 - tau qso.1 / 2,
        qso.2.2 * (2 * qso.2.1 - 1) + rho qso.1 / 2)) base
  simpa only [pow_two] using hfirst.prod hsecond

@[simp] theorem hopfSpectralEquation_base
    (tau rho : ℝ → ℝ) (omega₀ : ℝ)
    (htau : tau 0 = -2 * omega₀ ^ 2)
    (hrho : rho 0 = 2 * omega₀) :
    hopfSpectralEquation tau rho (0, (0, omega₀)) = 0 := by
  simp [hopfSpectralEquation, htau, hrho]
  ring

theorem hopfSpectralEquation_hasFDerivAt_state
    (tau rho : ℝ → ℝ) (omega₀ : ℝ) :
    HasFDerivAt
      (fun so : ℝ × ℝ => hopfSpectralEquation tau rho (0, so))
      (hopfSpectralStateLinearization omega₀) (0, omega₀) := by
  let base : ℝ × ℝ := (0, omega₀)
  have hsigma : HasFDerivAt (fun so : ℝ × ℝ => so.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) base := hasFDerivAt_fst
  have homega : HasFDerivAt (fun so : ℝ × ℝ => so.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) base := hasFDerivAt_snd
  have hfirst := (((hsigma.mul hsigma).sub hsigma).sub
    (homega.mul homega)).sub_const (tau 0 / 2)
  have hsecond := (homega.mul
    ((hsigma.const_mul 2).sub_const 1)).add_const (rho 0 / 2)
  have hpair := hfirst.prodMk hsecond
  have hpair' : HasFDerivAt
      (fun so : ℝ × ℝ =>
        (so.1 * so.1 - so.1 - so.2 * so.2 - tau 0 / 2,
          so.2 * (2 * so.1 - 1) + rho 0 / 2))
      (hopfSpectralStateLinearization omega₀) base := by
    apply hpair.congr_fderiv
    apply ContinuousLinearMap.ext
    intro x
    simp [hopfSpectralStateLinearization, base]
    constructor <;> ring
  simpa only [hopfSpectralEquation, pow_two, base] using hpair'

theorem hopfSpectralEquation_state_fderiv
    (tau rho : ℝ → ℝ) (omega₀ : ℝ)
    (hDiff : DifferentiableAt ℝ (hopfSpectralEquation tau rho)
      (0, (0, omega₀))) :
    fderiv ℝ (hopfSpectralEquation tau rho) (0, (0, omega₀)) ∘L
        ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      hopfSpectralStateLinearization omega₀ := by
  have hins : HasFDerivAt (fun so : ℝ × ℝ => ((0 : ℝ), so))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (0, omega₀) := by
    exact (hasFDerivAt_const (x := (0, omega₀)) (c := (0 : ℝ))).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (0, omega₀))
  have hchain := hDiff.hasFDerivAt.comp (0, omega₀) hins
  exact hchain.unique (hopfSpectralEquation_hasFDerivAt_state tau rho omega₀)

theorem hopfSpectralEquation_state_isInvertible
    (tau rho : ℝ → ℝ) (omega₀ : ℝ)
    (htau : AnalyticAt ℝ tau 0) (hrho : AnalyticAt ℝ rho 0) :
    (fderiv ℝ (hopfSpectralEquation tau rho) (0, (0, omega₀)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
  rw [hopfSpectralEquation_state_fderiv tau rho omega₀
    (hopfSpectralEquation_analyticAt tau rho omega₀ htau hrho).differentiableAt]
  exact hopfSpectralStateLinearization_isInvertible omega₀

/-- The two real spectral equations admit an analytic local root branch
through every pure imaginary base root. -/
theorem exists_analytic_hopfSpectralBranch
    (tau rho : ℝ → ℝ) (omega₀ : ℝ)
    (htau : AnalyticAt ℝ tau 0) (hrho : AnalyticAt ℝ rho 0)
    (htau₀ : tau 0 = -2 * omega₀ ^ 2)
    (hrho₀ : rho 0 = 2 * omega₀) :
    ∃ sigma omega : ℝ → ℝ,
      sigma 0 = 0 ∧ omega 0 = omega₀ ∧
      AnalyticAt ℝ sigma 0 ∧ AnalyticAt ℝ omega 0 ∧
      ∀ᶠ q in nhds 0,
        hopfSpectralEquation tau rho (q, (sigma q, omega q)) = 0 := by
  let base : ℝ × (ℝ × ℝ) := (0, (0, omega₀))
  let hf : AnalyticAt ℝ (hopfSpectralEquation tau rho) base :=
    hopfSpectralEquation_analyticAt tau rho omega₀ htau hrho
  let hinv := hopfSpectralEquation_state_isInvertible
    tau rho omega₀ htau hrho
  let branch : ℝ → (ℝ × ℝ) :=
    hf.hasStrictFDerivAt.implicitFunctionOfProdDomain hinv
  have hbranchAnalytic : AnalyticAt ℝ branch 0 := by
    exact AnalyticAt.implicitFunctionOfProdDomain hf hinv
  have hbranchTend : Tendsto branch (nhds 0) (nhds (0, omega₀)) := by
    simpa only [branch, base] using
      hf.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain hinv
  have hbranch₀ : branch 0 = (0, omega₀) :=
    eq_of_tendsto_nhds hbranchTend
  have heq :=
    hf.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain hinv
  have hzero : hopfSpectralEquation tau rho base = 0 := by
    simpa only [base] using
      hopfSpectralEquation_base tau rho omega₀ htau₀ hrho₀
  let sigma : ℝ → ℝ := fun q => (branch q).1
  let omega : ℝ → ℝ := fun q => (branch q).2
  have hsigmaAnalytic : AnalyticAt ℝ sigma 0 := by
    exact analyticAt_fst.comp (f := branch) hbranchAnalytic
  have homegaAnalytic : AnalyticAt ℝ omega 0 := by
    exact analyticAt_snd.comp (f := branch) hbranchAnalytic
  refine ⟨sigma, omega, ?_, ?_, hsigmaAnalytic, homegaAnalytic, ?_⟩
  · simpa only [sigma, hbranch₀]
  · simpa only [omega, hbranch₀]
  · filter_upwards [heq] with q hq
    change hopfSpectralEquation tau rho (q, branch q) = 0
    simpa only [hzero] using hq

/-- The Hopf functional expressed in terms of the real spectral root. -/
def hopfSpectralCrossingExpression
    (sigma omega : ℝ → ℝ) (q : ℝ) : ℝ :=
  sigma q ^ 2 - sigma q - omega q ^ 2 +
    (omega q * (2 * sigma q - 1)) ^ 2

/-- At a pure imaginary root, differentiating the Hopf functional cancels
the imaginary-frequency derivative and isolates the real-part derivative. -/
theorem hopfSpectralCrossingExpression_hasDerivAt
    (sigma omega : ℝ → ℝ) (omega₀ dsigma domega : ℝ)
    (hsigma : HasDerivAt sigma dsigma 0)
    (homega : HasDerivAt omega domega 0)
    (hsigma₀ : sigma 0 = 0) (homega₀ : omega 0 = omega₀) :
    HasDerivAt (hopfSpectralCrossingExpression sigma omega)
      (-(1 + 4 * omega₀ ^ 2) * dsigma) 0 := by
  have ha : HasDerivAt
      (fun q => sigma q * sigma q - sigma q - omega q * omega q)
      ((dsigma * sigma 0 + sigma 0 * dsigma) - dsigma -
        (domega * omega 0 + omega 0 * domega)) 0 :=
    ((hsigma.mul hsigma).sub hsigma).sub (homega.mul homega)
  have hb : HasDerivAt
      (fun q => omega q * (2 * sigma q - 1))
      (domega * (2 * sigma 0 - 1) + omega 0 * (2 * dsigma)) 0 :=
    homega.mul ((hsigma.const_mul 2).sub_const 1)
  have htotal := ha.add (hb.mul hb)
  have hfun : hopfSpectralCrossingExpression sigma omega =
      (fun q => sigma q * sigma q - sigma q - omega q * omega q) +
        (fun q => omega q * (2 * sigma q - 1)) *
          (fun q => omega q * (2 * sigma q - 1)) := by
    funext q
    simp only [hopfSpectralCrossingExpression, Pi.add_apply, Pi.mul_apply]
    ring
  rw [hfun]
  apply htotal.congr_deriv
  rw [hsigma₀, homega₀]
  ring

/-- Consequently, the derivative of the real part is the standard crossing
quotient `-H'/(1+4 omega^2)`. -/
theorem realHopfSpectral_realPartDeriv_eq_crossingQuotient
    (H sigma omega : ℝ → ℝ) (omega₀ dH dsigma domega : ℝ)
    (hH : HasDerivAt H dH 0)
    (hsigma : HasDerivAt sigma dsigma 0)
    (homega : HasDerivAt omega domega 0)
    (hsigma₀ : sigma 0 = 0) (homega₀ : omega 0 = omega₀)
    (hformula : H =ᶠ[nhds 0]
      hopfSpectralCrossingExpression sigma omega) :
    dsigma = -dH / (1 + 4 * omega₀ ^ 2) := by
  have hExpr := hopfSpectralCrossingExpression_hasDerivAt
    sigma omega omega₀ dsigma domega hsigma homega hsigma₀ homega₀
  have hExprAsH : HasDerivAt H (-(1 + 4 * omega₀ ^ 2) * dsigma) 0 :=
    hExpr.congr_of_eventuallyEq hformula
  have hderiv : dH = -(1 + 4 * omega₀ ^ 2) * dsigma :=
    hH.unique hExprAsH
  have hden : 1 + 4 * omega₀ ^ 2 ≠ 0 := by positivity
  apply (eq_div_iff hden).2
  rw [hderiv]
  ring

end

end ProofProject
