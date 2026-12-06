module

public import ProofProject.RealHopfExponentialBranch

@[expose] public section


/-!
# The return-map parameter column from a varying Hopf pair

This module combines the local exponential representation of the exact
Picard return with the differentiated real Hopf profile.  It identifies the
parameter shooting column modulo `range (R-I)` without differentiating a
matrix exponential explicitly.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- A differentiable local real Hopf eigenpair gives the exact parameter
column formula.  The eigenvector derivative contributes only an element of
the range of the base return defect. -/
theorem fullStepReturnParameterLinearization_parameter_eq_hopfDrift_sub_range
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (T : ℝ)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0)
    (sigma omega : ℝ → ℝ) (u v : ℝ → E)
    (u₀ v₀ du dv : E) (dsigma domega omega₀ : ℝ)
    (hsigma : HasDerivAt sigma dsigma 0)
    (homega : HasDerivAt omega domega 0)
    (hu : HasDerivAt u du 0) (hv : HasDerivAt v dv 0)
    (hsigma₀ : sigma 0 = 0) (homega₀ : omega 0 = omega₀)
    (hu₀ : u 0 = u₀) (hv₀ : v 0 = v₀)
    (hcos : Real.cos (omega₀ * T) = 1)
    (hsin : Real.sin (omega₀ * T) = 0)
    (huPair : ∀ᶠ q in nhds 0,
      fderiv ℝ (fun x : E ↦ G (q, x)) 0 (u q) =
        sigma q • u q - omega q • v q)
    (hvPair : ∀ᶠ q in nhds 0,
      fderiv ℝ (fun x : E ↦ G (q, x)) 0 (v q) =
        omega q • u q + sigma q • v q) :
    fullStepReturnParameterLinearization G hG hzero T v₀ (1, 0) =
      (T * dsigma) • v₀ + (T * domega) • u₀ -
        (fullStepReturnLinearization G hG hzero T - 1) dv := by
  let Rfamily : ℝ → (E →L[ℝ] E) := fun q =>
    fullStepReturnLinearizationAt G hG hzero T (q, T)
  have hinsert : HasDerivAt (fun q : ℝ => (q, T)) ((1, 0) : ℝ × ℝ) 0 := by
    exact (hasDerivAt_id (x := (0 : ℝ))).prodMk
      (hasDerivAt_const (x := (0 : ℝ)) (c := T))
  have hreturnDiff : DifferentiableAt ℝ Rfamily 0 := by
    exact ((fullStepReturnLinearizationAt_contDiff G hG hzero T).differentiable
      (by norm_num) (0, T)).comp 0 hinsert.differentiableAt
  have hreturn :
      (fun q : ℝ => Rfamily q (v q)) =ᶠ[nhds 0]
        realHopfReturnProfile T sigma omega u v := by
    have hinsertTend : Tendsto (fun q : ℝ => (q, T))
        (nhds 0) (nhds (0, T)) := hinsert.continuousAt
    have hflow := hinsertTend.eventually
      (fullStepReturnLinearizationAt_eventuallyEq_linearFlowExponential
        G hG hzero T hface)
    filter_upwards [hflow, huPair, hvPair] with q hflowq huq hvq
    change Rfamily q (v q) =
      Real.exp (sigma q * T) •
        (Real.cos (omega q * T) • v q +
          Real.sin (omega q * T) • u q)
    rw [show Rfamily q =
        linearFlowExponential
          (fderiv ℝ (fun x : E ↦ G (q, x)) 0) T by
      simpa only [Rfamily] using hflowq]
    exact linearFlowExponential_apply_of_realHopfPair
      (fderiv ℝ (fun x : E ↦ G (q, x)) 0)
      (sigma q) T (omega q) (u q) (v q) huq hvq
  have hcolumn := returnParameterColumn_eq_hopfDrift_sub_range
    Rfamily T 0 omega₀ dsigma domega sigma omega u v u₀ v₀ du dv
      hreturnDiff hsigma homega hu hv hsigma₀ homega₀ hu₀ hv₀ rfl
      hcos hsin hreturn
  have hchain : HasDerivAt Rfamily
      (fderiv ℝ (fullStepReturnLinearizationAt G hG hzero T) (0, T)
        ((1, 0) : ℝ × ℝ)) 0 := by
    simpa only [Rfamily, Function.comp_def] using
      ((fullStepReturnLinearizationAt_contDiff G hG hzero T).differentiable
        (by norm_num) (0, T)).hasFDerivAt.comp_hasDerivAt 0 hinsert
  have hderiv : deriv Rfamily 0 =
      fderiv ℝ (fullStepReturnLinearizationAt G hG hzero T) (0, T)
        ((1, 0) : ℝ × ℝ) := hchain.deriv
  change fderiv ℝ (fullStepReturnLinearizationAt G hG hzero T) (0, T)
      ((1, 0) : ℝ × ℝ) v₀ = _
  rw [← hderiv]
  dsimp only [Rfamily] at hcolumn
  simpa only [fullStepReturnLinearizationAt_base] using hcolumn

/-- At a full rotation, the period shooting column is exactly the first
member of the real Hopf pair, scaled by its frequency. -/
theorem fullStepReturnParameterLinearization_period_eq_hopfFirst
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (T omega₀ : ℝ)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0)
    (u₀ v₀ : E)
    (hu₀ : fderiv ℝ (fun x : E ↦ G (0, x)) 0 u₀ =
      -(omega₀ • v₀))
    (hv₀ : fderiv ℝ (fun x : E ↦ G (0, x)) 0 v₀ =
      omega₀ • u₀)
    (hcos : Real.cos (omega₀ * T) = 1)
    (hsin : Real.sin (omega₀ * T) = 0) :
    fullStepReturnParameterLinearization G hG hzero T v₀ (0, 1) =
      omega₀ • u₀ := by
  let A : E →L[ℝ] E := fderiv ℝ (fun x : E ↦ G (0, x)) 0
  have huPair : A u₀ = (0 : ℝ) • u₀ - omega₀ • v₀ := by
    simpa only [A, zero_smul, zero_sub] using hu₀
  have hvPair : A v₀ = omega₀ • u₀ + (0 : ℝ) • v₀ := by
    simpa only [A, zero_smul, add_zero] using hv₀
  have hflow := linearFlowExponential_apply_of_realHopfPair
    A 0 T omega₀ u₀ v₀ huPair hvPair
  have hflowFixed : linearFlowExponential A T v₀ = v₀ := by
    rw [hflow, zero_mul, Real.exp_zero, one_smul, hcos, hsin,
      one_smul, zero_smul, add_zero]
  rw [fullStepReturnParameterLinearization_period_apply
    G hG hzero T hface v₀ 1]
  simp only [one_smul, A] at hflowFixed ⊢
  rw [hflowFixed]
  exact hv₀

end

end ProofProject
