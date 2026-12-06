module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

/-- The first three time derivatives of an analytic function times t² at
the zero-scale point, with the factorial coefficients exposed. -/
theorem prescribedQuadraticFactorJets {m : ℝ → ℝ} (hm : AnalyticAt ℝ m 0) :
    let f := fun t : ℝ ↦ t ^ 2 * m t
    iteratedDeriv 1 f 0 = 0 ∧ iteratedDeriv 2 f 0 = 2 * m 0 ∧
      iteratedDeriv 3 f 0 = 6 * deriv m 0 := by
  intro f
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hm.eventually_analyticAt
  let U := Metric.ball (0 : ℝ) r
  have hU : IsOpen U := Metric.isOpen_ball
  have h0 : (0 : ℝ) ∈ U := Metric.mem_ball_self hr
  have hmU : AnalyticOnNhd ℝ m U := fun x hx ↦ h hx
  let d₁ := fun t : ℝ ↦ 2 * t * m t + t ^ 2 * deriv m t
  let d₂ := fun t : ℝ ↦ 2 * m t + 4 * t * deriv m t + t ^ 2 * deriv (deriv m) t
  have hh₁ (t : ℝ) (ht : t ∈ U) : deriv f t = d₁ t := by
    have h := ((hasDerivAt_id t).pow 2).mul (hmU t ht).differentiableAt.hasDerivAt
    have he : (id ^ 2 * m) = f := by funext u; rfl
    rw [← he]
    simpa [d₁, Pi.pow_apply, id] using h.deriv
  have hh₂ (t : ℝ) (ht : t ∈ U) : deriv (deriv f) t = d₂ t := by
    have h₀ := (hmU t ht).differentiableAt.hasDerivAt
    have h₁ := (hmU t ht).deriv.differentiableAt.hasDerivAt
    have hx := (((hasDerivAt_id t).const_mul 2).mul h₀).add (((hasDerivAt_id t).pow 2).mul h₁)
    have h : HasDerivAt d₁ (d₂ t) t := by
      apply hx.congr_deriv
      simp only [d₂, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
    have he : deriv f =ᶠ[𝓝 t] d₁ := by
      filter_upwards [hU.mem_nhds ht] with u hu
      exact hh₁ u hu
    exact (h.congr_of_eventuallyEq he).deriv
  have hh₃ : deriv (deriv (deriv f)) 0 = 6 * deriv m 0 := by
    have h₀ := hm.differentiableAt.hasDerivAt
    have h₁ := hm.deriv.differentiableAt.hasDerivAt
    have h₂ := hm.deriv.deriv.differentiableAt.hasDerivAt
    have hx := ((h₀.const_mul 2).add (((hasDerivAt_id (0 : ℝ)).const_mul 4).mul h₁)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul h₂)
    have h : HasDerivAt d₂ (6 * deriv m 0) 0 := by
      apply hx.congr_deriv
      simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one,
        mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      ring
    have he : deriv (deriv f) =ᶠ[𝓝 (0 : ℝ)] d₂ := by
      filter_upwards [hU.mem_nhds h0] with u hu
      exact hh₂ u hu
    exact (h.congr_of_eventuallyEq he).deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_one, hh₁ 0 h0]
    simp [d₁]
  · rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, hh₂ 0 h0]
    simp [d₂]
  · simpa only [show (3 : ℕ) = (1 + 1) + 1 by decide, iteratedDeriv_succ,
      iteratedDeriv_zero] using hh₃

end ForsytheCG
