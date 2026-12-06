module

public import RestartedCG.QuarticExampleScalarEigenbranchStatement
public import ProofProject.RestartFourCenteredRealHopfBranch
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


namespace ForsytheCG

open ProofProject Filter
open scoped Topology

theorem prescribedScalarEigenbranch : PrescribedScalarEigenbranch := by
  intro d hd
  obtain ⟨b⟩ := restartFour_exists_centeredRealHopfBranchData hd
  let z (μ : ℝ) (j : Fin 7) : ℂ := (b.u μ j : ℂ) + Complex.I * (b.v μ j : ℂ)
  let dz (j : Fin 7) : ℂ := (b.du j : ℂ) + Complex.I * (b.dv j : ℂ)
  let v (μ : ℝ) : PrescribedComplexState := WithLp.toLp 2 (z μ)
  let dv : PrescribedComplexState := WithLp.toLp 2 dz
  let lam (μ : ℝ) : ℂ := (b.sigma μ : ℂ) + (b.omega μ : ℂ) * Complex.I
  have hz : HasDerivAt z dz 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    have hu := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mp b.u_hasDerivAt j)
    have hv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mp b.v_hasDerivAt j)
    exact hu.add (hv.const_mul Complex.I)
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 ↦ ℂ)).symm
  have hv : HasDerivAt v dv 0 := T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hz
  have hAeq : restartFourGlobalCenteredStateOperatorFamily d hd =ᶠ[𝓝 (0 : ℝ)] fun μ ↦
      ((restartFourScalarJacobian d (d.qStar + μ)).toLin').toContinuousLinearMap :=
    globalCenteredRestartFourStateFDeriv_eventuallyEq_scalarJacobian hd
  have hEigen : ∀ᶠ μ in 𝓝 (0 : ℝ), prescribedScalarJacobian d (d.qStar + μ) (v μ) = lam μ • v μ := by
    filter_upwards [hAeq, b.u_eventually_eigenpair, b.v_eventually_eigenpair] with μ hA hu hv'
    let A := restartFourScalarJacobian d (d.qStar + μ)
    rw [hA] at hu hv'
    change A.mulVec (b.u μ) = _ at hu
    change A.mulVec (b.v μ) = _ at hv'
    apply WithLp.ofLp_injective 2
    funext j
    change ((A.map Complex.ofRealHom).mulVec (z μ)) j = lam μ * z μ j
    apply Complex.ext
    · simpa [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, Complex.mul_im, z, lam]
        using congrFun hu j
    · simpa [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im, Complex.mul_re, z, lam,
        add_comm] using congrFun hv' j
  let c := z 0 0
  have hc : c ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    have hu0 : b.u₀ 0 = 0 := by simpa [c, z, Complex.mul_re, b.u_zero] using hre
    have hv0 : b.v₀ 0 = 0 := by simpa [c, z, Complex.mul_im, b.v_zero] using him
    exact b.base_visible.elim (fun hu ↦ hu hu0) (fun hv0ne ↦ hv0ne hv0)
  let V (μ : ℝ) := c⁻¹ • v μ
  refine ⟨b.sigma, b.omega, V, b.dsigma, b.domega, c⁻¹ • dv, b.sigma_zero, b.omega_zero,
    b.sigma_hasDerivAt, b.omega_hasDerivAt, hv.const_smul c⁻¹,
    b.dsigma_eq_crossingSpeed, ?_, ?_⟩
  · change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc
  · filter_upwards [hEigen] with μ hμ
    change prescribedScalarJacobian d (d.qStar + μ) (c⁻¹ • v μ) = lam μ • (c⁻¹ • v μ)
    rw [map_smul, hμ, smul_comm]

end ForsytheCG

#print axioms ForsytheCG.prescribedScalarEigenbranch
