module

public import RestartedCG.QuarticCrossingStatement
public import RestartedCG.QuarticReduced
public import ProofProject.RestartFourCenteredRealHopfBranch

@[expose] public section


/-! The differentiable eigenvalue branch and its crossing speed follow the seven-dimensional
eigenvalue calculation of Colbrook, Stepaniants and Townsend. The additional real root at 1
cancels from the polynomial equation. -/

namespace RestartedCG

open ProofProject Polynomial Matrix Filter

theorem quarticReducedCrossing : quarticReducedCrossingStatement := by
  intro d hd
  rcases restartFour_exists_centeredRealHopfBranchData hd with ⟨B⟩
  refine ⟨B.sigma, B.omega, B.dsigma, B.domega, B.sigma_zero, B.omega_zero,
    B.sigma_hasDerivAt, B.omega_hasDerivAt, ?_, ?_⟩
  · rw [B.dsigma_eq_crossingSpeed]
    exact (quarticReducedAtHopf d hd).2.2.2
  have hAeq := globalCenteredRestartFourStateFDeriv_eventuallyEq_scalarJacobian hd
  have hphase : Tendsto (fun mu : ℝ ↦ d.qStar + mu) (nhds 0) (nhds d.qStar) := by
    simpa using (tendsto_const_nhds (x := d.qStar)).add
      (tendsto_id : Tendsto (fun mu : ℝ ↦ mu) (nhds 0) (nhds 0))
  have hq := hphase.eventually (restartFour_eventually_parameter_mem hd)
  have hω : ∀ᶠ mu in nhds 0, B.omega mu ≠ 0 := by
    apply B.omega_hasDerivAt.continuousAt.eventually_ne
    rw [B.omega_zero]
    exact (restartFourOmegaStar_pos hd).ne'
  filter_upwards [hAeq, hq, hω, B.pair_eventually_nonzero,
    B.u_eventually_eigenpair, B.v_eventually_eigenpair,
    restartFourScalarJacobian_shifted_eventually_charpoly hd] with mu hA hq hω hnonzero hu hv hchar
  let q := d.qStar + mu
  let z : ℂ := (B.sigma mu : ℂ) + (B.omega mu : ℂ) * Complex.I
  have hu' : (restartFourScalarJacobian d q).mulVec (B.u mu) =
      B.sigma mu • B.u mu - B.omega mu • B.v mu := by
    change (parameterizedStateFDeriv
      (globalCenteredAnalyticHopfField (restartFourAnalyticVisibleHopfFamilySeed d hd))) mu
        (B.u mu) = _ at hu
    rw [hA] at hu
    simpa only [q, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using hu
  have hv' : (restartFourScalarJacobian d q).mulVec (B.v mu) =
      B.omega mu • B.u mu + B.sigma mu • B.v mu := by
    change (parameterizedStateFDeriv
      (globalCenteredAnalyticHopfField (restartFourAnalyticVisibleHopfFamilySeed d hd))) mu
        (B.v mu) = _ at hv
    rw [hA] at hv
    simpa only [q, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using hv
  have hroot :
      ((restartFourScalarJacobian d q).map Complex.ofRealHom).charpoly.IsRoot z :=
    complex_charpoly_isRoot_of_realHopfPair _ _ _ _ _ hnonzero hu' hv'
  have hfactor :
      (restartFourScalarJacobian d q).charpoly =
        (X - 1) * (quarticReducedLinearization d q).charpoly := by
    rw [show (restartFourScalarJacobian d q).charpoly = _ from hchar, quarticReducedCharpoly d q hd hq]
    simp only [restartFourExpectedCharpoly, C_1]
    ring
  rw [Matrix.charpoly_map, hfactor, Polynomial.map_mul, Polynomial.IsRoot, eval_mul] at hroot
  change ((quarticReducedLinearization d q).map Complex.ofRealHom).charpoly.IsRoot z
  rw [Matrix.charpoly_map, Polynomial.IsRoot]
  apply (mul_eq_zero.mp hroot).resolve_left
  intro hz
  apply hω
  have him := congrArg Complex.im hz
  simpa [z] using him

end RestartedCG

#print axioms RestartedCG.quarticReducedCrossing
