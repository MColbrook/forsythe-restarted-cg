module

public import ProofProject.RestartFourEndpointSpectralBounds

@[expose] public section


/-!
# Left-endpoint trace, discriminant, and Hopf assembly

All high-degree rational work has already been isolated in the fifteen cell
lemmas.  The retained computation here is only the small spectral-cell DAG.
-/

namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourLeft_spectralAssembly_raw :
    ∀ n0 ∈ Icc (-664.6572048908460 : ℝ) (-664.6572048908457 : ℝ),
    ∀ n1 ∈ Icc (0.0770325095801181 : ℝ) (0.0770325095801184 : ℝ),
    ∀ dn0 ∈ Icc (559.9357547912670 : ℝ) (559.9357547912680 : ℝ),
    ∀ dn1 ∈ Icc (0.1982059566926241 : ℝ) (0.1982059566926245 : ℝ),
    ∀ t00 ∈ Icc
      (-202764.0688260586834773 : ℝ) (-202764.0688260585574919 : ℝ),
    ∀ t01 ∈ Icc (30.252230487522805 : ℝ) (30.252230487522824 : ℝ),
    ∀ t10 ∈ Icc (245367.2076813542 : ℝ) (245367.2076813546 : ℝ),
    ∀ t11 ∈ Icc (-21.6853346162471 : ℝ) (-21.6853346162467 : ℝ),
    ∀ ta00 ∈ Icc (-54080.613022166 : ℝ) (-54080.613022163 : ℝ),
    ∀ ta01 ∈ Icc (-21.200651802194 : ℝ) (-21.200651802192 : ℝ),
    ∀ ta10 ∈ Icc (311467.69820622 : ℝ) (311467.69820624 : ℝ),
    ∀ ta11 ∈ Icc (2.04989805702 : ℝ) (2.04989805704 : ℝ),
    ∀ kappa ∈ Icc (-125.353057746707 : ℝ) (-125.353057746706 : ℝ),
    ∀ ell0 ∈ Icc (46.900326769195 : ℝ) (46.900326769196 : ℝ),
    ∀ ell1 ∈ Icc (-65.348787380502 : ℝ) (-65.348787380501 : ℝ),
    restartFourTraceFromSpectralCellsArithmetic
        n0 n1 dn0 dn1 t00 t01 t10 t11
        ta00 ta01 ta10 ta11 kappa ell0 ell1 ∈
      Icc (-27.713676604 : ℝ) (-27.713676602 : ℝ) ∧
    restartFourDiscriminantFromSpectralCellsArithmetic
        n0 n1 dn0 dn1 t00 t01 t10 t11
        ta00 ta01 ta10 ta11 kappa ell0 ell1 ∈
      Icc (-55.427353207 : ℝ) (-55.427353204 : ℝ) ∧
    restartFourHopfFromSpectralCellsArithmetic
        n0 n1 dn0 dn1 t00 t01 t10 t11
        ta00 ta01 ta10 ta11 kappa ell0 ell1 ∈
      Icc (-0.00000000013 : ℝ) (-0.00000000008 : ℝ) := by
  intro n0 hn0 n1 hn1 dn0 hdn0 dn1 hdn1
    t00 ht00 t01 ht01 t10 ht10 t11 ht11
    ta00 hta00 ta01 hta01 ta10 hta10 ta11 hta11
    kappa hkappa ell0 hell0 ell1 hell1
  constructor
  · revert n0 n1 dn0 dn1 t00 t01 t10 t11
      ta00 ta01 ta10 ta11 kappa ell0 ell1
    simp only [restartFourTraceFromSpectralCellsArithmetic,
      restartFourAmplitudeZeroFromSpectralCellsArithmetic,
      restartFourAmplitudeOneFromSpectralCellsArithmetic]
    set_option leancert.trust "kernel" in checked_multivariate_mem
  constructor
  · revert n0 n1 dn0 dn1 t00 t01 t10 t11
      ta00 ta01 ta10 ta11 kappa ell0 ell1
    simp only [restartFourDiscriminantFromSpectralCellsArithmetic,
      restartFourTraceFromSpectralCellsArithmetic,
      restartFourConstantFromSpectralCellsArithmetic,
      restartFourAmplitudeZeroFromSpectralCellsArithmetic,
      restartFourAmplitudeOneFromSpectralCellsArithmetic]
    set_option leancert.trust "kernel" in checked_multivariate_mem
  · revert n0 n1 dn0 dn1 t00 t01 t10 t11
      ta00 ta01 ta10 ta11 kappa ell0 ell1
    simp only [restartFourHopfFromSpectralCellsArithmetic,
      restartFourDiscriminantFromSpectralCellsArithmetic,
      restartFourTraceFromSpectralCellsArithmetic,
      restartFourConstantFromSpectralCellsArithmetic,
      restartFourAmplitudeZeroFromSpectralCellsArithmetic,
      restartFourAmplitudeOneFromSpectralCellsArithmetic]
    set_option leancert.trust "kernel" in checked_multivariate_mem

private theorem restartFourLeft_spectralAssembly_certified
    (hb : RestartFourCriticalAlphaBounds) :
    let q := restartFourQLowerEndpoint
    let a := restartFourCriticalAlpha hb q
    let h0 := restartFourMinusRootBranch q 2
    let h1 := restartFourMinusRootBranch q 5
    let x0 := restartFourExternalScalar q 0
    let x1 := restartFourExternalScalar q 1
    restartFourTraceReducedArithmetic q a h0 h1 x0 x1 ∈
        Icc (-27.713676604 : ℝ) (-27.713676602 : ℝ) ∧
      restartFourDiscriminantReducedArithmetic q a h0 h1 x0 x1 ∈
        Icc (-55.427353207 : ℝ) (-55.427353204 : ℝ) ∧
      restartFourHopfReducedArithmetic q a h0 h1 x0 x1 ∈
        Icc (-0.00000000013 : ℝ) (-0.00000000008 : ℝ) := by
  dsimp only
  rw [restartFourTraceReduced_eq_spectralCells,
    restartFourDiscriminantReduced_eq_spectralCells,
    restartFourHopfReduced_eq_spectralCells]
  exact restartFourLeft_spectralAssembly_raw
    _ (restartFourLeft_normal0_certified hb)
    _ (restartFourLeft_normal1_certified hb)
    _ (restartFourLeft_normalAlpha0_certified hb)
    _ (restartFourLeft_normalAlpha1_certified hb)
    _ (restartFourLeft_tangent00_certified hb)
    _ (restartFourLeft_tangent01_certified hb)
    _ (restartFourLeft_tangent10_certified hb)
    _ (restartFourLeft_tangent11_certified hb)
    _ (restartFourLeft_tangentAlpha00_certified hb)
    _ (restartFourLeft_tangentAlpha01_certified hb)
    _ (restartFourLeft_tangentAlpha10_certified hb)
    _ (restartFourLeft_tangentAlpha11_certified hb)
    _ (restartFourLeft_kappa_certified hb)
    _ (restartFourLeft_ell0_certified hb)
    _ (restartFourLeft_ell1_certified hb)

theorem restartFourLeft_trace_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourThetaTrace (restartFourBranchBaseData hb)
        restartFourQLowerEndpoint ∈
      Icc (-27.713676604 : ℝ) (-27.713676602 : ℝ) := by
  rw [restartFourBranchThetaTrace_eq_reduced hb restartFourQLowerEndpoint_mem]
  exact (restartFourLeft_spectralAssembly_certified hb).1

theorem restartFourLeft_discriminant_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourThetaDiscriminant (restartFourBranchBaseData hb)
        restartFourQLowerEndpoint ∈
      Icc (-55.427353207 : ℝ) (-55.427353204 : ℝ) := by
  rw [restartFourBranchThetaDiscriminant_eq_reduced hb
    restartFourQLowerEndpoint_mem]
  exact (restartFourLeft_spectralAssembly_certified hb).2.1

theorem restartFourLeft_hopf_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourHopfFunctional (restartFourBranchBaseData hb)
        restartFourQLowerEndpoint ∈
      Icc (-0.00000000013 : ℝ) (-0.00000000008 : ℝ) := by
  rw [restartFourBranchHopfFunctional_eq_reduced hb
    restartFourQLowerEndpoint_mem]
  exact (restartFourLeft_spectralAssembly_certified hb).2.2

end

end ProofProject
