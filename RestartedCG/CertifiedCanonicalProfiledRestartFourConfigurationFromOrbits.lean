module

public import RestartedCG.CertifiedCanonicalProfiledRestartFourConfigurationFromOrbitsStatement
public import RestartedCG.PrescribedChebyshevSeed
public import RestartedCG.PrescribedParametricDiagonal

@[expose] public section


open ProofProject Filter NormedSpace
open scoped Topology

namespace ForsytheCG

theorem certifiedCanonicalProfiledRestartFourConfigurationFromOrbits : CertifiedCanonicalProfiledRestartFourConfigurationFromOrbits := by
  intro d identified C a E Z R center T₀ ε X ha profiles u q Ω T Gₑ G H Γ γ
    hProfiles hu hH hUnique hq hΩ hT₀ hT₁ hPeriodic hDeriv hFourier hShadow
  obtain ⟨X₀,Y₀,B,S,z,hX₀,hX,hY,hExp,hS,hComm,hWitness,hAdmissible,hAdmissibleUnique,hConverges,
    _,_,hWeightNonconvergent,hRegular,x,hPD,hx₀,hNorm,hCG,hNever,hResidual,hNZ,hSpectral,hNonconvergent⟩ :=
    hShadow
  let even := prescribedExactEvenWeights d q z
  let W := interleaveSequences even (fun k ↦ prescribedJointRawRestart (q,even k))
  let lam := fun i ↦ prescribedParametricNode i q
  let A := Matrix.diagonal lam
  let b := fun i ↦ Real.sqrt (even 0 i)
  let p := fun k ↦ prescribedJointResidualPolynomial q (W k)
  let r := polynomialResidualOrbit lam (even 0) p
  have hResidual' (k : ℕ) : residual A b (x k) = r k := hResidual k
  have hNonzero (k : ℕ) (i : Fin 8) : r k i ≠ 0 := by
    rw [← hResidual' k]
    exact hNZ k i
  have hSquared (k : ℕ) : normalizedSquaredWeight (r k) = W k := by
    have hSum : 0 < ∑ i : Fin 8, (r k i)^2 := by
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (r k i))
        ⟨0,Finset.mem_univ _,sq_pos_of_ne_zero (hNonzero k 0)⟩
    have h := hSpectral k
    change spectralWeight (normalizedResidual A b (x k)) = W k at h
    rw [normalizedResidual,hResidual' k,spectralWeight_normalized_eq_normalizedSquaredWeight _ hSum] at h
    exact h
  obtain ⟨hRoots,hInj,hRange,_⟩ := prescribedParametricDiagonal q hq
  refine ⟨C,a,ha,profiles,u,hProfiles,hu,hH,hUnique,hq,hΩ,hT₀,hT₁,hPeriodic,hDeriv,hFourier,
    X₀,Y₀,B,S,z,hX₀,hX,hY,hExp,hS,hComm,hWitness,hAdmissible,hAdmissibleUnique,hConverges,
    hRoots,hInj,hRange,x,hPD,hx₀,hNorm,hCG,hNever,hResidual,hNZ,hSpectral,hNonconvergent,?_⟩
  intro m hm
  exact prescribedChebyshevSeed q even m hm hInj hRange hRegular hNonzero hSquared hWeightNonconvergent

end ForsytheCG
