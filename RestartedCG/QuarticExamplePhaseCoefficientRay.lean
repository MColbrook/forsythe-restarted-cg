module

public import RestartedCG.QuarticExamplePhaseCoefficientRayStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 700000 in
theorem prescribedPhaseCoefficientRay : PrescribedPhaseCoefficientRay := by
  intro d hd q z a c₀ ψ y₀ n inv hFactor hξ hDet hInv
  have hY₀ : y₀ = (a, ![0,restartFourC,(restartFourH d q).coeff 0,(restartFourH d q).coeff 1]) :=
    restartFourPhaseCoordinateMap_base hFactor hξ hDet
  let line := fun t : ℝ ↦ y₀ + t • ((0 : ℝ),n)
  have hline : HasDerivAt line (0,n) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ),n)).const_add y₀)
    simpa [line,id] using h
  have hline₀ : line 0 = y₀ := by simp [line]
  have hP (t : ℝ) :
      restartFourIntrinsicPhaseState (restartFourCurrentIntrinsicScalarToRawState d q
        (restartFourCurrentRescaledPhysicalPoint d ((q,z),t)).2) = line t := by
    unfold line
    rw [hY₀]
    apply Prod.ext
    · simp [restartFourIntrinsicPhaseState, restartFourCurrentIntrinsicScalarToRawState,
        restartFourCurrentRescaledPhysicalPoint, restartFourCurrentPhysicalWeightedScaleInput,
        restartFourCurrentQAFromOffset, restartFourCurrentRescaledWeightedInput, restartFourCurrentRescaledPassive,
        restartFourCurrentRescaledCoreDirection, restartFourCurrentRescaledExternalDirection,
        restartFourCurrentParametricPhysicalState, a, Prod.smul_mk, Prod.mk_add_mk]
    · funext i
      fin_cases i <;>
        simp [restartFourIntrinsicPhaseState, restartFourCurrentIntrinsicScalarToRawState,
          restartFourCurrentRescaledPhysicalPoint, restartFourCurrentPhysicalWeightedScaleInput,
          restartFourCurrentQAFromOffset, restartFourCurrentRescaledWeightedInput, restartFourCurrentRescaledPassive,
          restartFourCurrentRescaledCoreDirection, restartFourCurrentRescaledExternalDirection,
          restartFourCurrentParametricPhysicalState, prescribedScalarNormalDirection, n, a,
          Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hPath : prescribedScalarCoefficientRay hd (q,z) = inv ∘ line := by
    funext t
    exact congrArg inv (hP t)
  have hh := hInv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hline₀.symm
  rw [hPath]
  exact ⟨rfl,hh⟩

end ForsytheCG
