module

public import RestartedCG.QuarticExamplePeriodicEvaluationCompatibilityStatement
public import RestartedCG.QuarticExampleUniformCoefficients

@[expose] public section


namespace ForsytheCG

set_option maxHeartbeats 800000 in
theorem prescribedPeriodicEvaluationCompatibility : PrescribedPeriodicEvaluationCompatibility := by
  intro E _ _ _ _ κ a hκ
  dsimp only
  intro f F hF
  let u : PeriodicCoefficientSpace E := f.val.val
  let c := periodicDecodedCoefficient periodicH1Weight u
  have hConj (k : ℤ) : u (-k) = κ (u k) := by
    have h := f.val.property
    change u ∈ realPeriodicCoefficientSpace κ at h
    rw [realPeriodicCoefficientSpace, Submodule.mem_iInf] at h
    have hk := h k
    change u (-k) - κ (u k) = 0 at hk
    exact sub_eq_zero.mp hk
  have hDecode (k : ℤ) : c (-k) = κ (c k) := by
    have hW : periodicH1Weight (-k) = periodicH1Weight k := by simp [periodicH1Weight]
    simp only [c, periodicDecodedCoefficient, hW, hConj, map_smul]
  have hCoeff : ∀ k : ℤ, fourierCoeff F k = c k :=
    prescribedFourierSeriesCoefficients E c F hF
  refine ⟨?_, hCoeff, ?_⟩
  · intro θ
    have ht := (ContinuousMap.evalCLM ℝ θ).hasSum hF
    change HasSum (fun k : ℤ ↦ fourier k θ • c k) (F θ) at ht
    have hK := κ.hasSum ht
    change HasSum (fun k : ℤ ↦ κ (fourier k θ • c k)) (κ (F θ)) at hK
    have hTerm (k : ℤ) : κ (fourier k θ • c k) = fourier (-k) θ • c (-k) := by
      rw [hκ, hDecode, fourier_neg]
      rfl
    rw [funext hTerm] at hK
    have hRev : HasSum (fun k : ℤ ↦ fourier (-k) θ • c (-k)) (F θ) :=
      (Equiv.neg ℤ).hasSum_iff.mpr ht
    exact hK.unique hRev
  · have hGauge := f.property
    change a (u 1) = 0 at hGauge
    simp only [hCoeff, c, periodicDecodedCoefficient, map_smul, hGauge, smul_zero]

end ForsytheCG

#print axioms ForsytheCG.prescribedPeriodicEvaluationCompatibility
