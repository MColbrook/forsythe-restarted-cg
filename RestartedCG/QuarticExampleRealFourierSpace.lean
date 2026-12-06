module

public import RestartedCG.QuarticExampleRealFourierSpaceStatement

@[expose] public section


open scoped ENNReal

namespace ForsytheCG

theorem periodicCoefficientParseval : PeriodicCoefficientParseval := by
  intro E _ _ w hw f
  have h : HasSum (fun k : ℤ ↦ ‖f k‖ ^ 2) (‖f‖ ^ 2) := by
    have hh := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    simpa using hh
  convert h using 1
  funext k
  unfold periodicDecodedCoefficient
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt (hw k).le]
  field_simp [(hw k).ne']

theorem realPeriodicCoefficientSpace_closed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (conjugate : E →L[ℝ] E) : IsClosed (realPeriodicCoefficientSpace conjugate : Set (PeriodicCoefficientSpace E)) := by
  unfold realPeriodicCoefficientSpace
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun _ ↦ ContinuousLinearMap.isClosed_ker _

theorem periodicFirstModeGauge : PeriodicFirstModeGauge := by
  intro E _ _ conjugate a hInv hOnto
  let S := realPeriodicCoefficientSpace conjugate
  let F := realPeriodicFirstMode conjugate a
  have hSurj : Function.Surjective F := by
    intro z
    obtain ⟨x, hz⟩ := hOnto z
    let f : PeriodicCoefficientSpace E := lp.single 2 1 x + lp.single 2 (-1) (conjugate x)
    have hreal : f ∈ S := by
      change f ∈ realPeriodicCoefficientSpace conjugate
      rw [realPeriodicCoefficientSpace, Submodule.mem_iInf]
      intro k
      change f (-k) - conjugate (f k) = 0
      rw [sub_eq_zero]
      by_cases h₁ : k = 1
      · subst k
        simp [f, lp.single_apply]
      by_cases h₂ : k = -1
      · subst k
        simpa [f, lp.single_apply] using (hInv x).symm
      have hn₁ : -k ≠ 1 := by omega
      have hn₂ : -k ≠ -1 := by omega
      simp [f, lp.single_apply, h₁, h₂, hn₁, hn₂]
    refine ⟨⟨f, hreal⟩, ?_⟩
    change a (f 1) = z
    simpa [f, lp.single_apply] using hz
  refine ⟨realPeriodicCoefficientSpace_closed conjugate, F.isClosed_ker, hSurj, ?_⟩
  exact (F.toLinearMap.quotKerEquivOfSurjective hSurj).finrank_eq.trans Complex.finrank_real_complex

theorem periodicFirstModeComplete : PeriodicFirstModeComplete := by
  intro E _ _ _ conjugate a
  letI hS : CompleteSpace (realPeriodicCoefficientSpace conjugate) :=
    (realPeriodicCoefficientSpace_closed conjugate).completeSpace_coe
  exact ⟨hS, (realPeriodicFirstMode conjugate a).isClosed_ker.completeSpace_coe⟩

end ForsytheCG

#print axioms ForsytheCG.periodicCoefficientParseval
#print axioms ForsytheCG.periodicFirstModeGauge
#print axioms ForsytheCG.periodicFirstModeComplete
