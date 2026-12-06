module

public import RestartedCG.PrescribedPeriodicProfilesStatement
public import RestartedCG.PrescribedPeriodicDerivativeSynthesis
public import RestartedCG.PrescribedHarmonicPair
public import RestartedCG.QuarticExamplePeriodicEvaluation
public import RestartedCG.QuarticExamplePeriodicEvaluationCompatibility
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section


open MeasureTheory Filter

namespace ForsytheCG

set_option maxHeartbeats 2100000 in
theorem prescribedPeriodicProfiles : PrescribedPeriodicProfiles := by
  intro n C F c a Z X Y u hConj
  let L := ContinuousMap.toLp 2 (volume : Measure PrescribedPeriodCircle) ℝ (E := Z)
  have hL (f : C(PrescribedPeriodCircle,Z)) :
      (L f : PrescribedPeriodCircle → Z) =ᵐ[volume] f := ContinuousMap.coeFn_toLp _ _
  obtain ⟨E₀,U,hE₀,_,hU,hW⟩ := prescribedRealPeriodicEvaluation (PeriodicComplexVector n) Z
    C.conj a C.re C.re_norm
  obtain ⟨E',hE',hCoeffDeriv⟩ := prescribedPeriodicDerivativeSynthesis n C F a
  let φ := prescribedHarmonicPairProfile C c.v
  let φ' := prescribedHarmonicPairProfile C (Complex.I • c.v)
  obtain ⟨hφreal,hφNorm,hφCoeff⟩ := prescribedHarmonicPair n C c.v
  obtain ⟨hφ'real,_,hφ'Coeff⟩ := prescribedHarmonicPair n C (Complex.I • c.v)
  let φR : C(PrescribedPeriodCircle,Z) := ⟨fun t ↦ C.re (φ t),C.re.continuous.comp φ.continuous⟩
  let φR' : C(PrescribedPeriodCircle,Z) := ⟨fun t ↦ C.re (φ' t),C.re.continuous.comp φ'.continuous⟩
  let ψ := L φR
  let ψ' := L φR'
  let E : X →L[ℝ] Y := L.comp E₀
  let profiles : PrescribedHopfProfiles X Z :=
    { mode := φR
      modeDerivative := φR'
      perturbation := fun h ↦ E₀ h
      perturbationDerivative := fun h ↦ E' h }
  have hAC : (@AddCircle.haarAddCircle (2*Real.pi) prescribedPeriodPositive) ≪
      (volume : Measure PrescribedPeriodCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.absolutelyContinuous_smul (by positivity)
  have hF (g : C(PrescribedPeriodCircle,Z)) (f : C(PrescribedPeriodCircle,PeriodicComplexVector n))
      (h : ∀ θ, C.ofReal (g θ) = f θ) (k : ℤ) :
      F.coefficient (L g) k = fourierCoeff f k := by
    rw [(prescribedVectorFourierAction n C F).1]
    apply congrFun (fourierCoeff_congr_ae _)
    filter_upwards [hAC.ae_le (hL g)] with t ht
    exact (congrArg C.ofReal ht).trans (h t)
  refine ⟨profiles,E₀,E,E',ψ,ψ',hE₀,hE',fun _ _ ↦ rfl,φR.continuous,?_,
    hL φR,hL φR',fun h ↦ hL (E₀ h),fun _ ↦ Filter.EventuallyEq.rfl,?_,?_,?_,hCoeffDeriv⟩
  · intro θ
    exact (C.re.le_of_opNorm_le C.re_norm (φ θ)).trans (by rw [one_mul]; exact hφNorm θ)
  · intro k
    rw [hF φR φ (fun θ ↦ C.ofReal_re _ (hφreal θ)),hφCoeff]
    simp only [prescribedModeCoefficients,hConj]
  · intro k
    rw [hF φR' φ' (fun θ ↦ C.ofReal_re _ (hφ'real θ)),hφ'Coeff]
    by_cases h₁ : k = 1
    · subst k
      simp [prescribedModeDerivative,prescribedModeCoefficients]
    · by_cases hn : k = -1
      · subst k
        simp [prescribedModeDerivative,prescribedModeCoefficients,h₁,hConj,C.conj_smul]
      · simp [prescribedModeDerivative,prescribedModeCoefficients,h₁,hn]
  · intro h k
    obtain ⟨hReal,hCoeff,_⟩ := prescribedPeriodicEvaluationCompatibility (PeriodicComplexVector n)
      C.conj a C.conj_smul h (U h) (hU h)
    change F.coefficient (L (E₀ h)) k = u h k
    rw [hF (E₀ h) (U h) (fun θ ↦ by rw [hW h θ]; exact C.ofReal_re _ (hReal θ)),hCoeff]

end ForsytheCG

#print axioms ForsytheCG.prescribedPeriodicProfiles
