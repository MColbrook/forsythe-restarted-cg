module

public import RestartedCG.BareExternalRegularityStatement
public import RestartedCG.BareFullReturnAnalyticAtCore
public import RestartedCG.BareCoreFactorChartAnalytic

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareRawGramDetNonzero {I : Type*} [Fintype I] (s : ℕ) (ξ w : I → ℝ)
    (hE : canonicalMonicEnergy s ξ w ≠ 0)
    (hG : (finiteMomentGram s ξ (generalMonicSquaredWeightMap s ξ w)).det ≠ 0) :
    (finiteMomentGram s ξ (twoRestartUnnormalizedNextWeight s ξ w)).det ≠ 0 := by
  classical
  let E := canonicalMonicEnergy s ξ w
  let raw := twoRestartUnnormalizedNextWeight s ξ w
  let W := generalMonicSquaredWeightMap s ξ w
  have hW (i : I) : raw i = E*W i := by
    change raw i = E*(raw i/E)
    field_simp [show E ≠ 0 from hE]
  have hEq : finiteMomentGram s ξ raw = E • finiteMomentGram s ξ W := by
    ext i j
    simp only [finiteMomentGram, Matrix.smul_apply,smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hW]
    ring
  change (finiteMomentGram s ξ raw).det ≠ 0
  rw [hEq,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hE) hG

theorem bareExternalRegularity : BareExternalRegularity := by
  intro E _ _ s hs ξ w η e p c nd w₁ W W₁ W₂ V V₁ he he₀ hc hMass hGram hGram₁ hCore
  obtain ⟨hE,hE₁,hCycle⟩ := bareCoreTwoCycle s ξ w c (by omega) hc.ne' hMass hGram hGram₁ hCore
  obtain ⟨hG₀,hP₀,hE₀,hStep₀⟩ := bareZeroExtension s ξ w η
  obtain ⟨hG₁,hP₁,hE₁',hStep₁⟩ := bareZeroExtension s ξ w₁ η
  have hW₀ : W p = bareFullWeights s w 0 := congrArg (bareFullWeights s w) he₀
  have hW₁₀ : W₁ p = bareFullWeights s w₁ 0 := by
    change generalMonicSquaredWeightMap s nd (W p) = _
    rw [hW₀]
    exact hStep₀
  have hW₂₀ : W₂ p = bareFullWeights s w 0 := by
    change generalMonicSquaredWeightMap s nd (W₁ p) = _
    rw [hW₁₀,hStep₁,hCycle]
  have hCoreMass : (∑ i : Fin (s+2), W₂ p (.inl i)) = 1 := by
    simp only [hW₂₀,bareFullWeights,Sum.elim_inl,Pi.zero_apply,Finset.sum_const_zero,sub_zero,one_mul]
    exact hMass
  have hV₀ : V p = w := by
    funext i
    change W₂ p (.inl i)/(∑ j : Fin (s+2),W₂ p (.inl j)) = _
    rw [hCoreMass,div_one,hW₂₀]
    simp [bareFullWeights]
  have hV₁₀ : V₁ p = w₁ := congrArg (generalMonicSquaredWeightMap s ξ) hV₀
  have hWGram : (finiteMomentGram s nd (W p)).det ≠ 0 := by
    rw [hW₀,hG₀]
    exact hGram
  have hWGram₁ : (finiteMomentGram s nd (W₁ p)).det ≠ 0 := by
    rw [hW₁₀,hG₁]
    exact hGram₁
  have hWE : canonicalMonicEnergy s nd (W p) ≠ 0 := by
    rw [hW₀,hE₀,hE]
    exact hc.ne'
  have hWE₁ : canonicalMonicEnergy s nd (W₁ p) ≠ 0 := by
    rw [hW₁₀,hE₁',hE₁]
    exact hc.ne'
  have hRemaining : AnalyticAt ℝ (fun t ↦ 1 - ∑ h,e t h) p :=
    analyticAt_const.sub (Finset.univ.analyticAt_fun_sum fun h _ ↦ (analyticAt_pi_iff.mp he) h)
  have hW : AnalyticAt ℝ W p := analyticAt_pi_iff.mpr fun i ↦ by
    cases i with
    | inl i => exact hRemaining.mul analyticAt_const
    | inr h => exact (analyticAt_pi_iff.mp he) h
  obtain ⟨hWEa,hW₁a⟩ := bareMonicEnergyAndWeightAnalytic s (fun _ : E ↦ nd) W p
    (fun _ ↦ analyticAt_const) (analyticAt_pi_iff.mp hW) hWGram hWE
  obtain ⟨hWE₁a,hW₂a⟩ := bareMonicEnergyAndWeightAnalytic s (fun _ : E ↦ nd) W₁ p
    (fun _ ↦ analyticAt_const) (analyticAt_pi_iff.mp hW₁a) hWGram₁ hWE₁
  have hCoreMassA : AnalyticAt ℝ (fun t ↦ ∑ i : Fin (s+2), W₂ t (.inl i)) p :=
    Finset.univ.analyticAt_fun_sum fun i _ ↦ (analyticAt_pi_iff.mp hW₂a) (.inl i)
  have hVa : AnalyticAt ℝ V p := analyticAt_pi_iff.mpr fun i ↦
    ((analyticAt_pi_iff.mp hW₂a) (.inl i)).div hCoreMassA (by rw [hCoreMass]; norm_num)
  have hVD : (finiteMomentGram s ξ (V p)).det ≠ 0 := by rw [hV₀]; exact hGram
  have hVD₁ : (finiteMomentGram s ξ (V₁ p)).det ≠ 0 := by rw [hV₁₀]; exact hGram₁
  have hVE : 0 < canonicalMonicEnergy s ξ (V p) := by rw [hV₀,hE]; exact hc
  have hVE₁ : 0 < canonicalMonicEnergy s ξ (V₁ p) := by rw [hV₁₀,hE₁]; exact hc
  obtain ⟨hVEa,hV₁a⟩ := bareMonicEnergyAndWeightAnalytic s (fun _ : E ↦ ξ) V p
    (fun _ ↦ analyticAt_const) (analyticAt_pi_iff.mp hVa) hVD hVE.ne'
  obtain ⟨hVE₁a,_⟩ := bareMonicEnergyAndWeightAnalytic s (fun _ : E ↦ ξ) V₁ p
    (fun _ ↦ analyticAt_const) (analyticAt_pi_iff.mp hV₁a) hVD₁ hVE₁.ne'
  have hGramW₁ := (analyticAt_finiteMomentGram_comp_det s (fun _ : E ↦ nd) W₁ (fun _ ↦ analyticAt_const) (analyticAt_pi_iff.mp hW₁a)).continuousAt
  have hGramV := (analyticAt_finiteMomentGram_comp_det s (fun _ : E ↦ ξ) V (fun _ ↦ analyticAt_const) (analyticAt_pi_iff.mp hVa)).continuousAt
  have hGramV₁ := (analyticAt_finiteMomentGram_comp_det s (fun _ : E ↦ ξ) V₁ (fun _ ↦ analyticAt_const) (analyticAt_pi_iff.mp hV₁a)).continuousAt
  filter_upwards [hWEa.continuousAt.eventually (compl_singleton_mem_nhds_iff.mpr hWE),
    hWE₁a.continuousAt.eventually (compl_singleton_mem_nhds_iff.mpr hWE₁),
    hGramW₁.eventually (compl_singleton_mem_nhds_iff.mpr hWGram₁),
    hVEa.continuousAt.eventually (lt_mem_nhds hVE),
    hVE₁a.continuousAt.eventually (lt_mem_nhds hVE₁),
    hGramV.eventually (compl_singleton_mem_nhds_iff.mpr hVD),
    hGramV₁.eventually (compl_singleton_mem_nhds_iff.mpr hVD₁)] with t h1 h2 h3 h4 h5 h6 h7
  refine ⟨h1,h2,bareRawGramDetNonzero s nd (W t) h1 h3,h3,h4,h5,h6,h7,?_⟩
  obtain ⟨_,_,heV,hVStep⟩ := bareZeroExtension s ξ (V t) η
  obtain ⟨hVG,_,_,_⟩ := bareZeroExtension s ξ (V₁ t) η
  apply bareRawGramDetNonzero s nd (bareFullWeights s (V t) 0)
  · rw [heV]
    exact ne_of_gt h4
  · rw [hVStep,hVG]
    exact h7

end RestartedCG
