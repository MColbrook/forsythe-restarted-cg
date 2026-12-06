module

public import RestartedCG.HopfDegreeSpectrumStatement
public import ProofProject.SpectralLeadingCharacteristicIdentification
public import ProofProject.SpectralHopfBaseFactorization

@[expose] public section


namespace RestartedCG

open ProofProject Polynomial Filter
open scoped Topology

theorem hopfDegreeSpectrum : hopfDegreeSpectrumStatement := by
  intro s source
  dsimp only
  let τ := fun q ↦ source.hopfCharacteristic.thetaTrace (q - source.parameter)
  let K := fun q ↦ source.hopfCharacteristic.thetaConstant (q - source.parameter)
  let H₀ := fun q ↦ scalarHopfFunctionalFromTheta
    (source.hopfCharacteristic.thetaTrace q) (source.hopfCharacteristic.thetaConstant q)
  let H := fun q ↦ H₀ (q - source.parameter)
  have hchar : ∀ᶠ q in 𝓝 source.parameter,
      hopfDegreeReducedChar source q = scalarHopfExpectedCharpoly 3 (τ q) (K q) := by
    filter_upwards [spectralLeadingBlockJacobian_charpoly_eventuallyEq_retained source] with q hq
    have hprod : (X - C (1 : ℝ)) ^ (s - 3) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
    apply mul_left_cancel₀ hprod
    calc
      _ = (spectralLeadingBlockJacobian source q).charpoly :=
        (spectralLeadingBlockJacobian_charpoly source q).symm
      _ = scalarHopfExpectedCharpoly s (τ q) (K q) := hq
      _ = _ := by simp [scalarHopfExpectedCharpoly, mul_assoc]
  have hshift : AnalyticAt ℝ (fun q : ℝ ↦ q - source.parameter) source.parameter :=
    analyticAt_id.sub analyticAt_const
  have hτ : AnalyticAt ℝ τ source.parameter := by
    have ha : AnalyticAt ℝ source.hopfCharacteristic.thetaTrace (source.parameter - source.parameter) := by
      simpa only [sub_self] using source.hopfCharacteristic.thetaTrace_analyticAt
    exact ha.comp (f := fun q : ℝ ↦ q - source.parameter) hshift
  have hK : AnalyticAt ℝ K source.parameter := by
    have ha : AnalyticAt ℝ source.hopfCharacteristic.thetaConstant (source.parameter - source.parameter) := by
      simpa only [sub_self] using source.hopfCharacteristic.thetaConstant_analyticAt
    exact ha.comp (f := fun q : ℝ ↦ q - source.parameter) hshift
  have hHder : deriv H source.parameter = deriv H₀ 0 := by
    have hh : HasDerivAt H₀ (deriv H₀ 0) (source.parameter - source.parameter) := by
      simp only [sub_self]
      exact source.hopfCharacteristic.functional_analyticAt.differentiableAt.hasDerivAt
    have hs := (hasDerivAt_id source.parameter).sub_const source.parameter
    simpa only [H, Function.comp_def, id_eq, one_mul, mul_one] using
      (hh.comp (h := fun q : ℝ ↦ q - source.parameter) source.parameter hs).deriv
  refine ⟨hchar, ⟨source.hopfFamily.linearData.frequency_pos, ?_⟩, hτ, hK, ?_, ?_, ?_⟩
  · obtain ⟨htr, hdet⟩ := source.hopfBase_reducedCoefficients
    rw [hchar.self_of_nhds]
    simp only [τ, K, sub_self, htr, hdet, scalarHopfExpectedCharpoly_at_pureHopf]
    simp
  · simpa [scalarHopfThetaDiscriminant] using source.hopfCharacteristic.discriminant_neg
  · simpa [scalarHopfFunctionalFromTheta, scalarHopfThetaDiscriminant] using
      source.hopfCharacteristic.functional_zero
  · change deriv H source.parameter ≠ 0
    rw [hHder]
    exact source.hopfCharacteristic.functional_deriv_ne_zero

end RestartedCG

#print axioms RestartedCG.hopfDegreeSpectrum
