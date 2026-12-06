module

public import RestartedCG.BareWeightedAffineCoordinatesStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareWeightedAffineCoordinates : BareWeightedAffineCoordinates := by
  intro s hs q₀ z₀ c H base iU iC q a U cRaw hB HRaw bstar hc hH hDegree
  have hq : AnalyticAt ℝ q base := analyticAt_fst.comp analyticAt_fst
  have hBCoord (j : Fin s) : AnalyticAt ℝ (fun x : GenericWeightedPoint s ↦ x.1.2.2.1 j) base :=
    (analyticAt_pi_iff.mp (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)))) j
  have hcRaw : AnalyticAt ℝ cRaw base := (hc.comp_of_eq hq rfl).add (analyticAt_snd.mul (hBCoord iC))
  have hHq : SpectralPolynomialCoeffAnalyticAt (H ∘ q) base := fun j ↦ (hH j).comp_of_eq hq rfl
  have hVar : SpectralPolynomialCoeffAnalyticAt
      (fun x ↦ twoRestartLowerVariationPolynomial (hB x)) base := by
    intro j
    simp only [twoRestartLowerVariationPolynomial,finsetSum_coeff,coeff_C_mul]
    exact Finset.univ.analyticAt_fun_sum fun i _ ↦ (hBCoord ⟨i.val+2,by omega⟩).mul analyticAt_const
  have hHRaw : SpectralPolynomialCoeffAnalyticAt HRaw base :=
    hHq.add ((spectralPolynomialC_coeffAnalyticAt analyticAt_snd).mul hVar)
  have hb : AnalyticAt ℝ bstar q₀ := analyticAt_pi_iff.mpr fun j ↦ by
    by_cases h0 : j.val = 0
    · simpa [bstar,bareCoreFactorState,h0] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) q₀)
    by_cases h1 : j.val = 1
    · simpa [bstar,bareCoreFactorState,h0,h1] using hc
    · simpa [bstar,bareCoreFactorState,h0,h1] using hH (j.val-2)
  refine ⟨hcRaw,hHRaw,hb,?_⟩
  filter_upwards [hq.continuousAt.eventually hDegree] with x hx
  constructor
  · exact hx.add_right ((natDegree_C_mul_le _ _).trans_lt
      (twoRestartLowerVariationPolynomial_natDegree_lt (by omega : 0 < s-2) (hB x)))
  · funext j
    by_cases h0 : j.val = 0
    · have hEq : iU = j := Fin.ext h0.symm
      simp [bareCoreFactorState,bstar,U,iU,hEq,h0]
    by_cases h1 : j.val = 1
    · have hEq : iC = j := Fin.ext h1.symm
      simp [bareCoreFactorState,bstar,cRaw,iC,hEq,h0,h1]
    · let k : Fin (s-2) := ⟨j.val-2,by have hj := j.isLt; omega⟩
      have hkj : (⟨k.val+2,by omega⟩ : Fin s) = j := Fin.ext (by change j.val-2+2 = j.val; omega)
      simp only [bareCoreFactorState,bstar,h0,h1,if_false,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        HRaw,coeff_add,coeff_C_mul]
      rw [show j.val-2 = k.val from rfl,twoRestartLowerVariationPolynomial_coeff_fin]
      change _ + x.2*x.1.2.2.1 ⟨k.val+2,_⟩ = _
      rw [hkj]

end RestartedCG
