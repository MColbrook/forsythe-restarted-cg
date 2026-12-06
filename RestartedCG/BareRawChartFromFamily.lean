module

public import RestartedCG.BareRawChartFromFamilyStatement
public import RestartedCG.BareCoreInverseChart

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareRawAffineFactorState (s : ℕ) (hs : 4 ≤ s) (c : ℝ → ℝ) (H : ℝ → ℝ[X])
    (x : RawCoreChart s) :
    (bareCoreFactorState s x.1.2 (x.2 ⟨0,by omega⟩) (bareRawFactorC s hs c x)
      (bareRawFactorH s hs H x)).2 = bareRawBaseline s c H x.1.1 + x.2 := by
  funext j
  by_cases h0 : j.val = 0
  · have hEq : (⟨0,by omega⟩ : Fin s) = j := Fin.ext h0.symm
    simp [bareCoreFactorState,bareRawBaseline,h0,hEq]
  by_cases h1 : j.val = 1
  · have hEq : (⟨1,by omega⟩ : Fin s) = j := Fin.ext h1.symm
    simp [bareCoreFactorState,bareRawBaseline,bareRawFactorC,h0,h1,hEq]
  · let k : Fin (s-2) := ⟨j.val-2,by have hj := j.isLt; omega⟩
    have hkj : (⟨k.val+2,by omega⟩ : Fin s) = j := Fin.ext (by change j.val-2+2 = j.val; omega)
    simp only [bareCoreFactorState,bareRawBaseline,bareRawFactorH,h0,h1,if_false,Pi.add_apply,coeff_add]
    rw [show j.val-2 = k.val from rfl,twoRestartLowerVariationPolynomial_coeff_fin]
    change _ + x.2 ⟨k.val+2,_⟩ = _
    rw [hkj]

theorem bareRawPolynomialVariation_smul (s : ℕ) (hs : 4 ≤ s) (t : ℝ) (B : Fin s → ℝ) :
    twoRestartLowerVariationPolynomial (fun j : Fin (s-2) ↦ (t • B) ⟨j.val+2,by omega⟩) =
      C t * twoRestartLowerVariationPolynomial (fun j : Fin (s-2) ↦ B ⟨j.val+2,by omega⟩) := by
  simp only [twoRestartLowerVariationPolynomial,Pi.smul_apply,smul_eq_mul,Polynomial.C_mul,Finset.mul_sum,
    mul_assoc]

theorem bareRawChartFromFamily : BareRawChartFromFamily := by
  intro s hs q₀ a₀ ξ c H P₀ Q₀ p₀ Δ iU cRaw hRaw hξ hc hH hDeg hP hQ hPQ hProduct hDistinct hcPos hPeval hWpos
  let E := RawCoreChart s
  let q (x : E) := x.1.1
  let a (x : E) := x.1.2
  let U (x : E) := x.2 iU
  have hq : AnalyticAt ℝ q p₀ := analyticAt_fst.comp analyticAt_fst
  have ha : AnalyticAt ℝ a p₀ := analyticAt_snd.comp analyticAt_fst
  have hb (j : Fin s) : AnalyticAt ℝ (fun x : E ↦ x.2 j) p₀ :=
    (analyticAt_pi_iff.mp analyticAt_snd) j
  have hξq (i : Fin (s+2)) : AnalyticAt ℝ (fun x : E ↦ ξ (q x) i) p₀ :=
    (hξ i).comp_of_eq hq rfl
  have hcRaw : AnalyticAt ℝ cRaw p₀ := (hc.comp_of_eq hq rfl).add (hb ⟨1,by omega⟩)
  let hVariation (x : E) :=
    twoRestartLowerVariationPolynomial (fun j : Fin (s-2) ↦ x.2 ⟨j.val+2,by omega⟩)
  have hVar : SpectralPolynomialCoeffAnalyticAt hVariation p₀ := by
    intro j
    simp only [hVariation,twoRestartLowerVariationPolynomial,finsetSum_coeff,coeff_C_mul]
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    exact (hb ⟨i.val+2,by omega⟩).mul analyticAt_const
  have hHq : SpectralPolynomialCoeffAnalyticAt (H ∘ q) p₀ :=
    fun j ↦ (hH j).comp_of_eq hq rfl
  have hRawA : SpectralPolynomialCoeffAnalyticAt hRaw p₀ := hHq.add hVar
  have hRawDeg : ∀ᶠ x in 𝓝 p₀, IsMonicOfDegree (hRaw x) (s-2) := by
    filter_upwards [hq.continuousAt.eventually hDeg] with x hx
    exact hx.add_right (twoRestartLowerVariationPolynomial_natDegree_lt (by omega : 0 < s-2) _)
  have hVar₀ : hVariation p₀ = 0 := by simp [hVariation,p₀,twoRestartLowerVariationPolynomial]
  have hRaw₀ : hRaw p₀ = H q₀ := by
    change H q₀ + hVariation p₀ = _
    rw [hVar₀,add_zero]
  have hcRaw₀ : cRaw p₀ = c q₀ := by simp [cRaw,bareRawFactorC,p₀]
  have hTarget : bareCoreFactorProduct s (ξ (q p₀)) (a p₀) (U p₀) (cRaw p₀) (hRaw p₀) = P₀*Q₀ := by
    rw [hRaw₀,hcRaw₀]
    simpa [bareCoreFactorProduct,Δ,p₀,a,q,U] using hProduct
  obtain ⟨D,DPlus,hD,hDPlus,_,_,hAnalytic,hInverse,_⟩ := bareCoreInverseChart E s hs (ξ ∘ q)
    a U cRaw hRaw P₀ Q₀ p₀ hξq ha (hb iU) hcRaw hRawA hRawDeg hP hQ hPQ hTarget hDistinct
    (hcRaw₀.symm ▸ hcPos) hPeval hWpos
  let w (x : E) := bareCoreReconstructedWeights s (ξ (q x)) (a x) (D x)
  have hAt := hInverse.self_of_nhds
  refine ⟨w,hAnalytic,hAt.2.2.2.2.2.1.trans hD,hAt.2.2.2.2.2.2.1.trans hDPlus,?_⟩
  filter_upwards [hInverse] with x hx
  obtain ⟨hT,hm,hPos,hG,hG₁,hPcan,hQcan,hCoord⟩ := hx
  refine ⟨hm,hPos,hG,hG₁,?_,hCoord⟩
  change canonicalMonicPolynomial s (ξ (q x)) (w x) *
    canonicalMonicPolynomial s (ξ (q x)) (generalMonicSquaredWeightMap s (ξ (q x)) (w x)) = _
  exact congrArg₂ (· * ·) hPcan hQcan |>.trans hT

end RestartedCG
