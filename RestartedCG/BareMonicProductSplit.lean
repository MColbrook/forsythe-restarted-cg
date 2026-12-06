module

public import RestartedCG.BareMonicProductSplitStatement
public import RestartedCG.GenericCoprimeProductChart

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

private theorem factorVariationDegree (s : ℕ) (hs : 0 < s) (v : Fin s → ℝ) :
    (coreFactorVariation s v).natDegree < s := by
  let q := (degreeLTEquiv ℝ s).symm v
  change q.val.natDegree < s
  by_cases hq : q.val = 0
  · rwa [hq, natDegree_zero]
  · exact (natDegree_lt_iff_degree_lt hq).mpr (mem_degreeLT.mp q.property)

private theorem factorVariationCoefficients (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (P : ℝ[X]) (v : E → Fin s → ℝ) (p : E) (hv : AnalyticAt ℝ v p) :
    SpectralPolynomialCoeffAnalyticAt (fun x ↦ P + coreFactorVariation s (v x)) p := by
  intro j
  let R : (Fin s → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((lcoeff ℝ j).comp ((degreeLT ℝ s).subtype.comp (degreeLTEquiv ℝ s).symm.toLinearMap))
  have h : AnalyticAt ℝ (R ∘ v) p := (R.analyticAt (v p)).comp hv
  simp only [coeff_add]
  change AnalyticAt ℝ (fun x ↦ P.coeff j + R (v x)) p
  exact analyticAt_const.add h

theorem bareMonicProductSplit : BareMonicProductSplit := by
  intro E _ _ s P Q F p hs hP hQ hPQ hFP hF hFDeg
  let ξ (i : Fin (2*s)) : ℝ := (i.1 : ℝ)
  have hξ : Function.Injective ξ := by
    intro i j hij
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at hij
    exact_mod_cast hij
  let values (x : E) (i : Fin (2*s)) := (F x).eval (ξ i)
  let prodMap := coreProductValues s P Q ξ
  obtain ⟨split, hsplit0, hsplit, hRight, hLeft⟩ :=
    genericCoprimeProductChart s P Q hs hP hQ hPQ ξ hξ
  have hVals : AnalyticAt ℝ values p := by
    apply AnalyticAt.pi
    intro i
    exact hF.eval (d := 2*s+1) (hFDeg.mono fun x hx ↦ by rw [hx.natDegree_eq]; omega) analyticAt_const
  have hVals0 : values p = prodMap 0 := by
    funext i
    simp [values, prodMap, coreProductValues, hFP, coreFactorVariation]
  let v (x : E) := split (values x)
  have hv : AnalyticAt ℝ v p := by
    have h : AnalyticAt ℝ split (prodMap 0) := hsplit
    rw [← hVals0] at h
    exact h.comp hVals
  have hv0 : v p = 0 := by dsimp only [v]; rw [hVals0, hsplit0]
  let D (x : E) := P + coreFactorVariation s (v x).1
  let DPlus (x : E) := Q + coreFactorVariation s (v x).2
  have hD0 : D p = P := by simp [D, hv0, coreFactorVariation]
  have hDPlus0 : DPlus p = Q := by simp [DPlus, hv0, coreFactorVariation]
  have hD : SpectralPolynomialCoeffAnalyticAt D p :=
    factorVariationCoefficients E s P (fun x ↦ (v x).1) p (analyticAt_fst.comp hv)
  have hDPlus : SpectralPolynomialCoeffAnalyticAt DPlus p :=
    factorVariationCoefficients E s Q (fun x ↦ (v x).2) p (analyticAt_snd.comp hv)
  have hMonic (x : E) : IsMonicOfDegree (D x) s ∧ IsMonicOfDegree (DPlus x) s :=
    ⟨hP.add_right (factorVariationDegree s hs _), hQ.add_right (factorVariationDegree s hs _)⟩
  have hProd : ∀ᶠ x in 𝓝 p, D x * DPlus x = F x := by
    have hValsLim : Tendsto values (𝓝 p) (𝓝 (prodMap 0)) := by rw [← hVals0]; exact hVals.continuousAt
    filter_upwards [hValsLim.eventually hRight, hFDeg] with x hx hxd
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hξ
    · intro i
      have hi := congrFun hx i
      change (D x * DPlus x).eval (ξ i) = (F x).eval (ξ i) at hi
      rw [eval_sub, hi, sub_self]
    · simp only [Fintype.card_fin]
      have hBoth : IsMonicOfDegree (D x * DPlus x) (2 * s) := by
        simpa only [two_mul] using (hMonic x).1.mul (hMonic x).2
      exact hBoth.natDegree_sub_lt (by omega) hxd
  refine ⟨D, DPlus, hD0, hDPlus0, hD, hDPlus, hMonic, hProd, ?_⟩
  intro L R hL0 hR0 hL hR hLR
  let q (x : E) : (Fin s → ℝ) × (Fin s → ℝ) :=
    (fun j ↦ (L x - P).coeff j, fun j ↦ (R x - Q).coeff j)
  have hq : AnalyticAt ℝ q p := by
    have hConstP : SpectralPolynomialCoeffAnalyticAt (fun _ : E ↦ P) p := fun _ ↦ analyticAt_const
    have hConstQ : SpectralPolynomialCoeffAnalyticAt (fun _ : E ↦ Q) p := fun _ ↦ analyticAt_const
    exact (AnalyticAt.pi fun j : Fin s ↦ (hL.sub hConstP) j).prod
      (AnalyticAt.pi fun j : Fin s ↦ (hR.sub hConstQ) j)
  have hq0 : q p = 0 := by
    dsimp only [q]
    rw [hL0, hR0, sub_self, sub_self]
    rfl
  have hqLim : Tendsto q (𝓝 p) (𝓝 0) := by rw [← hq0]; exact hq.continuousAt
  have hRepr (L₁ P₁ : ℝ[X]) (hL₁ : IsMonicOfDegree L₁ s) (hP₁ : IsMonicOfDegree P₁ s) :
      P₁ + coreFactorVariation s (fun j ↦ (L₁ - P₁).coeff j) = L₁ := by
    let lo : degreeLT ℝ s := ⟨L₁ - P₁, mem_degreeLT.mpr
      (degree_le_natDegree.trans_lt (by exact_mod_cast hL₁.natDegree_sub_lt hs.ne' hP₁))⟩
    have ht : (degreeLTEquiv ℝ s lo) = (fun j : Fin s ↦ (L₁ - P₁).coeff j) := rfl
    rw [← ht, coreFactorVariation, LinearEquiv.symm_apply_apply]
    change P₁ + (L₁ - P₁) = L₁
    ring
  filter_upwards [hqLim.eventually hLeft, hLR] with x hx hxLR
  have hRP := hRepr (L x) P hxLR.1 hP
  have hRQ := hRepr (R x) Q hxLR.2.1 hQ
  have hValues : prodMap (q x) = values x := by
    funext i
    change ((P + coreFactorVariation s (q x).1) *
      (Q + coreFactorVariation s (q x).2)).eval (ξ i) = _
    rw [show P + coreFactorVariation s (q x).1 = L x from hRP,
      show Q + coreFactorVariation s (q x).2 = R x from hRQ, hxLR.2.2]
  have hV : q x = v x := by
    change split (prodMap (q x)) = q x at hx
    rw [hValues] at hx
    exact hx.symm
  refine ⟨?_, ?_⟩
  · change L x = P + coreFactorVariation s (v x).1
    rw [← hV]
    exact hRP.symm
  · change R x = Q + coreFactorVariation s (v x).2
    rw [← hV]
    exact hRQ.symm

end RestartedCG
