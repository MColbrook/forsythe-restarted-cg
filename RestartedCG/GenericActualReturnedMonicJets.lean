module

public import RestartedCG.GenericActualReturnedMonicJetsStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter

theorem genericActualReturnedMonicJets : GenericActualReturnedMonicJets := by
  intro ι _ _ s ξ w g c raw P Q z zP zQ pOut qOut W hc hg hMass hDet hDetRaw hProduct
  let v (t : ℝ) := twoRestartUnnormalizedReturnShape s ξ (fun i ↦ w i + t * z i)
  let V (t : ℝ) (i : ι) := if i = g then 0 else (v t i) / c^2
  let zV (i : ι) := zP i - w i
  have hAll := hasDerivAt_twoRestartUnnormalizedReturnShape_affineLine
    (z := z) hDet hDetRaw
  have hV0 : V 0 = w := by
    funext i
    by_cases hi : i = g
    · subst i
      simp [V, hg]
    · by_cases hwi : w i = 0
      · simp [V, hi, v, twoRestartUnnormalizedReturnShape, hwi]
      · change (if i = g then 0 else (v 0 i) / c^2) = _
        rw [if_neg hi]
        have hShape : v 0 i = w i * (P.eval (ξ i) * Q.eval (ξ i))^2 := by
          simp [v, P, Q, raw, twoRestartUnnormalizedReturnShape]
        rw [hShape, hProduct i hwi]
        field_simp [hc]
  have hzpg : zP g = 0 := by simp [zP, twoRestartExternalReturnedCoreDirection, hg]
  have hV : HasDerivAt V zV 0 := by
    apply hasDerivAt_pi.2
    intro i
    by_cases hi : i = g
    · subst i
      simpa only [V, if_pos rfl, zV, hzpg, hg, sub_zero] using (hasDerivAt_const 0 (0:ℝ))
    · have h := (hasDerivAt_pi.1 hAll i).div_const (c^2)
      change HasDerivAt (fun t ↦ if i = g then 0 else v t i / c^2) (zP i - w i) 0
      simp only [if_neg hi]
      refine h.congr_deriv ?_
      have hz : z i = -w i := by simp [z, twoRestartExternalInsertionDirection, hi]
      have hq (i : ι) : zP i = 2 / c * w i *
          ((twoRestartGeneralMonicVariation s ξ w z).eval (ξ i) * Q.eval (ξ i) +
            P.eval (ξ i) * (twoRestartGeneralMonicVariation s ξ raw
              (twoRestartUnnormalizedNextWeightVariation s ξ w z)).eval (ξ i)) := rfl
      change (_ : ℝ) = _
      rw [hq i]
      by_cases hwi : w i = 0
      · simp [hz, hwi]
      · rw [hz, show (canonicalMonicPolynomial s ξ w).eval (ξ i) *
          (canonicalMonicPolynomial s ξ (twoRestartUnnormalizedNextWeight s ξ w)).eval (ξ i) = c
          from hProduct i hwi]
        field_simp [hc]
        ring
  let α := 1 + ∑ i, zV i
  have hWnorm (t : ℝ) (i : ι) : W t i = V t i / ∑ j, V t j := by
    let u (j : ι) : ℝ := if j = g then 0 else v t j
    have hVscale (j : ι) : V t j = u j / c^2 := by by_cases h : j = g <;> simp [V, u, h]
    simp only [hVscale, ← Finset.sum_div]
    change u i / (∑ j, u j) = _
    exact (div_div_div_cancel_right₀ (pow_ne_zero 2 hc) (u i) (∑ j, u j)).symm
  have hW0 : W 0 = w := by
    funext i
    rw [hWnorm, hV0, hMass, div_one]
  have hW : HasDerivAt W (zP - α • w) 0 := by
    have h := hV.twoRestart_normalizeFiniteWeight hV0 hMass
    apply (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ funext (hWnorm t))).congr_deriv
    funext i
    simp only [zV, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α]
    ring
  have hEval (x : ℝ) : HasDerivAt
      (fun t ↦ (canonicalMonicPolynomial s ξ (W t)).eval x) (pOut.eval x) 0 := by
    have h := (analyticAt_canonicalMonicPolynomial_eval s ξ hDet x).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hW hW0.symm
    rw [fderiv_canonicalMonicPolynomial_eval_apply_eq_generalVariation s ξ hDet x,
      twoRestartGeneralMonicVariation_sub_smul_radial α hDet] at h
    exact h
  let rawCurve (t : ℝ) := twoRestartUnnormalizedNextWeight s ξ (W t)
  have hRaw0 : rawCurve 0 = raw := by simp [rawCurve, hW0, raw]
  have hRaw : HasDerivAt rawCurve (zQ - α • raw) 0 := by
    apply hasDerivAt_pi.2
    intro i
    have hh := (hasDerivAt_pi.1 hW i).mul ((hEval (ξ i)).pow 2)
    refine hh.congr_deriv ?_
    change _ = zQ i - α * raw i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, hW0]
    change (zP i - α*w i) * (P.eval (ξ i))^2 + w i * _ = _
    have hzqi : zQ i = zP i * (P.eval (ξ i))^2 + 2*w i*P.eval (ξ i)*pOut.eval (ξ i) := rfl
    rw [hzqi]
    dsimp only [raw, twoRestartUnnormalizedNextWeight]
    change _ = zP i * P.eval (ξ i)^2 + 2*w i*P.eval (ξ i)*pOut.eval (ξ i) - α*(w i*P.eval (ξ i)^2)
    ring
  refine ⟨hW0, fun x ↦ ⟨hEval x, ?_⟩⟩
  have h := (analyticAt_canonicalMonicPolynomial_eval s ξ hDetRaw x).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hRaw hRaw0.symm
  rw [fderiv_canonicalMonicPolynomial_eval_apply_eq_generalVariation s ξ hDetRaw x,
    twoRestartGeneralMonicVariation_sub_smul_radial α hDetRaw] at h
  exact h

end RestartedCG
