module

public import RestartedCG.RealFloquetRestrictionStatement

@[expose] public section


open Function NormedSpace

namespace ForsytheCG

set_option maxHeartbeats 950000 in
theorem realFloquetRestriction : RealFloquetRestriction := by
  intro E Z _ _ _ _ _ _ I Re J rest real hRI hJI hR hI hRe
  have hAct (A : Z →L[ℂ] Z) (hA : real A) (x : E) : I (rest A x) = A (I x) := by
    change I (Re (A (I x))) = _
    exact hR _ ((hA _).trans (congrArg A (hJI x)))
  have hNorm (A : Z →L[ℂ] Z) : ‖rest A‖ ≤ ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro x
    change ‖Re (A (I x))‖ ≤ _
    have hIx : ‖I x‖ ≤ ‖x‖ := (I.le_opNorm _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hI (norm_nonneg x))
    calc
      _ ≤ ‖Re‖*‖A (I x)‖ := Re.le_opNorm _
      _ ≤ ‖A (I x)‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hRe (norm_nonneg _)
      _ ≤ ‖A‖*‖I x‖ := A.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left hIx (norm_nonneg _)
  have hOne : rest 1 = 1 := by
    ext x
    exact hRI x
  have hProd (A B : Z →L[ℂ] Z) (hB : real B) : rest (A*B) = rest A*rest B := by
    ext x
    change Re (A (B (I x))) = Re (A (I (rest B x)))
    rw [hAct B hB x]
  refine ⟨hNorm,hOne,hAct,hProd,?_⟩
  intro A t hA
  let U := t • rest A
  let V := (t : ℂ) • A
  have hU (x : E) : I (U x) = V (I x) := by
    change I (t • rest A x) = (t : ℂ) • A (I x)
    rw [map_smul,hAct A hA x]
    exact (IsScalarTower.algebraMap_smul ℂ t (A (I x))).symm
  have hPow (n : ℕ) (x : E) : I ((U^n) x) = (V^n) (I x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change I (U ((U^n) x)) = V ((V^n) (I x))
      rw [hU,ih]
  ext x
  change Re (exp V (I x)) = exp U x
  have h1 : HasSum (fun n : ℕ ↦ I (((n.factorial : ℝ)⁻¹ • U^n) x)) (I (exp U x)) := by
    let L := I.comp (ContinuousLinearMap.apply ℝ E x)
    exact (exp_series_hasSum_exp' (𝕂 := ℝ) U).map L.toAddMonoidHom L.continuous
  have h2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • V^n) (I x)) (exp V (I x)) := by
    let L := ContinuousLinearMap.apply ℂ Z (I x)
    exact (exp_series_hasSum_exp' (𝕂 := ℂ) V).map L.toAddMonoidHom L.continuous
  have he (n : ℕ) : I (((n.factorial : ℝ)⁻¹ • U^n) x) = ((n.factorial : ℂ)⁻¹ • V^n) (I x) := by
    simp only [ContinuousLinearMap.smul_apply, map_smul, hPow]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact (IsScalarTower.algebraMap_smul ℂ _ _).symm
  simp_rw [he] at h1
  rw [← h1.unique h2, hRI]

end ForsytheCG
