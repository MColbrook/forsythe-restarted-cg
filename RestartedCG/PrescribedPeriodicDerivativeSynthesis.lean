module

public import RestartedCG.PrescribedPeriodicDerivativeSynthesisStatement
public import RestartedCG.PrescribedVectorFourierAction
public import RestartedCG.QuarticExampleRealFourierSpace

@[expose] public section


namespace ForsytheCG

private theorem norm_continuous_from_bound
    (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →ₗ[ℝ] Y) (hL : ∀ x, ‖L x‖ ≤ 1 * ‖x‖) :
    ‖L.mkContinuous 1 hL‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le L zero_le_one hL

set_option synthInstance.maxHeartbeats 200000

set_option maxHeartbeats 2300000 in
theorem prescribedPeriodicDerivativeSynthesis : PrescribedPeriodicDerivativeSynthesis := by
  intro n C F a X Y
  let E := PeriodicComplexVector n
  let u := fun h : X ↦ periodicDecodedCoefficient periodicH1Weight (h.val.val)
  let v := fun h : X ↦ prescribedModeDerivative (u h)
  have hw : ∀ k, 0 < periodicH1Weight k := by
    intro k
    unfold periodicH1Weight
    positivity
  have hpos : 0 < 2*Real.pi := by positivity
  have hConj (h : X) (k : ℤ) : u h (-k) = C.conj (u h k) := by
    have hh := h.val.property
    let K := fun j : ℤ ↦ (lp.evalCLM ℝ (fun _ : ℤ ↦ E) 2 (-j) -
      C.conj.comp (lp.evalCLM ℝ (fun _ : ℤ ↦ E) 2 j)).ker
    change h.val.val ∈ ⨅ j, K j at hh
    have he := (Submodule.mem_iInf K).mp hh k
    change h.val.val (-k)-C.conj (h.val.val k) = 0 at he
    have hwneg : periodicH1Weight (-k) = periodicH1Weight k := by simp [periodicH1Weight]
    simp only [u,periodicDecodedCoefficient,hwneg,sub_eq_zero.mp he,map_smul]
  have hvConj (h : X) (k : ℤ) : v h (-k) = C.conj (v h k) := by
    have he : star ((k : ℂ)*Complex.I) = ((-k : ℤ) : ℂ)*Complex.I := by
      change (starRingEnd ℂ) ((k : ℂ)*Complex.I) = _
      rw [map_mul,map_intCast,Complex.conj_I,Int.cast_neg]
      ring
    simp only [v,prescribedModeDerivative,hConj,C.conj_smul,he]
  have hPointwise (h : X) (k : ℤ) :
      (2*Real.pi)*‖v h k‖^2 ≤ periodicH1Weight k*‖u h k‖^2 := by
    simp only [v,prescribedModeDerivative,periodicH1Weight,norm_smul,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_intCast,mul_pow,sq_abs]
    rw [mul_assoc (2*Real.pi) (1+(k:ℝ)^2) (‖u h k‖^2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg ‖u h k‖)) hpos.le
  have hSum (h : X) : HasSum (fun k ↦ periodicH1Weight k*‖u h k‖^2) (‖h‖^2) :=
    periodicCoefficientParseval E periodicH1Weight hw h.val.val
  have hEnergy (h : X) : Summable (fun k ↦ (2*Real.pi)*‖v h k‖^2) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hpos.le (sq_nonneg _)) (hPointwise h) (hSum h).summable
  have hV (h : X) : Summable (fun k ↦ ‖v h k‖^2) := by
    simpa only [← mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul] using
      (hEnergy h).mul_left (2*Real.pi)⁻¹
  choose B hB using fun h : X ↦ F.surjective (v h) (fun k i ↦ by rw [hvConj,C.conj_apply]) (hV h)
  have hNorm (h : X) : ‖B h‖ ≤ ‖h‖ := by
    have hs := F.parseval (B h)
    rw [hB h] at hs
    have hm : ‖B h‖^2 ≤ ‖h‖^2 := by
      rw [← hs.tsum_eq,← (hSum h).tsum_eq]
      exact (hEnergy h).tsum_le_tsum (hPointwise h) (hSum h).summable
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm
  obtain ⟨_,hAdd,hSmul,_⟩ := prescribedVectorFourierAction n C F
  have hVadd (h g : X) (k : ℤ) : v (h+g) k = v h k+v g k := by
    simp only [v,u,prescribedModeDerivative,periodicDecodedCoefficient,Submodule.coe_add,lp.coeFn_add,
      Pi.add_apply,smul_add]
  have hVsmul (r : ℝ) (h : X) (k : ℤ) : v (r • h) k = r • v h k := by
    change ((k : ℂ)*Complex.I) •
      ((Real.sqrt (periodicH1Weight k))⁻¹ • (r • h.val.val k)) = _
    rw [smul_comm _ r,smul_comm _ r]
    rfl
  let L : X →ₗ[ℝ] Y :=
    { toFun := B
      map_add' := fun h g ↦ F.injective (funext fun k ↦ by
        change F.coefficient (B (h+g)) k = F.coefficient (B h+B g) k
        rw [hAdd,hB,hB,hB,hVadd])
      map_smul' := fun r h ↦ F.injective (funext fun k ↦ by
        change F.coefficient (B (r • h)) k = F.coefficient (r • B h) k
        rw [hSmul,hB,hB,hVsmul]) }
  have hL (h : X) : ‖L h‖ ≤ 1*‖h‖ := by rw [one_mul]; exact hNorm h
  refine ⟨L.mkContinuous 1 hL, ?_, ?_⟩
  · exact @norm_continuous_from_bound (↥X) (↥Y) inferInstance (Submodule.normedSpace X)
      inferInstance (inferInstance : NormedSpace ℝ (PrescribedStateL2 (PeriodicRealVector n))) L hL
  · intro h k
    exact congrFun (hB h) k

end ForsytheCG

#print axioms ForsytheCG.prescribedPeriodicDerivativeSynthesis
