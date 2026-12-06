module

public import RestartedCG.PrescribedGaugeRealizationStatement
public import RestartedCG.QuarticExampleRealFourierSpace

@[expose] public section


open scoped ENNReal

namespace ForsytheCG

set_option maxHeartbeats 1200000 in
theorem prescribedGaugeRealization : PrescribedGaugeRealization := by
  intro E _ _ κ a u hReal hGauge hSum
  let w := periodicH1Weight
  let x := fun k : ℤ ↦ Real.sqrt (w k) • u k
  have hW (k : ℤ) : 0 < w k := by
    change 0 < (2*Real.pi)*(1+(k : ℝ)^2)
    positivity
  have hEven (k : ℤ) : w (-k) = w k := by simp [w,periodicH1Weight]
  have hNorm (k : ℤ) : ‖x k‖^2 = (2*Real.pi)*((1+(k : ℝ)^2)*‖u k‖^2) := by
    rw [show x k = Real.sqrt (w k) • u k from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hW k).le]
    unfold w periodicH1Weight
    ring
  have hLp : Memℓp x 2 := (memℓp_gen_iff (by norm_num)).2 (by
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    rw [funext hNorm]
    exact hSum.mul_left (2*Real.pi))
  let f : PeriodicCoefficientSpace E := ⟨x,hLp⟩
  have hf : f ∈ realPeriodicCoefficientSpace κ := by
    rw [realPeriodicCoefficientSpace,Submodule.mem_iInf]
    intro k
    change x (-k) - κ (x k) = 0
    rw [sub_eq_zero]
    simp only [x,hEven,hReal,map_smul]
  let r : realPeriodicCoefficientSpace κ := ⟨f,hf⟩
  have hr : r ∈ (realPeriodicFirstMode κ a).ker := by
    change a (x 1) = 0
    simp only [x,map_smul,hGauge,smul_zero]
  let h : (realPeriodicFirstMode κ a).ker := ⟨r,hr⟩
  have hDecode (k : ℤ) : periodicDecodedCoefficient periodicH1Weight (h.val.val) k = u k := by
    change (Real.sqrt (w k))⁻¹ • (Real.sqrt (w k) • u k) = u k
    rw [smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.2 (hW k)).ne',one_smul]
  refine ⟨h,hDecode,?_⟩
  have hP := periodicCoefficientParseval E w hW f
  have hPf (k : ℤ) : periodicDecodedCoefficient w f k = u k := hDecode k
  simp only [hPf] at hP
  have hQ := hSum.hasSum.mul_left (2*Real.pi)
  have hh : (fun k : ℤ ↦ w k*‖u k‖^2) =
      (fun k : ℤ ↦ (2*Real.pi)*((1+(k : ℝ)^2)*‖u k‖^2)) := by
    funext k
    unfold w periodicH1Weight
    ring
  rw [hh] at hP
  change ‖f‖ = _
  rw [← hP.unique hQ,Real.sqrt_sq (norm_nonneg _)]

end ForsytheCG
