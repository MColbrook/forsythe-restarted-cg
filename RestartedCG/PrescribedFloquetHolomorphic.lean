module

public import RestartedCG.PrescribedFloquetHolomorphicStatement
public import RestartedCG.FloquetScalarBounds
public import RestartedCG.ContourCalculusExponential

@[expose] public section


open Set Metric NormedSpace

namespace ForsytheCG

private theorem dyadicMul (i j : ℤ) :
    supplementDyadic i * supplementDyadic j = supplementDyadic (i+j) :=
  (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm

private theorem dyadicPos (i : ℤ) : 0 < supplementDyadic i := zpow_pos (by norm_num) _
private theorem dyadicLt {i j : ℤ} (h : i < j) : supplementDyadic i < supplementDyadic j :=
  zpow_lt_zpow_right₀ (by norm_num) h

set_option maxHeartbeats 1800000 in
theorem prescribedFloquetHolomorphic : PrescribedFloquetHolomorphic := by
  classical
  intro E _ _ _ _ M R T c r X P B hT hT' hR hInv hNorm
  let Fᵢ := fun i ↦ contourFunction R (c i) (r i)
  let F := fun f : ℂ → ℂ ↦ ∑ i, Fᵢ i f
  let C := supplementDyadic 18100010
  have hT₀ : 0 < T := by linarith
  obtain ⟨hDisj, hPositive, _, _⟩ := prescribedFloquetDisks T hT hT'
  have hr (i : Fin 4) : 0 < r i := by
    fin_cases i <;> first | exact (show (0 : ℝ) < 1/64 by norm_num) |
      exact (show (0 : ℝ) < 1/16 by norm_num)
  have hSphere (i : Fin 4) : sphere (c i) (r i) ⊆ X := by
    intro z hz j hj
    by_cases he : i = j
    · subst j
      exact (not_lt_of_ge (mem_sphere.mp hz).ge) (mem_ball.mp hj)
    · exact Set.disjoint_left.mp (hDisj i j he) (sphere_subset_closedBall hz) (ball_subset_closedBall hj)
  have hCont (i : Fin 4) : ContinuousOn R (sphere (c i) (r i)) := hR.mono (hSphere i)
  have hCalc := finiteContourCalculus E (Fin 4) M R c r hr hDisj hCont hInv
  have hSplit := finiteContourSplit E (Fin 4) M R c r hr hDisj hCont hInv
  have hId : F id = M := hCalc.2.1
  have hScalar (f : ℂ → ℂ) (a : ℂ) : F (a • f) = a • F f := hCalc.2.2.2.1 f a
  have hProject (i : Fin 4) (f : ℂ → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ f (closedBall (c i) (r i))) :
      F f * P i = Fᵢ i f ∧ P i * F f = Fᵢ i f := hCalc.2.2.2.2.2 i f hf
  have hL (i : Fin 4) : AnalyticOnNhd ℂ Complex.log (closedBall (c i) (r i)) :=
    fun z hz ↦ analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl (hPositive i z hz)))
  have hAnalytic (t : ℝ) (i : Fin 4) :
      AnalyticOnNhd ℂ ((↑(t/T) : ℂ) • Complex.log) (closedBall (c i) (r i)) := by
    intro z hz
    exact (show AnalyticAt ℂ (fun _ : ℂ ↦ (↑(t/T) : ℂ)) z from analyticAt_const).smul (hL i z hz)
  have hH (t : ℝ) (i : Fin 4) :
      AnalyticOnNhd ℂ (floquetScalarPower T t) (closedBall (c i) (r i)) := by
    intro z hz
    change AnalyticAt ℂ (Complex.exp ∘ ((↑(t/T) : ℂ) • Complex.log)) z
    exact (hAnalytic t i z hz).cexp
  have hPow (t : ℝ) : F (floquetScalarPower T t) = exp ((t : ℂ) • B) := by
    change F (Complex.exp ∘ ((↑(t/T) : ℂ) • Complex.log)) = _
    calc
      _ = exp (F ((↑(t/T) : ℂ) • Complex.log)) :=
        contourCalculusExponential E (Fin 4) M R c r hr hDisj hCont hInv _ (hAnalytic t)
      _ = _ := by
        rw [hScalar]
        congr 1
        change (↑(t/T) : ℂ) • F Complex.log = (t : ℂ) • (↑T⁻¹ : ℂ) • F Complex.log
        rw [smul_smul, ← Complex.ofReal_mul, div_eq_mul_inv]
  have hExpT : exp ((T : ℂ) • B) = M := by
    rw [← hPow T, ← hId]
    apply Finset.sum_congr rfl
    intro i _
    apply normalizedContourIntegral_congr _ _ _ _ (hr i).le
    intro z hz
    have hn := (floquetScalarBounds T hT hT' i z (sphere_subset_closedBall hz)).1
    have hz₀ : z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/16).trans hn)
    change floquetScalarPower T T z • R z = z • R z
    rw [floquetScalarPower, div_self hT₀.ne', Complex.ofReal_one, one_mul, Complex.exp_log hz₀]
  have hComm (i : Fin 4) : Commute B (P i) := by
    obtain ⟨hLeft,hRight⟩ := hProject i Complex.log hL
    change (((↑T⁻¹ : ℂ) • F Complex.log) * P i) = P i * ((↑T⁻¹ : ℂ) • F Complex.log)
    rw [smul_mul_assoc, mul_smul_comm, hLeft, hRight]
  have hS : ∑ i : Fin 4, r i ≤ 1 := by
    rw [Fin.sum_univ_four]
    change (1/64 : ℝ)+1/16+1/16+1/16 ≤ 1
    norm_num
  have hSum (I : Finset (Fin 4)) (f : ℂ → ℂ) (a : ℝ) (ha : 0 ≤ a)
      (hf : ∀ i ∈ I, ∀ z ∈ sphere (c i) (r i), ‖f z‖ ≤ a) :
      ‖∑ i ∈ I, Fᵢ i f‖ ≤ (∑ i ∈ I, r i)*(a*C) := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ normContourFunction_le R (c i) (r i) f a C
      (hr i).le ha (hf i hi) (fun z hz ↦ hNorm z (hSphere i hz))
  have hCommon (f : ℂ → ℂ) (a : ℝ) (ha : 0 ≤ a)
      (hf : ∀ i z, z ∈ sphere (c i) (r i) → ‖f z‖ ≤ a) : ‖F f‖ ≤ a*C := by
    exact (hSum Finset.univ f a ha (fun i _ ↦ hf i)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hS (mul_nonneg ha (dyadicPos _).le))
  have hB : ‖B‖ < supplementDyadic 18200000 := by
    change ‖(↑T⁻¹ : ℂ) • F Complex.log‖ < _
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hT₀.le)]
    have hlog : ‖F Complex.log‖ ≤ 12*C := hCommon Complex.log 12 (by norm_num) fun i z hz ↦
      (floquetScalarBounds T hT hT' i z (sphere_subset_closedBall hz)).2.2.1.le
    have hTinv : T⁻¹ ≤ 1 := (inv_le_one₀ hT₀).2 (by linarith)
    calc
      _ ≤ 1*(12*C) := mul_le_mul hTinv hlog (norm_nonneg _) zero_le_one
      _ ≤ 16*C := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) (dyadicPos _).le
      _ = supplementDyadic 18100014 := by
        change 16 * supplementDyadic 18100010 = _
        rw [show (16 : ℝ) = supplementDyadic 4 by norm_num [supplementDyadic],dyadicMul]
        congr 1 <;> norm_num
      _ < _ := dyadicLt (by norm_num)
  have hE : 128*C < supplementDyadic 18200010 := by
    change 128 * supplementDyadic 18100010 < _
    rw [show (128 : ℝ) = supplementDyadic 7 by norm_num [supplementDyadic],dyadicMul]
    exact dyadicLt (by norm_num)
  refine ⟨hExpT,fun i ↦ ⟨(hSplit.2.1 i).1,hComm i⟩,hB,?_,?_,?_⟩
  · intro t ht
    rw [← hPow, ← hPow]
    constructor
    · exact (hCommon _ 128 (by norm_num) (fun i z hz ↦
        ((floquetScalarBounds T hT hT' i z (sphere_subset_closedBall hz)).2.2.2.1 t ht).1)).trans_lt hE
    · exact (hCommon _ 128 (by norm_num) (fun i z hz ↦
        ((floquetScalarBounds T hT hT' i z (sphere_subset_closedBall hz)).2.2.2.1 t ht).2)).trans_lt hE
  · intro t ht
    rw [← hPow, (hProject 0 _ (hH t)).1]
    have hb := normContourFunction_le R (c 0) (r 0) (floquetScalarPower T t) (Real.exp (-(7*t/8))) C
      (hr 0).le (Real.exp_pos _).le
      (fun z hz ↦ (floquetScalarBounds T hT hT' 0 z (sphere_subset_closedBall hz)).2.2.2.2.1 rfl t ht)
      (fun z hz ↦ hNorm z (hSphere 0 hz))
    apply hb.trans_eq
    change (1/64 : ℝ)*(Real.exp (-(7*t/8))*supplementDyadic 18100010) = _
    rw [show (1/64 : ℝ) = supplementDyadic (-6) by norm_num [supplementDyadic]]
    rw [mul_left_comm,dyadicMul,mul_comm]
    congr 1 <;> norm_num
  · intro t ht
    let I := (Finset.univ : Finset (Fin 4)).erase 0
    have he : (1 : E →L[ℂ] E)-P 0 = ∑ i ∈ I, P i := by
      rw [← hSplit.1, Finset.sum_erase_eq_sub (Finset.mem_univ 0)]
    have hSumEq : ∑ i ∈ I, r i = (3/16 : ℝ) := by
      change (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase 0, r i) = _
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), Fin.sum_univ_four]
      change (1/64 : ℝ)+1/16+1/16+1/16-1/64 = _
      norm_num
    rw [← hPow, he, Finset.mul_sum]
    simp_rw [(hProject _ _ (hH (-t))).1]
    apply (hSum I _ _ (Real.exp_pos (t/8)).le fun i hi z hz ↦
      (floquetScalarBounds T hT hT' i z (sphere_subset_closedBall hz)).2.2.2.2.2
        (Finset.ne_of_mem_erase hi) t ht).trans_eq
    rw [hSumEq]
    change (3/16 : ℝ)*(Real.exp (t/8)*supplementDyadic 18100010) = _
    rw [div_eq_mul_inv, show (16 : ℝ)⁻¹ = supplementDyadic (-4) by norm_num [supplementDyadic]]
    calc
      _ = (3*((supplementDyadic (-4))*supplementDyadic 18100010))*Real.exp (t/8) := by ring
      _ = _ := by rw [dyadicMul]; congr 2 <;> norm_num

end ForsytheCG
