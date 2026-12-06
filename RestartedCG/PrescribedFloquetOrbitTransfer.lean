module

public import RestartedCG.PrescribedFloquetOrbitTransferStatement
public import RestartedCG.QuarticExampleContractions

@[expose] public section


namespace ForsytheCG

open Filter
open scoped Topology ENNReal

private theorem transferStartPositive : 0 < prescribedStart := prescribedCGScales.2.2.1

private theorem transferScalePositive : 0 < (prescribedScale : ℝ) :=
  Nat.cast_pos.mpr (show 0 < prescribedScale from prescribedCGScales.2.1)

private theorem transferStartDyadic : (prescribedStart : ℝ) = supplementDyadic 1200000000 :=
  prescribedCGScales.2.2.2.2.2

private theorem transferScaleDyadic : (prescribedScale : ℝ) = supplementDyadic 600000000 :=
  prescribedCGScales.2.2.2.2.1

attribute [local irreducible] prescribedStart prescribedScale

theorem prescribedFloquetOrbitTransfer : PrescribedFloquetOrbitTransfer := by
  intro E I _ _ _ F γ P Q S A f weight K N δ w reconstruct error admissible hK hP hF hPos hFixed
  have ht (k : ℕ) : (0 : ℝ) < ((N + k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (transferStartPositive.trans_le (Nat.le_add_right N k))
  have hw (k : ℕ) : 0 < w k := Real.sqrt_pos.mpr (ht k)
  have hSqrtN : Real.sqrt (N : ℝ) = (prescribedScale : ℝ) := by
    have hDyadic : supplementDyadic 1200000000 = supplementDyadic 600000000 ^ 2 := by
      rw [pow_two]
      exact zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) (600000000 : ℤ) (600000000 : ℤ)
    change Real.sqrt (prescribedStart : ℝ) = _
    have hNN : 0 ≤ supplementDyadic 600000000 := zpow_nonneg (show 0 ≤ (2 : ℝ) by norm_num) _
    rw [transferStartDyadic, transferScaleDyadic, hDyadic]
    exact Real.sqrt_sq hNN
  have hwδ (k : ℕ) : (w k)⁻¹ ≤ δ := by
    have hScale : (prescribedScale : ℝ) ≤ w k := by
      rw [← hSqrtN]
      exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_add_right _ _))
    refine (inv_anti₀ transferScalePositive hScale).trans ?_
    dsimp only [δ]
    rw [transferScaleDyadic, supplementDyadic, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hRecover (k : ℕ) (z : E) : reconstruct k (error k z) = z := by
    have h := congrArg (fun L : E →L[ℝ] E ↦ L (z - γ k)) (hP k).1
    change P k (Q k (z - γ k)) = z - γ k at h
    dsimp only [reconstruct, error]
    rw [h]
    abel
  have hInverse (k : ℕ) (x : E) : error k (reconstruct k x) = x := by
    have h := congrArg (fun L : E →L[ℝ] E ↦ L x) (hP k).2.1
    change Q k (P k x) = x at h
    dsimp only [reconstruct, error]
    rw [add_sub_cancel_left, h]
  have hCoordBound (u : RestartedCG.ShadowingSequence E) (hu : ‖u‖ ≤ 1) (k : ℕ) :
      ‖prescribedGreenCoordinate u k‖ ≤ (w k)⁻¹ := by
    have hk : ‖u k‖ ≤ 1 := (lp.norm_apply_le_norm (p := ∞) ENNReal.top_ne_zero u k).trans hu
    change ‖(w k)⁻¹ • u k‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hw k).le)]
    exact (mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr (hw k).le)).trans_eq (mul_one _)
  obtain ⟨u₀, hu₀, huUnique⟩ := hFixed
  let z₀ (k : ℕ) := reconstruct k (prescribedGreenCoordinate u₀ k)
  have hz₀ : admissible z₀ := by
    refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · change ‖error k (reconstruct k (prescribedGreenCoordinate u₀ k))‖ ≤ _
      rw [hInverse]
      exact hCoordBound u₀ hu₀.1 k
    · change S (error 0 (reconstruct 0 (prescribedGreenCoordinate u₀ 0))) = 0
      rw [hInverse]
      exact hu₀.2.1
    · change reconstruct (k + 1) (prescribedGreenCoordinate u₀ (k + 1)) =
        F k (reconstruct k (prescribedGreenCoordinate u₀ k))
      rw [hF k _ ((hCoordBound u₀ hu₀.1 k).trans (hwδ k)), hu₀.2.2]
  refine ⟨⟨z₀, hz₀, ?_⟩, ?_⟩
  · intro z hz
    let v (k : ℕ) : E := w k • error k (z k)
    have hv (k : ℕ) : ‖v k‖ ≤ 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw k)]
      exact (mul_le_mul_of_nonneg_left (hz.1 k) (hw k).le).trans_eq (mul_inv_cancel₀ (hw k).ne')
    let u : RestartedCG.ShadowingSequence E := ⟨v, memℓp_infty ⟨1, by
      rintro _ ⟨k, rfl⟩
      exact hv k⟩⟩
    have hu : ‖u‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one hv
    have hCoord (k : ℕ) : prescribedGreenCoordinate u k = error k (z k) := by
      change (w k)⁻¹ • (w k • error k (z k)) = _
      rw [smul_smul, inv_mul_cancel₀ (hw k).ne', one_smul]
    have hStep (k : ℕ) :
        prescribedGreenCoordinate u (k+1) = A k (prescribedGreenCoordinate u k) + f k (prescribedGreenCoordinate u k) := by
      rw [hCoord, hCoord]
      calc
        _ = error (k + 1) (F k (reconstruct k (error k (z k)))) :=
          congrArg (error (k + 1)) ((hz.2.2 k).trans (congrArg (F k) (hRecover k (z k)).symm))
        _ = _ := by rw [hF k _ ((hz.1 k).trans (hwδ k)), hInverse]
    have huEq : u = u₀ := huUnique u ⟨hu, by rw [hCoord]; exact hz.2.1, hStep⟩
    funext k
    change z k = reconstruct k (prescribedGreenCoordinate u₀ k)
    rw [← huEq, hCoord, hRecover]
  · intro z hz
    have hTube (k : ℕ) : ‖z k - γ k‖ ≤ K * (w k)⁻¹ := by
      nth_rw 1 [← hRecover k (z k)]
      dsimp only [reconstruct]
      rw [add_sub_cancel_left]
      exact ((P k).le_opNorm _).trans (mul_le_mul (hP k).2.2 (hz.1 k) (norm_nonneg _) hK)
    refine ⟨?_, fun k i ↦ hPos k (z k) (hTube k) i⟩
    have hShift : Tendsto (fun k : ℕ ↦ N + k) atTop atTop := by
      rw [show (fun k : ℕ ↦ N + k) = (fun k : ℕ ↦ k + N) from funext (Nat.add_comm N)]
      exact tendsto_add_atTop_nat N
    have htInf : Tendsto (fun k : ℕ ↦ ((N + k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hShift
    have hInv : Tendsto (fun k ↦ K * (w k)⁻¹) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/2 by norm_num)).comp htInf).const_mul K
      simpa only [Function.comp_def, mul_zero, Real.rpow_neg (ht _).le, Real.sqrt_eq_rpow, w] using h
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun k ↦ norm_nonneg _) hTube hInv)

end ForsytheCG
