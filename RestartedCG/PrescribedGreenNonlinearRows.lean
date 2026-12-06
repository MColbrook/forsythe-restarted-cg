module

public import RestartedCG.PrescribedGreenNonlinearRowsStatement
public import RestartedCG.PrescribedGreenLinearRows
public import RestartedCG.QuarticExampleContractions
public import RestartedCG.SupplementDyadic

@[expose] public section


namespace ForsytheCG

open scoped ENNReal

private theorem greenStartPositive : 0 < prescribedStart := prescribedCGScales.2.2.1

private theorem greenScalePositiveNat : 0 < prescribedScale := prescribedCGScales.2.1

private theorem greenStartDyadic : (prescribedStart : ℝ) = supplementDyadic 1200000000 :=
  prescribedCGScales.2.2.2.2.2

private theorem greenScaleDyadic : (prescribedScale : ℝ) = supplementDyadic 600000000 :=
  prescribedCGScales.2.2.2.2.1

attribute [local irreducible] prescribedStart prescribedScale

private theorem greenStartSqrt : Real.sqrt (prescribedStart : ℝ) = (prescribedScale : ℝ) := by
  have hDyadic : supplementDyadic 1200000000 = supplementDyadic 600000000 ^ 2 := by
    rw [pow_two]
    exact zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) (600000000 : ℤ) (600000000 : ℤ)
  have hNN : 0 ≤ supplementDyadic 600000000 := zpow_nonneg (show 0 ≤ (2 : ℝ) by norm_num) _
  rw [greenStartDyadic, greenScaleDyadic, hDyadic]
  exact Real.sqrt_sq hNN

private theorem greenCoordinateNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : RestartedCG.ShadowingSequence E) (k : ℕ) :
    ‖prescribedGreenCoordinate u k‖ ≤ (Real.sqrt ((prescribedStart + k : ℕ) : ℝ))⁻¹ * ‖u‖ := by
  rw [prescribedGreenCoordinate, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (p := ∞) ENNReal.top_ne_zero u k) (by positivity)

private theorem greenCoordinateDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : RestartedCG.ShadowingSequence E) (k : ℕ) :
    ‖prescribedGreenCoordinate u k - prescribedGreenCoordinate v k‖ ≤
      (Real.sqrt ((prescribedStart + k : ℕ) : ℝ))⁻¹ * ‖u - v‖ := by
  simpa only [prescribedGreenCoordinate, lp.coeFn_sub, Pi.sub_apply, smul_sub] using greenCoordinateNorm (u - v) k

theorem prescribedGreenNonlinearRows : PrescribedGreenNonlinearRows := by
  intro E _ _ _ st cu nonlinear remainder N M K C_conv L R δ hSt hCu hValue hDiff
  have hK : 0 ≤ K := by dsimp [K, supplementDyadic]; positivity
  have hL : 0 ≤ L := by dsimp [L, supplementDyadic]; positivity
  have hR : 0 ≤ R := by dsimp [R, supplementDyadic]; positivity
  have hM : 0 < M := Nat.cast_pos.mpr greenScalePositiveNat
  let t (i : ℕ) : ℝ := (N + i : ℕ)
  let w (i : ℕ) : ℝ := Real.sqrt (t i)
  let g (u : RestartedCG.ShadowingSequence E) (i : ℕ) : E :=
    prescribedGreenForce nonlinear remainder (N + i) (prescribedGreenCoordinate u i)
  have ht (i : ℕ) : 0 < t i := by
    dsimp only [t]
    exact_mod_cast (greenStartPositive.trans_le (Nat.le_add_right N i))
  have hw (i : ℕ) : 0 < w i := Real.sqrt_pos.mpr (ht i)
  have hw₂ (i : ℕ) : (w i)⁻¹ ^ 2 = (t i)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (ht i).le]
  have hwM (i : ℕ) : M ≤ w i := by
    change (prescribedScale : ℝ) ≤ w i
    rw [← greenStartSqrt]
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_add_right N i))
  have hδ : M⁻¹ ≤ δ := by
    dsimp only [M, δ]
    rw [greenScaleDyadic, supplementDyadic, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hx (u : RestartedCG.ShadowingSequence E) (hu : ‖u‖ ≤ 1) (i : ℕ) :
      ‖prescribedGreenCoordinate u i‖ ≤ (w i)⁻¹ := by
    have hh : ‖prescribedGreenCoordinate u i‖ ≤ (w i)⁻¹ * ‖u‖ := greenCoordinateNorm u i
    exact hh.trans ((mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr (hw i).le)).trans_eq (mul_one _))
  have hxδ (u : RestartedCG.ShadowingSequence E) (hu : ‖u‖ ≤ 1) (i : ℕ) :
      ‖prescribedGreenCoordinate u i‖ ≤ δ :=
    (hx u hu i).trans ((inv_anti₀ hM (hwM i)).trans hδ)
  have hg (u : RestartedCG.ShadowingSequence E) (hu : ‖u‖ ≤ 1) (i : ℕ) :
      ‖g u i‖ ≤ (L + R) / (t i)^2 := by
    obtain ⟨hN, hRem⟩ := hValue (N + i) (prescribedGreenCoordinate u i) (Nat.le_add_right _ _) (hxδ u hu i)
    have hN' : ‖nonlinear (N + i) (prescribedGreenCoordinate u i)‖ ≤ L * (t i)⁻¹ := by
      rw [← hw₂ i]
      exact hN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx u hu i) 2) hL)
    dsimp only [g, prescribedGreenForce]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (ht i).le), abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (t i)))]
    have h := add_le_add (mul_le_mul_of_nonneg_left hN' (inv_nonneg.mpr (ht i).le))
      (mul_le_mul_of_nonneg_left hRem (inv_nonneg.mpr (sq_nonneg (t i))))
    exact h.trans_eq (by field_simp [(ht i).ne'])
  have hgDiff (u v : RestartedCG.ShadowingSequence E) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (i : ℕ) :
      ‖g u i - g v i‖ ≤ ((2 * L + R / M) * ‖u - v‖) / (t i)^2 := by
    let x := prescribedGreenCoordinate u i
    let y := prescribedGreenCoordinate v i
    obtain ⟨hN, hRem⟩ := hDiff (N + i) x y (Nat.le_add_right _ _) (hxδ u hu i) (hxδ v hv i)
    have hxy : ‖x - y‖ ≤ (w i)⁻¹ * ‖u - v‖ := greenCoordinateDiff u v i
    have hN' : ‖nonlinear (N + i) x - nonlinear (N + i) y‖ ≤ 2 * L * (t i)⁻¹ * ‖u - v‖ := by
      have hXYsum : ‖x‖ + ‖y‖ ≤ (w i)⁻¹ + (w i)⁻¹ := add_le_add (hx u hu i) (hx v hv i)
      have hSumNonneg : 0 ≤ L * ((w i)⁻¹ + (w i)⁻¹) :=
        mul_nonneg hL (add_nonneg (inv_nonneg.mpr (hw i).le) (inv_nonneg.mpr (hw i).le))
      refine hN.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hXYsum hL) hxy
        (norm_nonneg _) hSumNonneg).trans_eq ?_)
      rw [← hw₂ i]
      ring
    have hRem' : ‖remainder (N + i) x - remainder (N + i) y‖ ≤ R * (M⁻¹ * ‖u - v‖) :=
      hRem.trans (mul_le_mul_of_nonneg_left (hxy.trans (mul_le_mul_of_nonneg_right
        (inv_anti₀ hM (hwM i)) (norm_nonneg _))) hR)
    have hAlg : g u i - g v i =
        (t i)⁻¹ • (nonlinear (N + i) x - nonlinear (N + i) y) +
          ((t i)^2)⁻¹ • (remainder (N + i) x - remainder (N + i) y) := by
      simp only [g, prescribedGreenForce, x, y, t, smul_sub]
      abel
    rw [hAlg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (ht i).le), abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (t i)))]
    have h := add_le_add (mul_le_mul_of_nonneg_left hN' (inv_nonneg.mpr (ht i).le))
      (mul_le_mul_of_nonneg_left hRem' (inv_nonneg.mpr (sq_nonneg (t i))))
    exact h.trans_eq (by field_simp [(ht i).ne', hM.ne'])
  have hRows (u : RestartedCG.ShadowingSequence E) (hu : ‖u‖ ≤ 1) (k : ℕ) :=
    prescribedGreenLinearRows E N K (L + R) st cu (g u) greenStartPositive
      hK (add_nonneg hL hR) hSt hCu (hg u hu) k
  refine ⟨fun u hu k ↦ (hRows u hu k).1, fun u hu k ↦ ?_, ?_⟩
  · have h := (hRows u hu k).2
    have hwN : Real.sqrt (N : ℝ) = M := greenStartSqrt
    rw [hwN] at h
    exact h
  · intro u v hu hv k
    have hCD : 0 ≤ (2 * L + R / M) * ‖u - v‖ :=
      mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hL) (div_nonneg hR hM.le)) (norm_nonneg _)
    have h := (prescribedGreenLinearRows E N K ((2 * L + R / M) * ‖u - v‖) st cu
      (fun i ↦ g u i - g v i) greenStartPositive hK hCD hSt hCu (hgDiff u v hu hv) k).2
    have hEq : prescribedGreenOutput st cu nonlinear remainder u k -
        prescribedGreenOutput st cu nonlinear remainder v k =
        w k • ((∑ i ∈ Finset.range k, st (N + k) (N + i + 1) (g u i - g v i)) -
          ∑' i : ℕ, cu (N + k) (N + (k + i) + 1) (g u (k + i) - g v (k + i))) := by
      dsimp only [prescribedGreenOutput, prescribedGreenBackwardTerm]
      simp only [map_sub, Finset.sum_sub_distrib,
        (hRows u hu k).1.tsum_sub (hRows v hv k).1, g, t, w, N, ← smul_sub]
      congr 1
      abel
    rw [hEq]
    refine h.trans_eq ?_
    have hwN : Real.sqrt (N : ℝ) = M := greenStartSqrt
    rw [hwN]
    dsimp only [C_conv]
    field_simp [hM.ne']

end ForsytheCG
