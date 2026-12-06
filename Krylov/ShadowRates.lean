module
public import Krylov.ShadowBlocks

/-! The uniform variational estimates below use the companion proof of
ForsytheCG.periodicVariationalEstimates with an arbitrary lower radius
for the spectral splitting. -/

@[expose] public section
namespace KrylovAnalysis
open ForsytheCG RestartedCG Set
open scoped Topology BigOperators

open Set

/-- Uniform variational estimates and bounded Green operators for all
phases of a finite-dimensional periodic linear equation. -/
def VariationalWithRate : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (A : ℝ → E →L[ℝ] E) (T M ξ : ℝ), 0 ≤ ξ → ξ < 1 →
      Continuous A → Function.Periodic A T → 0 < T → 1 ≤ M →
      (∀ t, ‖A t‖ ≤ M) → (∀ s t, ‖A s - A t‖ ≤ M ^ 2 * |s - t|) →
      ∃ (ρ B D J Q : ℝ) (V : ℝ → ℝ → E →L[ℝ] E),
        ξ < ρ ∧ ρ < 1 ∧ 1 ≤ B ∧ 0 ≤ D ∧ 0 ≤ J ∧ 1 ≤ Q ∧
        ∀ φ ∈ Icc (0 : ℝ) T,
          V φ 0 = 1 ∧
          (∀ s ∈ Icc (0 : ℝ) (T + 1), ‖V φ s‖ ≤ B) ∧
          (∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ t ∈ Icc (0 : ℝ) (T + 1),
            ‖V φ s - V φ t‖ ≤ D * |s - t|) ∧
          (∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ h : ℝ, s + h ∈ Icc (0 : ℝ) (T + 1) →
            ‖V φ (s + h) - (1 + h • A (φ + s)) * V φ s‖ ≤ J * h ^ 2) ∧
          ∃ K : RestartedCG.ShadowingSequence E →L[ℝ] RestartedCG.ShadowingSequence E,
            ‖K‖ ≤ Q ∧
            ∀ f j, RestartedCG.shadowingCoordinate ρ (K f) (j + 1) -
                V φ T (RestartedCG.shadowingCoordinate ρ (K f) j) =
              RestartedCG.shadowingCoordinate ρ f j

open Set RestartedCG

theorem variationalWithRate : VariationalWithRate := by
  intro E _ _ _ A T M ξ hξ hξ1 hA hPer hT hM hABound hALip
  let 𝓐 := E →L[ℝ] E
  obtain ⟨X, Y, hX, hY, hX0, hY0, hDX, hDY, hInv, hShift⟩ :=
    periodicLinearFundamentalSolution 𝓐 A T hA hT hPer
  let Ω := Icc (0 : ℝ) (2 * T + 1)
  obtain ⟨Cx, hCx⟩ := (isCompact_Icc : IsCompact Ω).exists_bound_of_continuousOn hX.continuousOn
  obtain ⟨Cy, hCy⟩ := (isCompact_Icc : IsCompact Ω).exists_bound_of_continuousOn hY.continuousOn
  let C := max 1 (max Cx Cy)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC : 0 ≤ C := zero_le_one.trans hC1
  have hXBound (s : ℝ) (hs : s ∈ Ω) : ‖X s‖ ≤ C :=
    (hCx s hs).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hYBound (s : ℝ) (hs : s ∈ Ω) : ‖Y s‖ ≤ C :=
    (hCy s hs).trans ((le_max_right _ _).trans (le_max_right _ _))
  let B := C ^ 2
  have hB : 1 ≤ B := by
    dsimp only [B]
    nlinarith only [hC1, sq_nonneg (C - 1)]
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let D := M * B
  let J := 2 * M ^ 2 * B
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hD : 0 ≤ D := mul_nonneg hM0 hB0
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let V (φ s : ℝ) := X (φ + s) * Y φ
  obtain ⟨ρ, K₀, hρT, hρ1, hK₀⟩ :=
    realMonodromyRightInverse E (X T) ξ hξ hξ1
  let Q := C ^ 2 * ‖K₀‖ + 1
  have hQ : 1 ≤ Q := by
    dsimp only [Q]
    linarith [mul_nonneg (sq_nonneg C) (norm_nonneg K₀)]
  refine ⟨ρ, B, D, J, Q, V, hρT, hρ1, hB, hD, hJ, hQ, ?_⟩
  intro φ hφ
  have hφΩ : φ ∈ Ω := ⟨hφ.1, by linarith [hφ.2, hT]⟩
  have hsΩ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T + 1)) : φ + s ∈ Ω :=
    ⟨add_nonneg hφ.1 hs.1, by linarith [hφ.2, hs.2]⟩
  have hV0 : V φ 0 = 1 := by simpa only [V, add_zero] using (hInv φ hφΩ).1
  have hv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T + 1)) : ‖V φ s‖ ≤ B := by
    have hv₁ := hXBound (φ + s) (hsΩ s hs)
    have hv₂ := hYBound φ hφΩ
    exact (norm_mul_le _ _).trans (by
      rw [show B = C * C from pow_two C]
      exact mul_le_mul hv₁ hv₂ (norm_nonneg _) hC)
  let W (s : ℝ) := A (φ + s) * V φ s
  have hVDer (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T + 1)) : HasDerivAt (V φ) (W s) s := by
    have ht := (hDX (φ + s) (hsΩ s hs)).scomp s
      (show HasDerivAt (fun u : ℝ ↦ φ + u) 1 s from (hasDerivAt_id s).const_add φ)
    simpa only [V, W, Function.comp_def, one_smul, mul_assoc] using ht.mul_const (Y φ)
  have hW (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T + 1)) : ‖W s‖ ≤ D :=
    (norm_mul_le _ _).trans (mul_le_mul (hABound _) (hv s hs) (norm_nonneg _) hM0)
  have hLip (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T + 1))
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T + 1)) : ‖V φ s - V φ t‖ ≤ D * |s - t| := by
    rw [← Real.norm_eq_abs]
    exact (convex_Icc (0 : ℝ) (T + 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := V φ) (f' := fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ (W s))
      (fun s hs ↦ (hVDer s hs).hasFDerivAt.hasFDerivWithinAt)
      (fun s hs ↦ by simpa only [ContinuousLinearMap.norm_toSpanSingleton] using hW s hs)
      ht hs
  have hWlip (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T + 1))
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T + 1)) : ‖W s - W t‖ ≤ J * |s - t| := by
    have hEq : W s - W t =
        (A (φ + s) - A (φ + t)) * V φ s + A (φ + t) * (V φ s - V φ t) := by
      dsimp only [W]
      noncomm_ring
    have hAL : ‖A (φ + s) - A (φ + t)‖ ≤ M ^ 2 * |s - t| := by
      simpa only [add_sub_add_left_eq_sub] using hALip (φ + s) (φ + t)
    rw [hEq]
    calc
      _ ≤ ‖(A (φ + s) - A (φ + t)) * V φ s‖ + ‖A (φ + t) * (V φ s - V φ t)‖ :=
        norm_add_le _ _
      _ ≤ (M ^ 2 * |s - t|) * B + M * (D * |s - t|) :=
        add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul hAL (hv s hs) (norm_nonneg _) (by positivity)))
          ((norm_mul_le _ _).trans
            (mul_le_mul (hABound _) (hLip s hs t ht) (norm_nonneg _) hM0))
      _ = J * |s - t| := by dsimp only [J, D]; ring
  refine ⟨hV0, hv, hLip, ?_, ?_⟩
  · intro s hs h hsh
    have hSegment : segment ℝ s (s + h) ⊆ Icc (0 : ℝ) (T + 1) :=
      (convex_Icc _ _).segment_subset hs hsh
    have hDeriv (t : ℝ) (ht : t ∈ segment ℝ s (s + h)) :
        ‖ContinuousLinearMap.toSpanSingleton ℝ (W t) -
          ContinuousLinearMap.toSpanSingleton ℝ (W s)‖ ≤ J * |h| := by
      have heq :
          ContinuousLinearMap.toSpanSingleton ℝ (W t) -
            ContinuousLinearMap.toSpanSingleton ℝ (W s) =
            ContinuousLinearMap.toSpanSingleton ℝ (W t - W s) := by
        apply ContinuousLinearMap.ext
        intro u
        simp [ContinuousLinearMap.toSpanSingleton_apply, smul_sub]
      rw [heq, ContinuousLinearMap.norm_toSpanSingleton]
      apply (hWlip t (hSegment ht) s hs).trans
      apply mul_le_mul_of_nonneg_left _ hJ
      simpa only [Real.norm_eq_abs, add_sub_cancel_left] using norm_sub_le_of_mem_segment ht
    have hMV := (convex_segment s (s + h)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := V φ) (f' := fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (W t))
      (φ := ContinuousLinearMap.toSpanSingleton ℝ (W s))
      (fun t ht ↦ (hVDer t (hSegment ht)).hasFDerivAt.hasFDerivWithinAt) hDeriv
      (left_mem_segment ℝ s (s + h)) (right_mem_segment ℝ s (s + h))
    rw [add_mul, one_mul, smul_mul_assoc, sub_add_eq_sub_sub]
    have hAbs : |h| * |h| = h ^ 2 := (pow_two |h|).symm.trans (sq_abs h)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, add_sub_cancel_left, Real.norm_eq_abs,
      mul_assoc, hAbs, W] using hMV
  · have hComm : X φ * X T = V φ T * X φ := by
      dsimp only [V]
      rw [hShift φ hφ, mul_assoc (X φ * X T), (hInv φ hφΩ).2, mul_one]
    obtain ⟨K, hK, hk⟩ := shadowingRightInverseConjugacy E (X φ) (Y φ) (X T) (V φ T) ρ K₀
      (fun x ↦ DFunLike.congr_fun (hInv φ hφΩ).1 x)
      (fun x ↦ DFunLike.congr_fun hComm x)
      hK₀
    refine ⟨K, hK.trans ?_, hk⟩
    calc
      ‖X φ‖ * ‖K₀‖ * ‖Y φ‖ ≤ C * ‖K₀‖ * C :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hXBound φ hφΩ) (norm_nonneg K₀))
          (hYBound φ hφΩ) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
      _ = C ^ 2 * ‖K₀‖ := by ring
      _ ≤ Q := by dsimp only [Q]; linarith

/-- Error after factoring out the Euler step. This form also covers fractional exponents. -/
def Consistency {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (G : E → E) (F : ℕ → E → E) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
    ContDiffOn ℝ 1 (F n) U ∧ ∀ x ∈ U,
      ‖F n x - (x + (n : ℝ)⁻¹ • G x)‖ ≤ C * (((n : ℝ)⁻¹ ^ β) * (n : ℝ)⁻¹) ∧
      ‖fderiv ℝ (F n) x - (1 + (n : ℝ)⁻¹ • fderiv ℝ G x)‖ ≤
        C * (((n : ℝ)⁻¹ ^ β) * (n : ℝ)⁻¹)

theorem inv_le_power {x β : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hβ : 0 ≤ β) (hb : β ≤ 1) :
    x ≤ x ^ β := by simpa using Real.rpow_le_rpow_of_exponent_ge' hx hx1 hβ hb

theorem tailSmall {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    ∃ N : ℕ, ∀ n ≥ N, (n : ℝ)⁻¹ ^ β ≤ d := by
  have hl := (tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop
  have he := hl.eventually (gt_mem_nhds hd)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 he
  exact ⟨N, fun n hn ↦ by
    simpa [Real.inv_rpow (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
      using (hN n hn).le⟩

end KrylovAnalysis
