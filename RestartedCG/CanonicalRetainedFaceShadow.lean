module

public import RestartedCG.CanonicalRetainedFaceShadowStatement
public import RestartedCG.CanonicalFaceReturnCubeZero
public import RestartedCG.LocalCompactWeightShadow
public import RestartedCG.FiniteAffineWeightChart
public import RestartedCG.CanonicalZeroExtension

@[expose] public section


open Filter Set Polynomial ProofProject
open scoped BigOperators NNReal Topology

namespace RestartedCG

theorem canonicalRetainedFaceShadow : CanonicalRetainedFaceShadow := by
  intro ι _ _ J p s lam x K C θ hNE W T H P G hK hNear hData hPositive hRatio hC hθ hθ1 hDef
  let V := {i : ι // i ≠ (p : ι)} → ℝ
  let D := weightCoordinatesWithout (p : ι)
  let _ : Nonempty {i : ι // i ≠ (p : ι)} := hNE
  obtain ⟨hSum, hDW, hWD, hW, hD, k, hL⟩ := finiteAffineWeightChart (p : ι)
  obtain ⟨_, _, hCoreWD, _, _, _⟩ := finiteAffineWeightChart p
  have hMonoSum (v : ι → ℝ) (hv : H v ≠ 0) : (∑ i, T v i) = 1 := by
    simp only [T, generalMonicSquaredWeightMap, ← Finset.sum_div]
    exact div_self hv
  have hRegular (u : V) (hu : u ∈ K) :
      ContDiffAt ℝ 1 G u ∧ G u = u ∧ (fderiv ℝ G u - 1) ^ 3 = 0 := by
    obtain ⟨hSupport, hd₀, hd₁, hH₀, hH₁eq, hQ₀, hQ₁⟩ := hData u hu
    have hH₁ : 0 < H (T (W u)) := hH₁eq ▸ hH₀
    have hT : AnalyticAt ℝ T (W u) := analyticAt_generalMonicSquaredWeightMap s lam hd₀ hH₀.ne'
    have hT₂ : AnalyticAt ℝ (T ∘ T) (W u) :=
      (analyticAt_generalMonicSquaredWeightMap s lam hd₁ hH₁.ne').comp hT
    have hGa : AnalyticAt ℝ G u := by
      have hInner : AnalyticAt ℝ ((T ∘ T) ∘ W) u := hT₂.comp (hW u)
      have hOuter : AnalyticAt ℝ D (((T ∘ T) ∘ W) u) := hD _
      have h := hOuter.comp hInner
      exact h
    let a : ↥J → ℝ := fun i ↦ W u i
    have hExt : extendWeightsByZero J a = W u := by
      funext i
      by_cases hi : i ∈ J
      · simp [extendWeightsByZero, hi, a]
      · simp [extendWeightsByZero, hi, hSupport i hi]
    have haSum : (∑ i, a i) = 1 := by
      have hSumE := (canonicalZeroExtension J s lam a).1 (fun _ ↦ (1 : ℝ))
      simp only [mul_one, hExt] at hSumE
      exact hSumE.symm.trans (hSum u)
    let uCore := weightCoordinatesWithout p a
    have hCore : reconstructUnitWeights p uCore = a := hCoreWD a haSum
    have hLift : extendWeightsByZero J (reconstructUnitWeights p uCore) = W u := hCore ▸ hExt
    have hCoreF := canonicalFaceReturnCubeZero J s lam p uCore
    dsimp only at hCoreF
    rw [hLift] at hCoreF
    have hu' : weightCoordinatesWithout (p : ι) (W u) = u := hDW u
    rw [hu'] at hCoreF
    exact ⟨hGa.contDiffAt, hCoreF hd₀ hd₁ hH₀.ne' hH₁eq hQ₀ hQ₁⟩
  let O : Set V := {u | 0 < H (W u) ∧ 0 < H (T (W u)) ∧
    ∀ i, (P (W u)).eval (lam i) ≠ 0}
  have hKO : K ⊆ interior O := by
    intro u hu
    obtain ⟨_, hd₀, hd₁, hH₀, hH₁eq, hQ₀, hQ₁⟩ := hData u hu
    have hH₁ : 0 < H (T (W u)) := hH₁eq ▸ hH₀
    have hT : AnalyticAt ℝ T (W u) := analyticAt_generalMonicSquaredWeightMap s lam hd₀ hH₀.ne'
    have hA₀ : AnalyticAt ℝ (H ∘ W) u :=
      (analyticAt_canonicalMonicEnergy s lam hd₀).comp (hW u)
    have hA₁ : AnalyticAt ℝ ((H ∘ T) ∘ W) u :=
      ((analyticAt_canonicalMonicEnergy s lam hd₁).comp hT).comp (hW u)
    have hProd (i : ι) : (P (W u)).eval (lam i) ≠ 0 := by
      intro hz
      by_cases hi : i ∈ J
      · have hh := hQ₀ i hi
        rw [hz, zero_mul] at hh
        exact hH₁.ne' hh.symm
      · have hh := hQ₁ i hi
        rw [hz, zero_mul, zero_pow (by decide)] at hh
        exact (mul_pos hH₀ hH₁).ne' hh.symm
    have hP₀ : ∀ᶠ v in 𝓝 u, ∀ i, (P (W v)).eval (lam i) ≠ 0 := by
      apply Filter.eventually_all.mpr
      intro i
      have h : AnalyticAt ℝ ((fun y ↦ (P y).eval (lam i)) ∘ W) u :=
        (analyticAt_canonicalMonicPolynomial_eval s lam hd₀ (lam i)).comp (hW u)
      exact h.continuousAt.eventually_ne (hProd i)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hA₀.continuousAt.eventually_const_lt hH₀,
      hA₁.continuousAt.eventually_const_lt hH₁, hP₀] with u hu₀ hu₁ hPu
    exact ⟨hu₀, hu₁, hPu⟩
  obtain ⟨z, N, B, hB, hClose, hWeights, hIn⟩ :=
    localCompactWeightShadow ι {i : ι // i ≠ (p : ι)} G W x K (interior O) k C θ
      hK isOpen_interior hKO hNear hRegular hL hSum hPositive hRatio hC hθ hθ1 hDef
  let y (n : ℕ) := (G^[n]) z
  let v (n : ℕ) := W (y n)
  have hO (n : ℕ) : y n ∈ O := interior_subset (hIn n)
  refine ⟨v, N, (k : ℝ) * B, mul_nonneg (NNReal.coe_nonneg _) hB, ?_, ?_, ?_⟩
  · intro n
    change W ((G^[n + 1]) z) = T (T (v n))
    rw [Function.iterate_succ_apply']
    change W (D (T (T (v n)))) = _
    exact hWD _ (hMonoSum _ (hO n).2.1.ne')
  · intro n
    obtain ⟨hn, hp⟩ := hWeights n
    refine ⟨hn, hMonoSum _ (hO n).1.ne', fun i ↦ ⟨hp i, ?_⟩⟩
    change 0 < v n i * (P (v n)).eval (lam i) ^ 2 / H (v n)
    exact div_pos (mul_pos (hp i) (sq_pos_of_ne_zero ((hO n).2.2 i))) (hO n).1
  · intro n
    apply (dist_pi_le_iff (mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) hB) (pow_nonneg hθ.le _))).2
    intro i
    rw [mul_assoc]
    exact ((hL i).dist_le_mul (y n) (x (N + n))).trans (mul_le_mul_of_nonneg_left (hClose n) (NNReal.coe_nonneg _))

end RestartedCG
