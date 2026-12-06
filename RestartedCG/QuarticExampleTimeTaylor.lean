module

public import RestartedCG.QuarticExampleTimeTaylorStatement
public import RestartedCG.QuarticExampleNormalizedTimeJet
public import RestartedCG.QuarticExampleCompactIntervalJet

@[expose] public section


open Set MeasureTheory
open scoped ContDiff

namespace ForsytheCG

open ProofProject

private noncomputable def evalUnitTime (m : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ PrescribedWeightTimePoint)
      PrescribedRawResult →L[ℝ] PrescribedRawResult :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ L (fun _ ↦ (1, 0))
      map_add' := by intro L M; rfl
      map_smul' := by intro a L; rfl }
    1 (by
      intro L
      simp only [one_mul]
      exact L.unit_le_opNorm (by
        apply (pi_norm_le_iff_of_nonneg zero_le_one).2
        intro j
        simp [Prod.norm_def]))

private theorem evalUnitTime_norm (m : ℕ) : ‖evalUnitTime m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro L
  change ‖L (fun _ ↦ (1, 0))‖ ≤ 1 * ‖L‖
  simpa only [one_mul] using L.unit_le_opNorm (by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro j
    simp [Prod.norm_def])

private theorem timeKernel_norm (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖(Nat.factorial n : ℝ)⁻¹ * (1 - s) ^ n‖ ≤ 1 := by
  have hfac : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  have hinv : (Nat.factorial n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfac
  have hs₀ : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hs₁ : 1 - s ≤ 1 := sub_le_self _ hs.1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_one₀ hinv (by positivity) (pow_le_one₀ hs₀ hs₁)

private theorem timeJetIntegral (F : PrescribedWeightTimePoint → PrescribedRawResult)
    (n : ℕ) (τ : ℝ) (x : PrescribedTimeState) (C : ℝ) (hC : 0 ≤ C)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 2) F (s * τ, x))
    (hjet : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ (n + 1) F (s * τ, x)‖ ≤ C ∧
      ‖iteratedFDeriv ℝ (n + 2) F (s * τ, x)‖ ≤ C) :
    let g := fun y : PrescribedTimeState ↦ ∫ s in (0 : ℝ)..1,
      ((Nat.factorial n : ℝ)⁻¹ * (1 - s) ^ n) •
        iteratedFDeriv ℝ (n + 1) F (s * τ, y) (fun _ ↦ (1, 0))
    ‖g x‖ ≤ C ∧ DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ C := by
  let I := ContinuousLinearMap.inr ℝ ℝ PrescribedTimeState
  let E := evalUnitTime (n + 1)
  let K := fun s : ℝ ↦ (Nat.factorial n : ℝ)⁻¹ * (1 - s) ^ n
  let U := iteratedFDeriv ℝ (n + 1) F
  let A : ℝ × PrescribedTimeState → PrescribedWeightTimePoint := fun y ↦ (y.1 * τ, y.2)
  let G : ℝ × PrescribedTimeState → PrescribedRawResult := fun y ↦ K y.1 • E (U (A y))
  have hG (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 1 G (s, x) := by
    have hu : ContDiffAt ℝ 1 U (s * τ, x) := (hreg s hs).iteratedFDeriv_right (by
      norm_cast
      omega)
    have ha : ContDiffAt ℝ 1 A (s, x) := by unfold A; fun_prop
    have hk : ContDiffAt ℝ 1 (fun y : ℝ × PrescribedTimeState ↦ K y.1) (s, x) := by
      unfold K
      fun_prop
    exact hk.smul (E.contDiff.contDiffAt.comp (s, x) (hu.comp (s, x) ha))
  have hV (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖G (s, x)‖ ≤ C := by
    change ‖K s • E (U (s * τ, x))‖ ≤ C
    rw [norm_smul]
    have hev : ‖E (U (s * τ, x))‖ ≤ C :=
      ((E.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (evalUnitTime_norm _))).trans (hjet s hs).1
    exact (mul_le_mul_of_nonneg_right (timeKernel_norm n hs) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hev)
  have hD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖(fderiv ℝ G (s, x)).comp I‖ ≤ C := by
    let T := fderiv ℝ U (s * τ, x)
    have hemb (a : ℝ) : HasFDerivAt (fun y : PrescribedTimeState ↦ (a, y)) I x := by
      have h := (I.hasFDerivAt (x := x)).const_add (a, (0 : PrescribedTimeState))
      simpa only [I, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h
    have hU : HasFDerivAt U T (s * τ, x) := by
      exact ((hreg s hs).differentiableAt_iteratedFDeriv (by norm_cast; omega)).hasFDerivAt
    have hB : HasFDerivAt (fun y : PrescribedTimeState ↦ G (s, y))
        (K s • (E.comp (T.comp I))) x := by
      have h := (E.hasFDerivAt.comp x (hU.comp x (hemb (s * τ)))).const_smul (K s)
      exact h
    have hBG := ((hG s hs).differentiableAt (by norm_num)).hasFDerivAt.comp x (hemb s)
    have hEq : (fderiv ℝ G (s, x)).comp I = K s • E.comp (T.comp I) :=
      hBG.unique (show HasFDerivAt (G ∘ Prod.mk s) (K s • E.comp (T.comp I)) x from hB)
    rw [hEq, norm_smul]
    have hT : ‖T‖ ≤ C := by
      change ‖fderiv ℝ (iteratedFDeriv ℝ (n + 1) F) (s * τ, x)‖ ≤ C
      rw [norm_fderiv_iteratedFDeriv]
      exact (hjet s hs).2
    have hI : ‖I‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      simp [I, Prod.norm_def]
    have hTI : ‖T.comp I‖ ≤ C :=
      ((T.opNorm_comp_le I).trans (mul_le_of_le_one_right (norm_nonneg _) hI)).trans hT
    have hETI : ‖E.comp (T.comp I)‖ ≤ C :=
      ((E.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (evalUnitTime_norm _))).trans hTI
    exact (mul_le_mul_of_nonneg_right (timeKernel_norm n hs) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hETI)
  exact prescribedCompactIntervalJet G x C hG hV hD

private theorem scaledTimePower (n : ℕ) (hn : n ≤ 3) :
    prescribedTimeMagnitude ^ (n + 1) * supplementDyadic 900100 < supplementDyadic 2950000 := by
  change ((2 : ℝ) ^ (500002 : ℤ)) ^ (n + 1) * (2 : ℝ) ^ (900100 : ℤ) <
    (2 : ℝ) ^ (2950000 : ℤ)
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  apply zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
  omega

theorem prescribedTimeTaylorRemainderBound : PrescribedTimeTaylorRemainderBound := by
  intro α c v qStar omega d hd q hq t z ha hz ht n hn
  let x : PrescribedTimeState := (q, z)
  let τ := prescribedTimeMagnitude * t
  let F := prescribedConjugatedReturn d ∘ prescribedNormalizedTimeArgument
  let C := supplementDyadic 900100
  let y : PrescribedWeightTimePoint := (τ, 0)
  let b : PrescribedWeightTimePoint := (0, x)
  have hB : 0 < prescribedTimeMagnitude := by unfold prescribedTimeMagnitude supplementDyadic; positivity
  have hC : 0 ≤ C := by unfold C supplementDyadic; positivity
  have hP (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 5 F (s * τ, x) ∧ ∀ k ≤ 5, ‖iteratedFDeriv ℝ k F (s * τ, x)‖ < C := by
    have hst : |s * t| ≤ supplementDyadic (-2000000) := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans ht
    have h := prescribedNormalizedTimeReturnJet α c v qStar omega hd q hq (s * t) z ha hz hst
    have he : prescribedTimeMagnitude * (s * t) = s * τ := by unfold τ; ring
    simpa only [he] using h
  have hr (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ (n + 2) F (s * τ, x) :=
    (hP s hs).1.of_le (by norm_cast; omega)
  have hJ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ (n + 1) F (s * τ, x)‖ ≤ C ∧
      ‖iteratedFDeriv ℝ (n + 2) F (s * τ, x)‖ ≤ C :=
    ⟨((hP s hs).2 _ (by omega)).le, ((hP s hs).2 _ (by omega)).le⟩
  have hray (s : ℝ) : b + s • y = (s * τ, x) := by
    simp [b, y, smul_eq_mul]
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := F) (x := b) (y := y) (n := n) (fun s hs ↦ by
      rw [hray]
      exact (hr s hs).of_le (by norm_cast; omega))
  have hy : y = τ • ((1, 0) : PrescribedWeightTimePoint) := by
    simp [y, smul_eq_mul]
  have hscale (k : ℕ) (p : PrescribedWeightTimePoint) :
      iteratedFDeriv ℝ k F p (fun _ ↦ y) =
        τ ^ k • iteratedFDeriv ℝ k F p (fun _ ↦ (1, 0)) := by
    simp only [hy, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hsum (k : ℕ) :
      (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k F b (fun _ ↦ y) =
      t ^ k • prescribedTimeTaylorCoefficient d k x := by
    rw [hscale]
    change (Nat.factorial k : ℝ)⁻¹ • (prescribedTimeMagnitude * t) ^ k •
      iteratedFDeriv ℝ k F b (fun _ ↦ (1, 0)) =
      t ^ k • prescribedTimeMagnitude ^ k • (Nat.factorial k : ℝ)⁻¹ •
        iteratedFDeriv ℝ k F b (fun _ ↦ (1, 0))
    simp only [smul_smul, mul_pow]
    congr 1
    ring
  have hright :
      (Nat.factorial n : ℝ)⁻¹ •
        (∫ s in (0 : ℝ)..1, (1 - s) ^ n •
          iteratedFDeriv ℝ (n + 1) F (b + s • y) (fun _ ↦ y)) =
      t ^ (n + 1) • prescribedTimeTaylorRemainder d n t x := by
    simp only [hray, hscale, smul_smul, prescribedTimeTaylorRemainder]
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    congr 1
    funext s
    rw [smul_smul, smul_smul]
    congr 1
    dsimp [τ]
    rw [mul_pow]
    ring
  let g := fun w : PrescribedTimeState ↦ ∫ s in (0 : ℝ)..1,
    ((Nat.factorial n : ℝ)⁻¹ * (1 - s) ^ n) •
      iteratedFDeriv ℝ (n + 1) F (s * τ, w) (fun _ ↦ (1, 0))
  have hG : ‖g x‖ ≤ C ∧ DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ C :=
    timeJetIntegral F n τ x C hC hr hJ
  have hFactor : 0 ≤ prescribedTimeMagnitude ^ (n + 1) := pow_nonneg hB.le _
  have hR := hG.2.1.hasFDerivAt.const_smul (prescribedTimeMagnitude ^ (n + 1))
  have hV (r : ℝ) (h : r ≤ C) : prescribedTimeMagnitude ^ (n + 1) * r <
      supplementDyadic 2950000 :=
    (mul_le_mul_of_nonneg_left h hFactor).trans_lt (scaledTimePower n hn)
  refine ⟨?_, hR.differentiableAt, ?_, ?_⟩
  · rw [hright] at htaylor
    simp_rw [hsum] at htaylor
    have hleft : b + y = (τ, x) := by simp [b, y]
    rw [hleft] at htaylor
    have harg : prescribedNormalizedTimeArgument (τ, x) = (q, prescribedWeightScale t z) := by
      simp only [prescribedNormalizedTimeArgument, τ, x, mul_div_cancel_left₀ _ hB.ne']
    change prescribedConjugatedReturn d (prescribedNormalizedTimeArgument (τ, x)) = _ at htaylor
    rw [harg] at htaylor
    exact htaylor
  · change ‖prescribedTimeMagnitude ^ (n + 1) • g x‖ < _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hFactor]
    exact hV _ hG.1
  · change ‖fderiv ℝ (prescribedTimeMagnitude ^ (n + 1) • g) x‖ < _
    rw [hR.fderiv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hFactor]
    exact hV _ hG.2.2

end ForsytheCG
