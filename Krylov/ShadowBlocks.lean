module

public import RestartedCG.PeriodicEulerBlockEstimates
public import RestartedCG.PeriodicVariationalEstimates
public import RestartedCG.PeriodicMapLocalEstimates
public import RestartedCG.GeneralPeriodicShadowing

/-!
Adapted from the companion repository's PeriodicEulerStepEstimates and
PeriodicEulerBlockEstimates by Matthew J. Colbrook, George Stepaniants and
Alex Townsend. The one-step defect is bounded by C R h, with h ≤ R ≤ 1.
-/

@[expose] public section
namespace KrylovAnalysis
open ForsytheCG Set
open scoped BigOperators

/-- One-step state and derivative estimates along the periodic reference
orbit, with a squared-step consistency error. -/
def StepWithDefect : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (U : Set E) (G : E → E) (γ : ℝ → E) (r M : ℝ),
      PeriodicOrbitTubeData U G γ r M →
      ∀ (F : E → E) (x : E) (t h C R : ℝ),
        x ∈ Metric.closedBall (γ t) r → 0 ≤ C → 0 ≤ h → h ≤ R → R ≤ 1 →
        ‖F x - (x + h • G x)‖ ≤ C * (R * h) →
        ‖fderiv ℝ F x - (1 + h • fderiv ℝ G x)‖ ≤ C * (R * h) →
        ‖F x - γ (t + h)‖ ≤ (1 + M * h) * ‖x - γ t‖ + (C + M ^ 2) * (R * h) ∧
        ‖fderiv ℝ F x‖ ≤ 1 + (M + C) * h ∧
        ‖fderiv ℝ F x - (1 + h • fderiv ℝ G (γ t))‖ ≤
          M * h * ‖x - γ t‖ + C * (R * h)

theorem stepWithDefect : StepWithDefect := by
  intro E _ _ U G γ r M tube F x t h C R hx hC hh hhR hR1 hF hDF
  have hp : γ t ∈ Metric.closedBall (γ t) r := Metric.mem_closedBall_self
    (dist_nonneg.trans (Metric.mem_closedBall.1 hx))
  have hState : ‖G x - G (γ t)‖ ≤ M * ‖x - γ t‖ :=
    tube.state_lipschitz t x (γ t) hx hp
  have hJac : ‖fderiv ℝ G x - fderiv ℝ G (γ t)‖ ≤ M * ‖x - γ t‖ :=
    tube.derivative_lipschitz t x (γ t) hx hp
  let dF := fderiv ℝ F x
  let dG := fderiv ℝ G x
  let a := fderiv ℝ G (γ t)
  have hGG : ‖dG‖ ≤ M := tube.derivative_bound t x hx
  let eF := F x - (x + h • G x)
  let eγ := γ (t + h) - (γ t + h • G (γ t))
  have hγ : ‖eγ‖ ≤ M ^ 2 * h ^ 2 := by
    simpa only [eγ, sub_add_eq_sub_sub] using tube.euler_defect t h
  have hn1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hSq : h ^ 2 ≤ R * h := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hhR hh
  refine ⟨?_, ?_, ?_⟩
  · have hid : F x - γ (t + h) =
        (x - γ t + h • (G x - G (γ t))) + (eF - eγ) := by
      dsimp [eF, eγ]
      rw [smul_sub]
      abel
    calc
      ‖F x - γ (t + h)‖ ≤ ‖x - γ t + h • (G x - G (γ t))‖ + ‖eF - eγ‖ := by
        rw [hid]
        exact norm_add_le _ _
      _ ≤ (‖x - γ t‖ + ‖h • (G x - G (γ t))‖) + (‖eF‖ + ‖eγ‖) :=
        add_le_add (norm_add_le _ _) (norm_sub_le _ _)
      _ ≤ (‖x - γ t‖ + h * (M * ‖x - γ t‖)) + (C * (R * h) + M ^ 2 * (R * h)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hState hh)) (add_le_add hF (hγ.trans (mul_le_mul_of_nonneg_left hSq (sq_nonneg _))))
      _ = _ := by ring
  · have hid : dF = (1 + h • dG) + (dF - (1 + h • dG)) := by abel
    have hh2 : R * h ≤ h := mul_le_of_le_one_left hh hR1
    change ‖dF‖ ≤ _
    calc
      ‖dF‖ ≤ ‖1 + h • dG‖ + ‖dF - (1 + h • dG)‖ := by
        conv_lhs => rw [hid]
        exact norm_add_le _ _
      _ ≤ (‖(1 : E →L[ℝ] E)‖ + ‖h • dG‖) + C * (R * h) :=
        add_le_add (norm_add_le _ _) hDF
      _ ≤ (1 + h * M) + C * h := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
        exact add_le_add (add_le_add hn1 (mul_le_mul_of_nonneg_left hGG hh))
          (mul_le_mul_of_nonneg_left hh2 hC)
      _ = _ := by ring
  · have hid : dF - (1 + h • a) =
        h • (dG - a) + (dF - (1 + h • dG)) := by rw [smul_sub]; abel
    change ‖dF - (1 + h • a)‖ ≤ _
    rw [hid]
    calc
      ‖h • (dG - a) + (dF - (1 + h • dG))‖ ≤
          ‖h • (dG - a)‖ + ‖dF - (1 + h • dG)‖ := norm_add_le _ _
      _ ≤ h * (M * ‖x - γ t‖) + C * (R * h) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
        exact add_le_add (mul_le_mul_of_nonneg_left hJac hh) hDF
      _ = _ := by ring

/-- Finite-step comparison with the periodic state and its variational
solution. The estimates retain the initial displacement and the
maximum step size separately. -/
def BlockWithDefect : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (U : Set E) (G : E → E) (γ : ℝ → E) (r M : ℝ),
      IsOpen U → 1 ≤ M → PeriodicOrbitTubeData U G γ r M →
      ∀ (F : ℕ → E → E) (V : ℝ → E →L[ℝ] E) (h : ℕ → ℝ) (n : ℕ)
        (φ H R C B J : ℝ),
        0 ≤ H → 0 ≤ R → R ≤ 1 → 0 ≤ C → 0 ≤ B → 0 ≤ J →
        (∀ i < n, 0 ≤ h i ∧ h i ≤ R) → eulerBlockTime h n ≤ H →
        V 0 = 1 → (∀ t ∈ Set.Icc (0 : ℝ) H, ‖V t‖ ≤ B) →
        (∀ i < n,
          ‖V (eulerBlockTime h (i + 1)) -
            (1 + h i • fderiv ℝ G (γ (φ + eulerBlockTime h i))) * V (eulerBlockTime h i)‖
            ≤ J * (h i) ^ 2) →
        (∀ i < n, ContDiffOn ℝ 1 (F i) U ∧
          ∀ z ∈ Metric.closedBall (γ (φ + eulerBlockTime h i)) r,
            ‖F i z - (z + h i • G z)‖ ≤ C * (R * h i) ∧
            ‖fderiv ℝ (F i) z - (1 + h i • fderiv ℝ G z)‖ ≤ C * (R * h i)) →
        ∀ (x : E) (a : ℝ), 0 ≤ a → ‖x - γ φ‖ ≤ a →
          let dmax := (a + (C + M ^ 2) * R * H) * Real.exp (M * H)
          dmax ≤ r →
          (∀ i ≤ n, let z := indexedComposition F 0 i x
            z ∈ U ∧ ‖z - γ (φ + eulerBlockTime h i)‖ ≤ dmax) ∧
          ∃ D : E →L[ℝ] E, HasFDerivAt (indexedComposition F 0 n) D x ∧
            ‖D - V (eulerBlockTime h n)‖ ≤
              (M * B * dmax + (C * B + J) * R) * H * Real.exp ((M + C) * H)

theorem blockWithDefect : BlockWithDefect := by
  intro E _ _ U G γ r M hU hM tube F V h n φ H R C B J hH hR hR1 hC hB hJ
    hh hClock hV0 hV hVstep hF x a ha hx dmax hRadius
  let τ := eulerBlockTime h
  let Z (i : ℕ) := indexedComposition F 0 i x
  let d (i : ℕ) := ‖Z i - γ (φ + τ i)‖
  let stateRate := (C + M ^ 2) * R
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hτ (i : ℕ) : τ (i + 1) = τ i + h i := Finset.sum_range_succ h i
  have hτIcc (i : ℕ) (hi : i ≤ n) : τ i ∈ Set.Icc (0 : ℝ) H := by
    constructor
    · exact Finset.sum_nonneg fun j hj ↦ (hh j ((Finset.mem_range.1 hj).trans_le hi)).1
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
        (fun j hj _ ↦ (hh j (Finset.mem_range.1 hj)).1)).trans hClock
  have hZ (i : ℕ) : Z (i + 1) = F i (Z i) := by
    simp only [Z, indexedComposition, zero_add, Function.comp_apply]
  have h0 : d 0 ≤ a := by simpa [d, Z, τ, eulerBlockTime, indexedComposition] using hx
  have hw (i : ℕ) (hi : i < n) (hd : d i ≤ r) :
      d (i + 1) ≤ (1 + M * h i) * d i + stateRate * h i := by
    have hz : Z i ∈ Metric.closedBall (γ (φ + τ i)) r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hd
    obtain ⟨hv, hvd⟩ := (hF i hi).2 (Z i) hz
    have hs := (stepWithDefect E U G γ r M tube (F i) (Z i) (φ + τ i)
      (h i) C R hz hC (hh i hi).1 (hh i hi).2 hR1 hv hvd).1
    unfold d
    rw [hZ, hτ, ← add_assoc]
    simpa only [stateRate, mul_assoc] using hs
  have hTracking (i : ℕ) (hi : i ≤ n) : d i ≤ dmax ∧ d i ≤ r :=
    discreteTubeGronwall d h n a stateRate M H r ha
      (mul_nonneg (add_nonneg hC (sq_nonneg M)) hR) hM0 hH h0
      (fun j hj ↦ (hh j hj).1) hClock hRadius hw i hi
  have hTube (i : ℕ) (hi : i ≤ n) : Z i ∈ Metric.closedBall (γ (φ + τ i)) r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hTracking i hi).2
  have hIn (i : ℕ) (hi : i ≤ n) : Z i ∈ U := tube.ball_subset _ (hTube i hi)
  refine ⟨fun i hi ↦ ⟨hIn i hi, (hTracking i hi).1⟩, ?_⟩
  let D : ℕ → E →L[ℝ] E :=
    Nat.rec 1 (fun i next ↦ fderiv ℝ (F i) (Z i) * next)
  have hD0 : D 0 = 1 := rfl
  have hD (i : ℕ) : D (i + 1) = fderiv ℝ (F i) (Z i) * D i := rfl
  have hHas (i : ℕ) (hi : i ≤ n) : HasFDerivAt (indexedComposition F 0 i) (D i) x := by
    induction i with
    | zero => exact hasFDerivAt_id x
    | succ i ih =>
      have hin : i < n := hi
      have hAt : HasFDerivAt (F i) (fderiv ℝ (F i) (Z i)) (Z i) :=
        (((hF i hin).1.contDiffAt (hU.mem_nhds (hIn i hin.le))).differentiableAt
          (by norm_num)).hasFDerivAt
      rw [indexedComposition, zero_add, hD]
      exact hAt.comp x (ih hin.le)
  let q (i : ℕ) := ‖D i - V (τ i)‖
  let derivativeRate := M * B * dmax + (C * B + J) * R
  have hDx0 : q 0 ≤ 0 := by
    simp [q, hD0, τ, eulerBlockTime, hV0]
  have hdx (i : ℕ) (hi : i < n) :
      q (i + 1) ≤ (1 + (M + C) * h i) * q i + derivativeRate * h i := by
    obtain ⟨hv, hdv⟩ := (hF i hi).2 (Z i) (hTube i hi.le)
    obtain ⟨_, hNorm, hDiff⟩ := stepWithDefect E U G γ r M tube (F i) (Z i)
        (φ + τ i) (h i) C R (hTube i hi.le) hC (hh i hi).1 (hh i hi).2 hR1 hv hdv
    let A := fderiv ℝ (F i) (Z i)
    let W : E →L[ℝ] E := 1 + h i • fderiv ℝ G (γ (φ + τ i))
    let v := V (τ i)
    let w := V (τ (i + 1))
    have hdif : ‖A - W‖ ≤ M * h i * d i + C * (R * h i) := hDiff
    have hvstep : ‖w - W * v‖ ≤ J * (h i) ^ 2 := hVstep i hi
    have hid : A * D i - w = (A * (D i - v) + (A - W) * v) - (w - W * v) := by
      noncomm_ring
    have hh0 := (hh i hi).1
    have hBound : ‖v‖ ≤ B := hV (τ i) (hτIcc i hi.le)
    have hterm : ‖(A - W) * v‖ ≤ (M * h i * d i + C * (R * h i)) * B :=
      (norm_mul_le _ _).trans (mul_le_mul hdif hBound (norm_nonneg _)
        (add_nonneg (mul_nonneg (mul_nonneg hM0 hh0) (norm_nonneg _)) (mul_nonneg hC (mul_nonneg hR (hh i hi).1))))
    have hFirst : ‖A * (D i - v)‖ ≤ (1 + (M + C) * h i) * q i :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
    have hdmax := (hTracking i hi.le).1
    have hh2 : (h i) ^ 2 ≤ R * h i := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hh i hi).2 hh0
    change ‖D (i + 1) - w‖ ≤ _
    rw [hD, hid]
    calc
      ‖(A * (D i - v) + (A - W) * v) - (w - W * v)‖ ≤
          (‖A * (D i - v)‖ + ‖(A - W) * v‖) + ‖w - W * v‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (1 + (M + C) * h i) * q i + (M * h i * d i + C * (R * h i)) * B +
          J * (h i) ^ 2 :=
        add_le_add (add_le_add hFirst hterm) hvstep
      _ ≤ _ := by
        dsimp only [derivativeRate]
        nlinarith only [mul_le_mul_of_nonneg_left hdmax
          (mul_nonneg (mul_nonneg hM0 hh0) hB),
          mul_le_mul_of_nonneg_left hh2 hJ]
  have hDmax0 : 0 ≤ dmax :=
    mul_nonneg (add_nonneg ha (mul_nonneg (mul_nonneg (add_nonneg hC (sq_nonneg M)) hR) hH))
      (Real.exp_pos _).le
  have hRate0 : 0 ≤ derivativeRate := add_nonneg (mul_nonneg (mul_nonneg hM0 hB) hDmax0)
    (mul_nonneg (add_nonneg (mul_nonneg hC hB) hJ) hR)
  have hFinal := discreteTubeGronwall q h n 0 derivativeRate (M + C) H
    ((0 + derivativeRate * H) * Real.exp ((M + C) * H)) le_rfl hRate0
    (add_nonneg hM0 hC) hH hDx0 (fun i hi ↦ (hh i hi).1) hClock le_rfl
    (fun i hi _ ↦ hdx i hi) n le_rfl
  exact ⟨D n, hHas n le_rfl, by simpa only [zero_add] using hFinal.1⟩

end KrylovAnalysis
