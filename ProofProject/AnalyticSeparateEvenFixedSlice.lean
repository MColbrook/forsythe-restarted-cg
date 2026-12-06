module

public import ProofProject.AnalyticPairSquareSeparateEvenRecovery

@[expose] public section


/-!
# Separately even analytic germs and their fixed slice

The coefficient is obtained by restricting a separately even
coefficient to the fixed set of the two signed amplitudes. This module
records the exact analytic remainder: subtracting that restriction leaves
one square factor for each signed amplitude. In particular, no estimate in
the signed amplitudes themselves is needed later; only their squares enter.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A separately even analytic germ is its restriction to the common fixed
set, up to analytic multiples of the two squared signed amplitudes.

The first square coefficient is pulled back from the face where the second
amplitude is zero. This asymmetric choice is useful for adapted quotient because the
fixed restriction depends only on the tangential parameter. -/
theorem exists_analyticAt_fixedSlice_add_signedSquares_of_separatelyEven
    {f : ((P × ℝ) × ℝ) → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (hfFirst : (fun x ↦ f (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] f)
    (hfSecond : (fun x ↦ f (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] f) :
    ∃ fixed : P → ℝ,
      ∃ first second : ((P × ℝ) × ℝ) → ℝ,
        AnalyticAt ℝ fixed 0 ∧ AnalyticAt ℝ first 0 ∧
        AnalyticAt ℝ second 0 ∧
        ∀ᶠ x in nhds (0 : (P × ℝ) × ℝ),
          f x = fixed x.1.1 + x.1.2 ^ 2 * first x +
            x.2 ^ 2 * second x := by
  let insertLastZero : P × ℝ → (P × ℝ) × ℝ := fun pu ↦ (pu, 0)
  let resetLast : ((P × ℝ) × ℝ) → (P × ℝ) × ℝ := fun x ↦ (x.1, 0)
  let face : P × ℝ → ℝ := fun pu ↦ f (insertLastZero pu)
  let lastDifference : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    f x - f (resetLast x)
  have hinsertLastZeroA : AnalyticAt ℝ insertLastZero 0 := by
    dsimp only [insertLastZero]
    exact analyticAt_id.prod analyticAt_const
  have hresetLastA : AnalyticAt ℝ resetLast 0 := by
    dsimp only [resetLast]
    exact analyticAt_fst.prod analyticAt_const
  have hface : AnalyticAt ℝ face 0 := by
    dsimp only [face]
    have hout : AnalyticAt ℝ f (insertLastZero 0) := by
      have hzero : insertLastZero (0 : P × ℝ) =
          (0 : (P × ℝ) × ℝ) := by
        ext <;> simp [insertLastZero]
      rw [hzero]
      exact hf
    exact hout.comp hinsertLastZeroA
  have hlastDifference : AnalyticAt ℝ lastDifference 0 := by
    dsimp only [lastDifference]
    have hout : AnalyticAt ℝ f (resetLast 0) := by
      have hzero : resetLast (0 : (P × ℝ) × ℝ) =
          (0 : (P × ℝ) × ℝ) := by
        ext <;> simp [resetLast]
      rw [hzero]
      exact hf
    exact hf.sub (hout.comp hresetLastA)
  have hlastFace : ∀ᶠ pu : P × ℝ in nhds 0,
      lastDifference (pu, 0) = 0 := by
    filter_upwards [] with pu
    simp [lastDifference, resetLast]
  have hlastEven :
      (fun x : (P × ℝ) × ℝ ↦ lastDifference (x.1, -x.2))
        =ᶠ[nhds 0] lastDifference := by
    filter_upwards [hfSecond] with x hx
    change f (analyticPairSquareReflectSecond x) = f x at hx
    change
      f (x.1, -x.2) - f (resetLast (x.1, -x.2)) =
        f x - f (resetLast x)
    have hx' : f (x.1, -x.2) = f x := by
      simpa [analyticPairSquareReflectSecond] using hx
    rw [hx']
  have hlastLinear : ∀ᶠ pu : P × ℝ in nhds 0,
      fderiv ℝ lastDifference (pu, 0) (0, 1) = 0 :=
    eventually_fderiv_last_eq_zero_of_eventually_even
      hlastDifference.contDiffAt hlastEven
  obtain ⟨second, hsecond, hlastFactor⟩ :=
    exists_analyticAt_sq_factor_last hlastDifference hlastFace hlastLinear

  let resetMiddle : P × ℝ → P × ℝ := fun pu ↦ (pu.1, 0)
  let fixed : P → ℝ := fun p ↦ face (p, 0)
  let middleDifference : P × ℝ → ℝ := fun pu ↦
    face pu - face (resetMiddle pu)
  have hresetMiddleA : AnalyticAt ℝ resetMiddle 0 := by
    dsimp only [resetMiddle]
    exact analyticAt_fst.prod analyticAt_const
  have hfixed : AnalyticAt ℝ fixed 0 := by
    let insertMiddleZero : P → P × ℝ := fun p ↦ (p, 0)
    have hinsertMiddleZeroA : AnalyticAt ℝ insertMiddleZero 0 := by
      dsimp only [insertMiddleZero]
      exact analyticAt_id.prod analyticAt_const
    dsimp only [fixed]
    have hout : AnalyticAt ℝ face (insertMiddleZero 0) := by
      have hzero : insertMiddleZero (0 : P) = (0 : P × ℝ) := by
        ext <;> simp [insertMiddleZero]
      rw [hzero]
      exact hface
    exact hout.comp hinsertMiddleZeroA
  have hmiddleDifference : AnalyticAt ℝ middleDifference 0 := by
    dsimp only [middleDifference]
    have hout : AnalyticAt ℝ face (resetMiddle 0) := by
      have hzero : resetMiddle (0 : P × ℝ) = (0 : P × ℝ) := by
        ext <;> simp [resetMiddle]
      rw [hzero]
      exact hface
    exact hface.sub (hout.comp hresetMiddleA)
  have hinsertLastZeroT : Tendsto insertLastZero
      (nhds (0 : P × ℝ)) (nhds (0 : (P × ℝ) × ℝ)) :=
    hinsertLastZeroA.continuousAt.tendsto
  have hfaceEven : (fun pu : P × ℝ ↦ face (pu.1, -pu.2))
      =ᶠ[nhds 0] face := by
    have hpull := hinsertLastZeroT.eventually hfFirst
    filter_upwards [hpull] with pu hpu
    change f (analyticPairSquareReflectFirst (insertLastZero pu)) =
      f (insertLastZero pu) at hpu
    simpa [face, insertLastZero, analyticPairSquareReflectFirst] using hpu
  have hmiddleFace : ∀ᶠ p : P in nhds 0,
      middleDifference (p, 0) = 0 := by
    filter_upwards [] with p
    simp [middleDifference, resetMiddle]
  have hmiddleEven :
      (fun pu : P × ℝ ↦ middleDifference (pu.1, -pu.2))
        =ᶠ[nhds 0] middleDifference := by
    filter_upwards [hfaceEven] with pu hpu
    change
      face (pu.1, -pu.2) - face (resetMiddle (pu.1, -pu.2)) =
        face pu - face (resetMiddle pu)
    rw [hpu]
  have hmiddleLinear : ∀ᶠ p : P in nhds 0,
      fderiv ℝ middleDifference (p, 0) (0, 1) = 0 :=
    eventually_fderiv_last_eq_zero_of_eventually_even
      hmiddleDifference.contDiffAt hmiddleEven
  obtain ⟨firstFace, hfirstFace, hmiddleFactor⟩ :=
    exists_analyticAt_sq_factor_last
      hmiddleDifference hmiddleFace hmiddleLinear
  let first : ((P × ℝ) × ℝ) → ℝ := fun x ↦ firstFace x.1
  have hfirst : AnalyticAt ℝ first 0 := by
    dsimp only [first]
    have hfstA : AnalyticAt ℝ
        (fun x : (P × ℝ) × ℝ ↦ x.1) 0 := analyticAt_fst
    have hout : AnalyticAt ℝ firstFace
        ((fun x : (P × ℝ) × ℝ ↦ x.1) 0) := by
      simpa using hfirstFace
    exact hout.comp hfstA
  have hfstT : Tendsto (fun x : (P × ℝ) × ℝ ↦ x.1)
      (nhds 0) (nhds 0) := continuousAt_fst.tendsto
  have hmiddleFactorLift := hfstT.eventually hmiddleFactor
  refine ⟨fixed, first, second, hfixed, hfirst, hsecond, ?_⟩
  filter_upwards [hlastFactor, hmiddleFactorLift] with x hy hp
  change lastDifference x = x.2 ^ 2 * second x at hy
  change middleDifference x.1 = x.1.2 ^ 2 * firstFace x.1 at hp
  have hlast : f x = face x.1 + x.2 ^ 2 * second x := by
    dsimp only [lastDifference, resetLast] at hy
    dsimp only [face, insertLastZero]
    linarith
  have hmiddle : face x.1 = fixed x.1.1 + x.1.2 ^ 2 * first x := by
    dsimp only [middleDifference, resetMiddle] at hp
    dsimp only [fixed, first]
    linarith
  rw [hlast, hmiddle]

end

end ProofProject
