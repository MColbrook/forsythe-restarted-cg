module

public import ProofProject.AnalyticSeparateEvenFixedSlice

@[expose] public section


/-!
# Separately even coefficients after signed-square division

If a separately even analytic germ vanishes on the joint amplitude face,
it is a sum of the two amplitude squares.  Averaging the two coefficients
over the commuting reflections makes the coefficients separately even as
well.  The later quadratic-GCD argument needs only one of the two parity
statements for each coefficient, so this theorem exposes exactly those.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 5000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Separately even signed-square division with parity retained in the
coefficients: the first-square coefficient is even in the second amplitude,
and the second-square coefficient is even in the first amplitude. -/
theorem exists_analyticAt_signedSquares_with_cross_even_coefficients
    {f : ((P × ℝ) × ℝ) → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (hfFirst : (fun x ↦ f (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] f)
    (hfSecond : (fun x ↦ f (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] f)
    (hface : ∀ᶠ p : P in nhds 0, f ((p, 0), 0) = 0) :
    ∃ first second : ((P × ℝ) × ℝ) → ℝ,
      AnalyticAt ℝ first 0 ∧ AnalyticAt ℝ second 0 ∧
      (∀ᶠ x in nhds 0,
        f x = x.1.2 ^ 2 * first x + x.2 ^ 2 * second x) ∧
      (fun x ↦ first (analyticPairSquareReflectSecond x))
        =ᶠ[nhds 0] first ∧
      (fun x ↦ second (analyticPairSquareReflectFirst x))
        =ᶠ[nhds 0] second := by
  obtain ⟨fixed, first0, second0, hfixed, hfirst0, hsecond0, hdec0⟩ :=
    exists_analyticAt_fixedSlice_add_signedSquares_of_separatelyEven
      hf hfFirst hfSecond
  let insert : P → (P × ℝ) × ℝ := fun p ↦ ((p, 0), 0)
  have hinsertT : Tendsto insert (nhds 0) (nhds 0) := by
    have hc : ContinuousAt insert 0 := by
      dsimp only [insert]
      fun_prop
    simpa only [show insert 0 = (0 : (P × ℝ) × ℝ) by rfl] using
      hc.tendsto
  have hdecFace := hinsertT.eventually hdec0
  have hfixedZero : ∀ᶠ p : P in nhds 0, fixed p = 0 := by
    filter_upwards [hface, hdecFace] with p hp hd
    change f (insert p) = 0 at hp
    change f (insert p) = fixed p + 0 ^ 2 * first0 (insert p) +
      0 ^ 2 * second0 (insert p) at hd
    simpa using hd.symm.trans hp
  have hpassiveT : Tendsto (fun x : (P × ℝ) × ℝ ↦ x.1.1)
      (nhds 0) (nhds 0) :=
    continuousAt_fst.tendsto.comp continuousAt_fst.tendsto
  have hfixedPull := hpassiveT.eventually hfixedZero
  have hbaseDec : ∀ᶠ x in nhds (0 : (P × ℝ) × ℝ),
      f x = x.1.2 ^ 2 * first0 x + x.2 ^ 2 * second0 x := by
    filter_upwards [hdec0, hfixedPull] with x hd hz
    rw [hd, hz]
    ring

  let r₁ := analyticPairSquareReflectFirst (P := P)
  let r₂ := analyticPairSquareReflectSecond (P := P)
  have hr₁A : AnalyticAt ℝ r₁ 0 := analyticAt_analyticPairSquareReflectFirst
  have hr₂A : AnalyticAt ℝ r₂ 0 := analyticAt_analyticPairSquareReflectSecond
  have hr₁0 : r₁ 0 = 0 := analyticPairSquareReflectFirst_zero
  have hr₂0 : r₂ 0 = 0 := analyticPairSquareReflectSecond_zero
  have hr₁T : Tendsto r₁ (nhds 0) (nhds 0) := by
    simpa only [hr₁0] using hr₁A.continuousAt.tendsto
  have hr₂T : Tendsto r₂ (nhds 0) (nhds 0) := by
    simpa only [hr₂0] using hr₂A.continuousAt.tendsto

  let first1 : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (first0 x + first0 (r₁ x)) / 2
  let second1 : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (second0 x + second0 (r₁ x)) / 2
  have hfirst0r₁ : AnalyticAt ℝ (fun x ↦ first0 (r₁ x)) 0 := by
    have hout : AnalyticAt ℝ first0 (r₁ 0) := by
      rw [hr₁0]
      exact hfirst0
    exact hout.comp hr₁A
  have hsecond0r₁ : AnalyticAt ℝ (fun x ↦ second0 (r₁ x)) 0 := by
    have hout : AnalyticAt ℝ second0 (r₁ 0) := by
      rw [hr₁0]
      exact hsecond0
    exact hout.comp hr₁A
  have hfirst1 : AnalyticAt ℝ first1 0 :=
    (hfirst0.add hfirst0r₁).div_const
  have hsecond1 : AnalyticAt ℝ second1 0 :=
    (hsecond0.add hsecond0r₁).div_const
  have hdec0r₁ := hr₁T.eventually hbaseDec
  have hdec1 : ∀ᶠ x in nhds 0,
      f x = x.1.2 ^ 2 * first1 x + x.2 ^ 2 * second1 x := by
    filter_upwards [hbaseDec, hdec0r₁, hfFirst] with x hx hxr hfx
    change f (r₁ x) = _ at hxr
    change f (r₁ x) = f x at hfx
    calc
      f x = (f x + f (r₁ x)) / 2 := by rw [hfx]; ring
      _ = ((x.1.2 ^ 2 * first0 x + x.2 ^ 2 * second0 x) +
          ((r₁ x).1.2 ^ 2 * first0 (r₁ x) +
            (r₁ x).2 ^ 2 * second0 (r₁ x))) / 2 := by
          rw [hx, hxr]
      _ = x.1.2 ^ 2 * first1 x + x.2 ^ 2 * second1 x := by
          dsimp only [r₁, analyticPairSquareReflectFirst, first1, second1]
          ring

  let first : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (first1 x + first1 (r₂ x)) / 2
  let second : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (second1 x + second1 (r₂ x)) / 2
  have hfirst1r₂ : AnalyticAt ℝ (fun x ↦ first1 (r₂ x)) 0 := by
    have hout : AnalyticAt ℝ first1 (r₂ 0) := by
      rw [hr₂0]
      exact hfirst1
    exact hout.comp hr₂A
  have hsecond1r₂ : AnalyticAt ℝ (fun x ↦ second1 (r₂ x)) 0 := by
    have hout : AnalyticAt ℝ second1 (r₂ 0) := by
      rw [hr₂0]
      exact hsecond1
    exact hout.comp hr₂A
  have hfirst : AnalyticAt ℝ first 0 :=
    (hfirst1.add hfirst1r₂).div_const
  have hsecond : AnalyticAt ℝ second 0 :=
    (hsecond1.add hsecond1r₂).div_const
  have hdec1r₂ := hr₂T.eventually hdec1
  have hdec : ∀ᶠ x in nhds 0,
      f x = x.1.2 ^ 2 * first x + x.2 ^ 2 * second x := by
    filter_upwards [hdec1, hdec1r₂, hfSecond] with x hx hxr hfx
    change f (r₂ x) = _ at hxr
    change f (r₂ x) = f x at hfx
    calc
      f x = (f x + f (r₂ x)) / 2 := by rw [hfx]; ring
      _ = ((x.1.2 ^ 2 * first1 x + x.2 ^ 2 * second1 x) +
          ((r₂ x).1.2 ^ 2 * first1 (r₂ x) +
            (r₂ x).2 ^ 2 * second1 (r₂ x))) / 2 := by
          rw [hx, hxr]
      _ = x.1.2 ^ 2 * first x + x.2 ^ 2 * second x := by
          dsimp only [r₂, analyticPairSquareReflectSecond, first, second]
          ring
  have hfirstSecond : (fun x ↦ first (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] first := by
    filter_upwards [] with x
    rcases x with ⟨⟨p, a⟩, b⟩
    dsimp only [first, r₂, analyticPairSquareReflectSecond]
    abel
  have hsecond1First : ∀ x,
      second1 (analyticPairSquareReflectFirst x) = second1 x := by
    intro x
    rcases x with ⟨⟨p, a⟩, b⟩
    dsimp only [second1, r₁, analyticPairSquareReflectFirst]
    abel
  have hsecondFirst :
      (fun x ↦ second (analyticPairSquareReflectFirst x))
        =ᶠ[nhds 0] second := by
    filter_upwards [] with x
    change
      (second1 (analyticPairSquareReflectFirst x) +
          second1
            (analyticPairSquareReflectSecond
              (analyticPairSquareReflectFirst x))) / 2 =
        (second1 x + second1 (analyticPairSquareReflectSecond x)) / 2
    rw [hsecond1First x]
    have hcommute :
        analyticPairSquareReflectSecond
            (analyticPairSquareReflectFirst x) =
          analyticPairSquareReflectFirst
            (analyticPairSquareReflectSecond x) := by
      rfl
    rw [hcommute, hsecond1First]
  exact ⟨first, second, hfirst, hsecond, hdec,
    hfirstSecond, hsecondFirst⟩

end

end ProofProject
