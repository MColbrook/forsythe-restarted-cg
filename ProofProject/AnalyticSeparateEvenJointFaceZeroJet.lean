module

public import ProofProject.AnalyticSeparateEvenFixedSlice

@[expose] public section


/-!
# Zero first jet on the joint signed-amplitude face

A separately even analytic germ whose restriction to the common fixed face
vanishes has zero value and zero full first derivative all along that face.
This is the elementary analytic step used for the doubly deleted-node branch
of the exceptional-face remainder.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem eventually_value_and_fderiv_zero_on_jointFace_of_separatelyEven
    {f : ((P × ℝ) × ℝ) → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (hfFirst : (fun x ↦ f (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] f)
    (hfSecond : (fun x ↦ f (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] f)
    (hface : ∀ᶠ p : P in nhds 0, f ((p, 0), 0) = 0) :
    ∀ᶠ x in nhds (0 : (P × ℝ) × ℝ),
      x.1.2 = 0 → x.2 = 0 → f x = 0 ∧ fderiv ℝ f x = 0 := by
  obtain ⟨fixed, first, second, hfixed, hfirst, hsecond, hdecomp⟩ :=
    exists_analyticAt_fixedSlice_add_signedSquares_of_separatelyEven
      hf hfFirst hfSecond
  let insert : P → (P × ℝ) × ℝ := fun p ↦ ((p, 0), 0)
  have hinsert : Tendsto insert (nhds 0) (nhds (0 : (P × ℝ) × ℝ)) := by
    have hc : ContinuousAt insert 0 := by
      dsimp only [insert]
      fun_prop
    simpa only [show insert 0 = (0 : (P × ℝ) × ℝ) by rfl] using hc.tendsto
  have hdecompFace := hinsert.eventually hdecomp
  have hfixedZero : ∀ᶠ p : P in nhds 0, fixed p = 0 := by
    filter_upwards [hface, hdecompFace] with p hp hdec
    change f (insert p) = 0 at hp
    change f (insert p) = fixed p + 0 ^ 2 * first (insert p) +
      0 ^ 2 * second (insert p) at hdec
    simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] using
      hdec.symm.trans hp
  have hfixedDerivZero : ∀ᶠ p : P in nhds 0, fderiv ℝ fixed p = 0 := by
    have heq : fixed =ᶠ[nhds 0] (fun _ : P ↦ (0 : ℝ)) := hfixedZero
    have hdeq : fderiv ℝ fixed =ᶠ[nhds 0]
        fderiv ℝ (fun _ : P ↦ (0 : ℝ)) := heq.fderiv
    filter_upwards [hdeq] with p hp
    simpa using hp
  have hfirstDiff : ∀ᶠ x in nhds (0 : (P × ℝ) × ℝ),
      DifferentiableAt ℝ first x :=
    hfirst.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hsecondDiff : ∀ᶠ x in nhds (0 : (P × ℝ) × ℝ),
      DifferentiableAt ℝ second x :=
    hsecond.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hfixedDiff : ∀ᶠ p : P in nhds 0, DifferentiableAt ℝ fixed p :=
    hfixed.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hfstT : Tendsto (fun x : (P × ℝ) × ℝ ↦ x.1.1)
      (nhds 0) (nhds 0) :=
    continuousAt_fst.tendsto.comp continuousAt_fst.tendsto
  have hfixedDerivPull := hfstT.eventually hfixedDerivZero
  have hfixedDiffPull := hfstT.eventually hfixedDiff
  have hfixedZeroPull := hfstT.eventually hfixedZero
  let rhs : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    fixed x.1.1 + x.1.2 ^ 2 * first x + x.2 ^ 2 * second x
  have heq : f =ᶠ[nhds (0 : (P × ℝ) × ℝ)] rhs := by
    filter_upwards [hdecomp] with x hx
    exact hx
  have hdecompDeriv : fderiv ℝ f =ᶠ[nhds (0 : (P × ℝ) × ℝ)]
      fderiv ℝ rhs := heq.fderiv
  filter_upwards [hdecomp, hdecompDeriv, hfirstDiff, hsecondDiff,
      hfixedDerivPull, hfixedDiffPull, hfixedZeroPull] with
      x hdec hddec hfd hsd hfixedD hfixedd hfixedValue
  intro hp hy
  have hfixedComp : fderiv ℝ (fun x : (P × ℝ) × ℝ ↦ fixed x.1.1) x = 0 := by
    have hproj : DifferentiableAt ℝ (fun x : (P × ℝ) × ℝ ↦ x.1.1) x := by
      fun_prop
    change fderiv ℝ (fixed ∘ (fun x : (P × ℝ) × ℝ ↦ x.1.1)) x = 0
    rw [fderiv_comp x hfixedd hproj, hfixedD]
    exact ContinuousLinearMap.zero_comp _
  have hfirstTerm : fderiv ℝ
      (fun x : (P × ℝ) × ℝ ↦ x.1.2 ^ 2 * first x) x = 0 := by
    have hcoord : DifferentiableAt ℝ
        (fun x : (P × ℝ) × ℝ ↦ x.1.2) x := by fun_prop
    have hderiv := ((hcoord.hasFDerivAt.pow 2).mul hfd.hasFDerivAt).fderiv
    change fderiv ℝ
      ((fun x : (P × ℝ) × ℝ ↦ x.1.2 ^ 2) * first) x = 0
    rw [hderiv, hp]
    simp [Pi.mul_apply]
  have hsecondTerm : fderiv ℝ
      (fun x : (P × ℝ) × ℝ ↦ x.2 ^ 2 * second x) x = 0 := by
    have hcoord : DifferentiableAt ℝ
        (fun x : (P × ℝ) × ℝ ↦ x.2) x := by fun_prop
    have hderiv := ((hcoord.hasFDerivAt.pow 2).mul hsd.hasFDerivAt).fderiv
    change fderiv ℝ
      ((fun x : (P × ℝ) × ℝ ↦ x.2 ^ 2) * second) x = 0
    rw [hderiv, hy]
    simp [Pi.mul_apply]
  have hfixedCompDiff : DifferentiableAt ℝ
      (fun x : (P × ℝ) × ℝ ↦ fixed x.1.1) x := by
    exact hfixedd.comp x (by fun_prop)
  have hfirstTermDiff : DifferentiableAt ℝ
      (fun x : (P × ℝ) × ℝ ↦ x.1.2 ^ 2 * first x) x := by
    fun_prop
  have hsecondTermDiff : DifferentiableAt ℝ
      (fun x : (P × ℝ) × ℝ ↦ x.2 ^ 2 * second x) x := by
    fun_prop
  constructor
  · rw [hdec, hp, hy]
    simp [hfixedValue]
  · rw [hddec]
    change fderiv ℝ
      (((fun x : (P × ℝ) × ℝ ↦ fixed x.1.1) +
        (fun x ↦ x.1.2 ^ 2 * first x)) +
          (fun x ↦ x.2 ^ 2 * second x)) x = 0
    have hsum := fderiv_add
      (hfixedCompDiff.add hfirstTermDiff) hsecondTermDiff
    rw [hsum]
    have hsumLeft := fderiv_add hfixedCompDiff hfirstTermDiff
    rw [hsumLeft, hfixedComp, hfirstTerm, hsecondTerm]
    simp

end

end ProofProject
