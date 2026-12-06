module

public import ProofProject.AnalyticHadamardJetDivision

@[expose] public section


/-!
# Analytic division by a coordinate crossing

An analytic germ on `(P × ℝ) × ℝ` which vanishes on both coordinate
axes is divisible, with an analytic quotient, by the product of the two
distinguished scalar coordinates.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 3000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Linear exchange of the two scalar coordinates surrounding the passive
parameter. -/
def analyticCrossingSwapLinear :
    ((P × ℝ) × ℝ) →L[ℝ] ((P × ℝ) × ℝ) :=
  (((ContinuousLinearMap.fst ℝ P ℝ).comp
      (ContinuousLinearMap.fst ℝ (P × ℝ) ℝ)).prod
    (ContinuousLinearMap.snd ℝ (P × ℝ) ℝ)).prod
      ((ContinuousLinearMap.snd ℝ P ℝ).comp
        (ContinuousLinearMap.fst ℝ (P × ℝ) ℝ))

/-- Exchange the two scalar coordinates surrounding the passive parameter. -/
def analyticCrossingSwap (x : (P × ℝ) × ℝ) : (P × ℝ) × ℝ :=
  analyticCrossingSwapLinear x

@[simp]
theorem analyticCrossingSwap_apply (x : (P × ℝ) × ℝ) :
    analyticCrossingSwap x = ((x.1.1, x.2), x.1.2) := rfl

@[simp]
theorem analyticCrossingSwap_zero :
    analyticCrossingSwap (0 : (P × ℝ) × ℝ) = 0 := by
  ext <;> simp [analyticCrossingSwap]

@[simp]
theorem analyticCrossingSwap_self (x : (P × ℝ) × ℝ) :
    analyticCrossingSwap (analyticCrossingSwap x) = x := by
  rfl

theorem analyticAt_analyticCrossingSwap :
    AnalyticAt ℝ (analyticCrossingSwap (P := P)) 0 := by
  exact (analyticCrossingSwapLinear (P := P)).analyticAt 0

/-- Vanishing on the two axes gives analytic divisibility by their product. -/
theorem exists_analyticAt_crossing_factor_of_axis_values
    {f : (P × ℝ) × ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (haxisLast : ∀ᶠ pc : P × ℝ in nhds 0,
      f (pc, 0) = 0)
    (haxisMiddle : ∀ᶠ pd : P × ℝ in nhds 0,
      f ((pd.1, 0), pd.2) = 0) :
    ∃ q : (P × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ x in nhds (0 : (P × ℝ) × ℝ),
        f x = (x.1.2 * x.2) * q x := by
  obtain ⟨qLast, hqLast, hdivLast⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero
      hf haxisLast
  let insertMiddleL : (P × ℝ) →L[ℝ] ((P × ℝ) × ℝ) :=
    ((ContinuousLinearMap.fst ℝ P ℝ).prod 0).prod
      (ContinuousLinearMap.snd ℝ P ℝ)
  let insertMiddle : P × ℝ → (P × ℝ) × ℝ := insertMiddleL
  let qMiddle : P × ℝ → ℝ := fun pd ↦ qLast (insertMiddle pd)
  have hinsertA : AnalyticAt ℝ insertMiddle 0 := by
    exact insertMiddleL.analyticAt 0
  have hinsertZero : insertMiddle 0 = (0 : (P × ℝ) × ℝ) := by
    ext <;> simp [insertMiddle]
  have hinsertT : Tendsto insertMiddle (nhds (0 : P × ℝ))
      (nhds (0 : (P × ℝ) × ℝ)) := by
    simpa only [hinsertZero] using hinsertA.continuousAt.tendsto
  have hqMiddle : AnalyticAt ℝ qMiddle 0 := by
    have hout : AnalyticAt ℝ qLast (insertMiddle 0) := by
      rw [hinsertZero]
      exact hqLast
    exact hout.comp hinsertA
  have hproduct : ∀ᶠ pd in nhds (0 : P × ℝ),
      pd.2 * qMiddle pd = 0 := by
    filter_upwards [hinsertT.eventually hdivLast, haxisMiddle] with pd hdiv hz
    change f (insertMiddle pd) = (insertMiddle pd).2 * qLast (insertMiddle pd)
      at hdiv
    change f (insertMiddle pd) = 0 at hz
    change pd.2 * qMiddle pd = 0
    calc
      pd.2 * qMiddle pd = f (insertMiddle pd) := by
        dsimp only [qMiddle, insertMiddle]
        exact hdiv.symm
      _ = 0 := hz
  have hproductSq : ∀ᶠ pd in nhds (0 : P × ℝ),
      pd.2 ^ 2 * qMiddle pd = 0 := by
    filter_upwards [hproduct] with pd hp
    calc
      pd.2 ^ 2 * qMiddle pd = pd.2 * (pd.2 * qMiddle pd) := by ring
      _ = 0 := by rw [hp, mul_zero]
  have hqMiddleZero : ∀ᶠ pd in nhds (0 : P × ℝ),
      qMiddle pd = 0 :=
    by
      exact eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
        (P := P) (p₀ := (0 : P)) (n := ⊤) hqMiddle.contDiffAt hproductSq
  let qSwap : (P × ℝ) × ℝ → ℝ := fun x ↦
    qLast (analyticCrossingSwap x)
  have hqSwap : AnalyticAt ℝ qSwap 0 := by
    have hout : AnalyticAt ℝ qLast (analyticCrossingSwap (0 : (P × ℝ) × ℝ)) := by
      rw [analyticCrossingSwap_zero]
      exact hqLast
    exact hout.comp analyticAt_analyticCrossingSwap
  have hqSwapFace : ∀ᶠ pd in nhds (0 : P × ℝ),
      qSwap (pd, 0) = 0 := by
    filter_upwards [hqMiddleZero] with pd hpd
    change qLast (analyticCrossingSwap (pd, 0)) = 0
    rw [analyticCrossingSwap_apply]
    change qLast (insertMiddle pd) = 0
    exact hpd
  obtain ⟨qSwapQuot, hqSwapQuot, hdivSwap⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero
      hqSwap hqSwapFace
  let q : (P × ℝ) × ℝ → ℝ := fun x ↦
    qSwapQuot (analyticCrossingSwap x)
  have hq : AnalyticAt ℝ q 0 := by
    have hout : AnalyticAt ℝ qSwapQuot
        (analyticCrossingSwap (0 : (P × ℝ) × ℝ)) := by
      rw [analyticCrossingSwap_zero]
      exact hqSwapQuot
    exact hout.comp analyticAt_analyticCrossingSwap
  have hswapT : Tendsto (analyticCrossingSwap (P := P))
      (nhds (0 : (P × ℝ) × ℝ))
      (nhds (0 : (P × ℝ) × ℝ)) := by
    simpa only [analyticCrossingSwap_zero] using
      (analyticAt_analyticCrossingSwap (P := P)).continuousAt.tendsto
  have hdivSwapPull := hswapT.eventually hdivSwap
  refine ⟨q, hq, ?_⟩
  filter_upwards [hdivLast, hdivSwapPull] with x hx hswap
  change f x = x.2 * qLast x at hx
  change qSwap (analyticCrossingSwap x) =
      (analyticCrossingSwap x).2 * qSwapQuot (analyticCrossingSwap x) at hswap
  have hqLastEq : qLast x = x.1.2 * q x := by
    change qLast (analyticCrossingSwap (analyticCrossingSwap x)) =
      (analyticCrossingSwap x).2 * qSwapQuot (analyticCrossingSwap x) at hswap
    rw [analyticCrossingSwap_self] at hswap
    change qLast x = x.1.2 * qSwapQuot (analyticCrossingSwap x) at hswap
    exact hswap
  rw [hx, hqLastEq]
  ring

end

end ProofProject
