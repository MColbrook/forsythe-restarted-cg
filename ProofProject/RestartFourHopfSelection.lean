module

public import ProofProject.RestartFourCriticalBranch

@[expose] public section


/-!
# Selecting the unique restart-four Hopf point

This file separates the one-dimensional numerical input from the exact
selection argument.  The zero is bracketed only at the two points needed to
obtain the specified endpoint margin.  Derivative bounds then give global
uniqueness, and frequency bounds on the whole parameter interval make the
square-root definition independent of any numerical root approximation.
-/

namespace ProofProject

noncomputable section

open Set

def restartFourHopfInnerLower : ℝ :=
  restartFourQLowerEndpoint + 1 / (2 : ℝ) ^ 41

def restartFourHopfInnerUpper : ℝ :=
  restartFourQUpperEndpoint - 1 / (2 : ℝ) ^ 41

def restartFourSelectedHopfQ (d : RestartFourAlgebraicData) : ℝ :=
  uniqueInverseIn (restartFourHopfFunctional d) restartFourQInterval 0

/-- Minimal one-dimensional input for selecting the Hopf point and its
frequency.  Frequency is bounded only at the selected point: this is the
smallest numerical claim consumed by the specified certificate. -/
structure RestartFourHopfSelectionBounds
    (d : RestartFourAlgebraicData) : Prop where
  innerLowerNeg :
    restartFourHopfFunctional d restartFourHopfInnerLower < 0
  innerUpperPos :
    0 < restartFourHopfFunctional d restartFourHopfInnerUpper
  derivLower : ∀ q ∈ restartFourQInterval,
    10989 / 100 < deriv (restartFourHopfFunctional d) q
  derivUpper : ∀ q ∈ restartFourQInterval,
    deriv (restartFourHopfFunctional d) q < 5541 / 50
  frequencyLower :
    (93 / 25 : ℝ) ^ 2 <
      -restartFourThetaTrace d (restartFourSelectedHopfQ d) / 2
  frequencyUpper :
    -restartFourThetaTrace d (restartFourSelectedHopfQ d) / 2 <
      (931 / 250 : ℝ) ^ 2

def restartFourSelectedHopfOmega (d : RestartFourAlgebraicData) : ℝ :=
  Real.sqrt (-restartFourThetaTrace d (restartFourSelectedHopfQ d) / 2)

lemma restartFourHopfInnerLower_mem :
    restartFourHopfInnerLower ∈ restartFourQInterval := by
  norm_num [restartFourHopfInnerLower, restartFourQLowerEndpoint,
    restartFourQUpperEndpoint, restartFourQInterval]

lemma restartFourHopfInnerUpper_mem :
    restartFourHopfInnerUpper ∈ restartFourQInterval := by
  norm_num [restartFourHopfInnerUpper, restartFourQLowerEndpoint,
    restartFourQUpperEndpoint, restartFourQInterval]

lemma restartFourHopfInner_lt :
    restartFourHopfInnerLower < restartFourHopfInnerUpper := by
  norm_num [restartFourHopfInnerLower, restartFourHopfInnerUpper,
    restartFourQLowerEndpoint, restartFourQUpperEndpoint]

theorem restartFourHopfFunctional_continuousOn
    {d : RestartFourAlgebraicData}
    (h : RestartFourHopfSelectionBounds d) :
    ContinuousOn (restartFourHopfFunctional d) restartFourQInterval := by
  intro q hq
  have hderiv : deriv (restartFourHopfFunctional d) q ≠ 0 := by
    linarith [h.derivLower q hq]
  exact (differentiableAt_of_deriv_ne_zero hderiv).continuousAt.continuousWithinAt

theorem restartFourHopfFunctional_strictMonoOn
    {d : RestartFourAlgebraicData}
    (h : RestartFourHopfSelectionBounds d) :
    StrictMonoOn (restartFourHopfFunctional d) restartFourQInterval := by
  apply strictMonoOn_of_deriv_pos
    (by
      change Convex ℝ (Icc
        (-1851888497035 / 1000000000000 : ℝ)
        (-1851888497033 / 1000000000000 : ℝ))
      exact convex_Icc _ _)
    (restartFourHopfFunctional_continuousOn h)
  intro q hq
  have hq' : q ∈ restartFourQInterval := interior_subset hq
  linarith [h.derivLower q hq']

theorem restartFourHopfFunctional_existsUnique
    {d : RestartFourAlgebraicData}
    (h : RestartFourHopfSelectionBounds d) :
    ∃! q, q ∈ restartFourQInterval ∧ restartFourHopfFunctional d q = 0 := by
  have hinnerSubset :
      Icc restartFourHopfInnerLower restartFourHopfInnerUpper ⊆
        restartFourQInterval := by
    intro q hq
    have hl := restartFourHopfInnerLower_mem
    have hu := restartFourHopfInnerUpper_mem
    exact ⟨hl.1.trans hq.1, hq.2.trans hu.2⟩
  have hcont : ContinuousOn (restartFourHopfFunctional d)
      (Icc restartFourHopfInnerLower restartFourHopfInnerUpper) :=
    (restartFourHopfFunctional_continuousOn h).mono hinnerSubset
  have hzero : (0 : ℝ) ∈ Icc
      (restartFourHopfFunctional d restartFourHopfInnerLower)
      (restartFourHopfFunctional d restartFourHopfInnerUpper) :=
    ⟨le_of_lt h.innerLowerNeg, le_of_lt h.innerUpperPos⟩
  obtain ⟨q, hq, hqzero⟩ :=
    intermediate_value_Icc restartFourHopfInner_lt.le hcont hzero
  have hqQ := hinnerSubset hq
  refine ⟨q, ⟨hqQ, hqzero⟩, ?_⟩
  intro r hr
  exact (restartFourHopfFunctional_strictMonoOn h).injOn
    hr.1 hqQ (hr.2.trans hqzero.symm)

theorem restartFourSelectedHopfQ_spec
    {d : RestartFourAlgebraicData}
    (h : RestartFourHopfSelectionBounds d) :
    restartFourSelectedHopfQ d ∈ restartFourQInterval ∧
      restartFourHopfFunctional d (restartFourSelectedHopfQ d) = 0 := by
  exact uniqueInverseIn_spec (restartFourHopfFunctional_existsUnique h)

theorem restartFourSelectedHopfQ_mem_inner
    {d : RestartFourAlgebraicData}
    (h : RestartFourHopfSelectionBounds d) :
    restartFourSelectedHopfQ d ∈
      Ioo restartFourHopfInnerLower restartFourHopfInnerUpper := by
  have hs := restartFourSelectedHopfQ_spec h
  have hmono := restartFourHopfFunctional_strictMonoOn h
  constructor
  · by_contra hn
    have hle : restartFourSelectedHopfQ d ≤ restartFourHopfInnerLower :=
      le_of_not_gt hn
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hs
      linarith [h.innerLowerNeg]
    · have hfun := hmono hs.1 restartFourHopfInnerLower_mem hlt
      rw [hs.2] at hfun
      linarith [h.innerLowerNeg]
  · by_contra hn
    have hle : restartFourHopfInnerUpper ≤ restartFourSelectedHopfQ d :=
      le_of_not_gt hn
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq] at hs
      linarith [h.innerUpperPos]
    · have hfun := hmono restartFourHopfInnerUpper_mem hs.1 hlt
      rw [hs.2] at hfun
      linarith [h.innerUpperPos]

theorem restartFourSelectedHopfQ_endpointMargins
    {d : RestartFourAlgebraicData}
    (h : RestartFourHopfSelectionBounds d) :
    restartFourSelectedHopfQ d -
          (-1851888497035 / 1000000000000 : ℝ) > 1 / (2 : ℝ) ^ 41 ∧
      (-1851888497033 / 1000000000000 : ℝ) -
          restartFourSelectedHopfQ d > 1 / (2 : ℝ) ^ 41 := by
  have hi := restartFourSelectedHopfQ_mem_inner h
  dsimp [restartFourHopfInnerLower, restartFourHopfInnerUpper,
    restartFourQLowerEndpoint, restartFourQUpperEndpoint] at hi
  norm_num at hi ⊢
  constructor <;> linarith

theorem restartFourHopfFunctional_eq_zero_iff_selected
    {d : RestartFourAlgebraicData}
    (h : RestartFourHopfSelectionBounds d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourHopfFunctional d q = 0 ↔ q = restartFourSelectedHopfQ d := by
  have hs := restartFourSelectedHopfQ_spec h
  constructor
  · intro hqzero
    exact (restartFourHopfFunctional_strictMonoOn h).injOn
      hq hs.1 (hqzero.trans hs.2.symm)
  · intro hqeq
    simpa [hqeq] using hs.2

theorem restartFourSelectedHopfOmega_bounds
    {d : RestartFourAlgebraicData}
    (h : RestartFourHopfSelectionBounds d) :
    93 / 25 < restartFourSelectedHopfOmega d ∧
      restartFourSelectedHopfOmega d < 931 / 250 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    exact h.frequencyLower
  · unfold restartFourSelectedHopfOmega
    exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 931 / 250)).2
      h.frequencyUpper

theorem restartFourSelectedHopfThetaIdentities
    {d : RestartFourAlgebraicData}
    (h : RestartFourHopfSelectionBounds d) :
    restartFourThetaTrace d (restartFourSelectedHopfQ d) =
        -2 * restartFourSelectedHopfOmega d ^ 2 ∧
      restartFourThetaConstant d (restartFourSelectedHopfQ d) =
        restartFourSelectedHopfOmega d ^ 2 *
          (restartFourSelectedHopfOmega d ^ 2 + 1) := by
  let q := restartFourSelectedHopfQ d
  let tau := restartFourThetaTrace d q
  let kth := restartFourThetaConstant d q
  let rad := -tau / 2
  have hrad : 0 ≤ rad := by
    have hl := h.frequencyLower
    dsimp [rad, tau]
    positivity
  have homegaSq : restartFourSelectedHopfOmega d ^ 2 = rad := by
    exact Real.sq_sqrt hrad
  have hzero := (restartFourSelectedHopfQ_spec h).2
  change tau / 2 - (tau ^ 2 - 4 * kth) / 4 = 0 at hzero
  constructor
  · change tau = -2 * restartFourSelectedHopfOmega d ^ 2
    dsimp [rad] at homegaSq
    linarith
  · change kth = restartFourSelectedHopfOmega d ^ 2 *
      (restartFourSelectedHopfOmega d ^ 2 + 1)
    dsimp [rad] at homegaSq
    nlinarith [homegaSq, hzero]

theorem restartFourSelectedHopf_crossingMagnitude
    {d : RestartFourAlgebraicData}
    (h : RestartFourHopfSelectionBounds d) :
    abs
        (-deriv (restartFourHopfFunctional d) (restartFourSelectedHopfQ d) /
          (1 + 4 * restartFourSelectedHopfOmega d ^ 2)) > 97 / 50 := by
  let q := restartFourSelectedHopfQ d
  let omega := restartFourSelectedHopfOmega d
  have hqmem := (restartFourSelectedHopfQ_spec h).1
  have hderiv := h.derivLower q hqmem
  have homega := restartFourSelectedHopfOmega_bounds h
  have homegaPos : 0 < omega := by
    dsimp [omega]
    linarith [homega.1]
  have hden : 0 < 1 + 4 * omega ^ 2 := by positivity
  have hneg :
      -deriv (restartFourHopfFunctional d) q /
          (1 + 4 * omega ^ 2) < 0 := by
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by linarith)) hden
  rw [abs_of_neg hneg]
  rw [neg_div, neg_neg]
  apply (lt_div_iff₀ hden).2
  have hsquare : omega ^ 2 < (931 / 250 : ℝ) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr homega.2)
      (add_pos (by norm_num : (0 : ℝ) < 931 / 250) homegaPos)]
  norm_num at hderiv ⊢
  nlinarith

end

end ProofProject
