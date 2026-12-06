module

public import ProofProject.RestartFourEndpointSpectralAssembly
public import ProofProject.RestartFourWeightCertificates
public import ProofProject.RestartFourAmplitudeCertificates
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


/-!
# Transporting the left-endpoint spectral certificate

The parameter interval has width `2 * 10⁻¹²`.  Once branch derivatives are
available, the endpoint enclosure therefore supplies the two inner Hopf signs,
the global discriminant margin, and the selected-frequency bounds.  The broad
million-scale trace/discriminant derivative collars avoid asking
the numerical layer for precision that the specified theorem does not consume.
-/

namespace ProofProject

noncomputable section

open Set

/-- Minimal global derivative information still required after the tight
left-endpoint evaluation. -/
structure RestartFourBranchSpectralDerivativeBounds
    (hb : RestartFourCriticalAlphaBounds) : Prop where
  traceDifferentiable : ∀ q ∈ restartFourQInterval,
    DifferentiableAt ℝ
      (restartFourThetaTrace (restartFourBranchBaseData hb)) q
  traceLower : ∀ q ∈ restartFourQInterval,
    (-1000000 : ℝ) <
      deriv (restartFourThetaTrace (restartFourBranchBaseData hb)) q
  traceUpper : ∀ q ∈ restartFourQInterval,
    deriv (restartFourThetaTrace (restartFourBranchBaseData hb)) q <
      (1000000 : ℝ)
  discriminantDifferentiable : ∀ q ∈ restartFourQInterval,
    DifferentiableAt ℝ
      (restartFourThetaDiscriminant (restartFourBranchBaseData hb)) q
  discriminantLower : ∀ q ∈ restartFourQInterval,
    (-1000000 : ℝ) <
      deriv (restartFourThetaDiscriminant (restartFourBranchBaseData hb)) q
  discriminantUpper : ∀ q ∈ restartFourQInterval,
    deriv (restartFourThetaDiscriminant (restartFourBranchBaseData hb)) q <
      (1000000 : ℝ)
  hopfDifferentiable : ∀ q ∈ restartFourQInterval,
    DifferentiableAt ℝ
      (restartFourHopfFunctional (restartFourBranchBaseData hb)) q
  hopfLower : ∀ q ∈ restartFourQInterval,
    10989 / 100 <
      deriv (restartFourHopfFunctional (restartFourBranchBaseData hb)) q
  hopfUpper : ∀ q ∈ restartFourQInterval,
    deriv (restartFourHopfFunctional (restartFourBranchBaseData hb)) q <
      5541 / 50

private theorem restartFourQInterval_convex :
    Convex ℝ restartFourQInterval := by
  change Convex ℝ (Icc
    (-1851888497035 / 1000000000000 : ℝ)
    (-1851888497033 / 1000000000000 : ℝ))
  exact convex_Icc _ _

private theorem restartFour_increment_bounds
    {f : ℝ → ℝ} {lower upper : ℝ}
    (hdiff : ∀ q ∈ restartFourQInterval, DifferentiableAt ℝ f q)
    (hlower : ∀ q ∈ restartFourQInterval, lower < deriv f q)
    (hupper : ∀ q ∈ restartFourQInterval, deriv f q < upper)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    lower * (q - restartFourQLowerEndpoint) ≤
        f q - f restartFourQLowerEndpoint ∧
      f q - f restartFourQLowerEndpoint ≤
        upper * (q - restartFourQLowerEndpoint) := by
  have hcont : ContinuousOn f restartFourQInterval := by
    intro x hx
    exact (hdiff x hx).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ f (interior restartFourQInterval) := by
    intro x hx
    exact (hdiff x (interior_subset hx)).differentiableWithinAt
  have hqLower : restartFourQLowerEndpoint ≤ q := by
    simpa [restartFourQInterval, restartFourQLowerEndpoint,
      restartFourQUpperEndpoint] using hq.1
  constructor
  · exact restartFourQInterval_convex.mul_sub_le_image_sub_of_le_deriv
      hcont hdiffOn
      (fun x hx => (hlower x (interior_subset hx)).le)
      restartFourQLowerEndpoint restartFourQLowerEndpoint_mem q hq hqLower
  · exact restartFourQInterval_convex.image_sub_le_mul_sub_of_deriv_le
      hcont hdiffOn
      (fun x hx => (hupper x (interior_subset hx)).le)
      restartFourQLowerEndpoint restartFourQLowerEndpoint_mem q hq hqLower

private theorem restartFourHopf_innerSigns_of_derivativeBounds
    (hb : RestartFourCriticalAlphaBounds)
    (hd : RestartFourBranchSpectralDerivativeBounds hb) :
    restartFourHopfFunctional (restartFourBranchBaseData hb)
        restartFourHopfInnerLower < 0 ∧
      0 < restartFourHopfFunctional (restartFourBranchBaseData hb)
        restartFourHopfInnerUpper := by
  let f := restartFourHopfFunctional (restartFourBranchBaseData hb)
  have hleft := restartFourLeft_hopf_certified hb
  have hlower := restartFour_increment_bounds
    (f := f) hd.hopfDifferentiable hd.hopfLower hd.hopfUpper
    restartFourHopfInnerLower_mem
  have hupper := restartFour_increment_bounds
    (f := f) hd.hopfDifferentiable hd.hopfLower hd.hopfUpper
    restartFourHopfInnerUpper_mem
  dsimp [f] at hlower hupper ⊢
  norm_num [restartFourHopfInnerLower, restartFourHopfInnerUpper,
    restartFourQLowerEndpoint, restartFourQUpperEndpoint] at hleft hlower hupper ⊢
  constructor
  · linarith [hleft.2, hlower.2]
  · linarith [hleft.1, hupper.1]

private theorem restartFourHopf_strictMonoOn_of_derivativeBounds
    (hb : RestartFourCriticalAlphaBounds)
    (hd : RestartFourBranchSpectralDerivativeBounds hb) :
    StrictMonoOn
      (restartFourHopfFunctional (restartFourBranchBaseData hb))
      restartFourQInterval := by
  apply strictMonoOn_of_deriv_pos restartFourQInterval_convex
  · intro q hq
    exact (hd.hopfDifferentiable q hq).continuousAt.continuousWithinAt
  · intro q hq
    linarith [hd.hopfLower q (interior_subset hq)]

private theorem restartFourHopf_existsUnique_of_derivativeBounds
    (hb : RestartFourCriticalAlphaBounds)
    (hd : RestartFourBranchSpectralDerivativeBounds hb) :
    ∃! q, q ∈ restartFourQInterval ∧
      restartFourHopfFunctional (restartFourBranchBaseData hb) q = 0 := by
  let f := restartFourHopfFunctional (restartFourBranchBaseData hb)
  have hsign := restartFourHopf_innerSigns_of_derivativeBounds hb hd
  have hinnerSubset :
      Icc restartFourHopfInnerLower restartFourHopfInnerUpper ⊆
        restartFourQInterval := by
    intro q hq
    exact ⟨restartFourHopfInnerLower_mem.1.trans hq.1,
      hq.2.trans restartFourHopfInnerUpper_mem.2⟩
  have hcont : ContinuousOn f
      (Icc restartFourHopfInnerLower restartFourHopfInnerUpper) := by
    intro q hq
    exact (hd.hopfDifferentiable q (hinnerSubset hq)).continuousAt.continuousWithinAt
  have hzero : (0 : ℝ) ∈ Icc (f restartFourHopfInnerLower)
      (f restartFourHopfInnerUpper) := ⟨hsign.1.le, hsign.2.le⟩
  obtain ⟨q, hq, hqzero⟩ :=
    intermediate_value_Icc restartFourHopfInner_lt.le hcont hzero
  have hqQ := hinnerSubset hq
  refine ⟨q, ⟨hqQ, hqzero⟩, ?_⟩
  intro r hr
  exact (restartFourHopf_strictMonoOn_of_derivativeBounds hb hd).injOn
    hr.1 hqQ (hr.2.trans hqzero.symm)

private theorem restartFourSelectedHopfQ_spec_of_derivativeBounds
    (hb : RestartFourCriticalAlphaBounds)
    (hd : RestartFourBranchSpectralDerivativeBounds hb) :
    restartFourSelectedHopfQ (restartFourBranchBaseData hb) ∈
        restartFourQInterval ∧
      restartFourHopfFunctional (restartFourBranchBaseData hb)
        (restartFourSelectedHopfQ (restartFourBranchBaseData hb)) = 0 := by
  exact uniqueInverseIn_spec
    (restartFourHopf_existsUnique_of_derivativeBounds hb hd)

theorem restartFourBranch_discriminant_certified
    (hb : RestartFourCriticalAlphaBounds)
    (hd : RestartFourBranchSpectralDerivativeBounds hb)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourThetaDiscriminant (restartFourBranchBaseData hb) q <
      -(277 / 5 : ℝ) := by
  have hleft := restartFourLeft_discriminant_certified hb
  have hinc := restartFour_increment_bounds
    hd.discriminantDifferentiable hd.discriminantLower
      hd.discriminantUpper hq
  have hwidth : q - restartFourQLowerEndpoint ≤ (2 / 1000000000000 : ℝ) := by
    norm_num [restartFourQInterval, restartFourQLowerEndpoint,
      restartFourQUpperEndpoint] at hq ⊢
    linarith [hq.2]
  norm_num at hleft hinc ⊢
  linarith [hleft.2, hinc.2]

private theorem restartFourSelected_frequencyBounds_of_derivativeBounds
    (hb : RestartFourCriticalAlphaBounds)
    (hd : RestartFourBranchSpectralDerivativeBounds hb) :
    (93 / 25 : ℝ) ^ 2 <
        -restartFourThetaTrace (restartFourBranchBaseData hb)
          (restartFourSelectedHopfQ (restartFourBranchBaseData hb)) / 2 ∧
      -restartFourThetaTrace (restartFourBranchBaseData hb)
          (restartFourSelectedHopfQ (restartFourBranchBaseData hb)) / 2 <
        (931 / 250 : ℝ) ^ 2 := by
  let q := restartFourSelectedHopfQ (restartFourBranchBaseData hb)
  have hq : q ∈ restartFourQInterval :=
    (restartFourSelectedHopfQ_spec_of_derivativeBounds hb hd).1
  have hleft := restartFourLeft_trace_certified hb
  have hinc := restartFour_increment_bounds
    hd.traceDifferentiable hd.traceLower hd.traceUpper hq
  have hwidth : q - restartFourQLowerEndpoint ≤ (2 / 1000000000000 : ℝ) := by
    norm_num [restartFourQInterval, restartFourQLowerEndpoint,
      restartFourQUpperEndpoint] at hq ⊢
    linarith [hq.2]
  dsimp [q] at hq hinc hwidth
  norm_num at hleft hinc ⊢
  constructor <;> linarith [hleft.1, hleft.2, hinc.1, hinc.2, hwidth]

theorem restartFourHopfSelectionBounds_of_derivativeBounds
    (hb : RestartFourCriticalAlphaBounds)
    (hd : RestartFourBranchSpectralDerivativeBounds hb) :
    RestartFourHopfSelectionBounds (restartFourBranchBaseData hb) := by
  have hsign := restartFourHopf_innerSigns_of_derivativeBounds hb hd
  have hfrequency :=
    restartFourSelected_frequencyBounds_of_derivativeBounds hb hd
  exact
    { innerLowerNeg := hsign.1
      innerUpperPos := hsign.2
      derivLower := hd.hopfLower
      derivUpper := hd.hopfUpper
      frequencyLower := hfrequency.1
      frequencyUpper := hfrequency.2 }

theorem restartFourRemainingNumericalBounds_of_derivativeBounds
    (hb : RestartFourCriticalAlphaBounds)
    (hd : RestartFourBranchSpectralDerivativeBounds hb) :
    RestartFourRemainingNumericalBounds hb where
  weightP := restartFourWeightP_certified hb
  weightQ := restartFourWeightQ_certified hb
  amplitudeZero := restartFourCriticalAmplitude_zero_certified hb
  amplitudeOne := restartFourCriticalAmplitude_one_certified hb
  discriminant := fun q hq =>
    restartFourBranch_discriminant_certified hb hd hq
  hopf := restartFourHopfSelectionBounds_of_derivativeBounds hb hd

end

end ProofProject
