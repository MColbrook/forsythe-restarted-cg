module

public import ProofProject.ThreeStepCompletionCoefficientLimits
public import ProofProject.ThreeStepCompletionPseudoOrbitChord

@[expose] public section


/-!
# Exact-return limits for the ordered completion pseudo-orbit

The ordered completion retraction is not an exact orbit.  Its summable
pseudo-defect nevertheless makes its exact return asymptotic to the next
retraction.  Uniform transition-compact regularity then transports the even
cubic-coefficient limit to those exact returns and gives the phase-two
nonvanishing needed by the canonical six-node factor chain.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The shifted pseudo-orbit conclusion supplied by completion data is
equivalent to summability of the full ordered pseudo-defect sequence. -/
theorem ThreeStepCompletionData.ordered_retraction_pseudodefect_summable
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    Summable (fun n ↦
      dist
        (orderedCompletionRetraction hlam data hcard (n + 1))
        (threeStepWeightReturn
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n))) := by
  obtain ⟨N, hdefect⟩ := data.ordered_retraction_pseudoorbit hlam hcard
  apply (summable_nat_add_iff N).1
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdefect

/-- Eventual membership in the smaller compact set and a summable orbit defect give eventual membership of the exact returns in the larger compact set. -/
theorem eventually_threeStepWeightReturn_mem_transitionCompact_of_eventually_strong
    {lam : ι → ℝ} {w : ℕ → ι → ℝ} {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hw : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightTransitionCompact lam
        (2 * delta) (2 * energy))
    (hdefect : Summable (fun n ↦
      dist (w (n + 1)) (threeStepWeightReturn lam (w n)))) :
    ∀ᶠ n in atTop,
      threeStepWeightReturn lam (w n) ∈
        threeStepWeightTransitionCompact lam delta energy := by
  obtain ⟨r, hr, hstable⟩ :=
    exists_threeStepWeightTransitionCompact_stability_radius
      lam hdelta henergy
  have hsmall : ∀ᶠ n in atTop,
      dist (w (n + 1)) (threeStepWeightReturn lam (w n)) < r :=
    hdefect.tendsto_atTop_zero.eventually (eventually_lt_nhds hr)
  have hwNext : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightTransitionCompact lam
        (2 * delta) (2 * energy) := by
    simpa [Nat.add_comm] using
      (tendsto_add_atTop_nat 1).eventually hw
  filter_upwards [hw, hwNext, hsmall] with n hwn hnext hn
  have hreturnSimplex : threeStepWeightReturn lam (w n) ∈
      stdSimplex ℝ ι := by
    constructor
    · exact threeStepWeightReturn_nonneg hwn.1.1.1.1
    · exact threeStepWeightReturn_sum
        (threeStepWeightRegularCompact_energy_ne
          (mul_pos (by norm_num) henergy) hwn.2)
  exact hstable (w (n + 1)) hnext
    (threeStepWeightReturn lam (w n)) hreturnSimplex (by
      simpa [dist_comm] using hn)

/-- The ordered retractions and their exact two-block returns eventually
belong to one common transition compact with positive margins. -/
theorem ThreeStepCompletionData.exists_eventually_ordered_retraction_and_return_transitionCompact
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    ∃ delta energy : ℝ, 0 < delta ∧ 0 < energy ∧
      ∀ᶠ n in atTop,
        orderedCompletionRetraction hlam data hcard n ∈
            threeStepWeightTransitionCompact
              (orderedCompletionSpectrum hlam data hcard) delta energy ∧
          threeStepWeightReturn
              (orderedCompletionSpectrum hlam data hcard)
              (orderedCompletionRetraction hlam data hcard n) ∈
            threeStepWeightTransitionCompact
              (orderedCompletionSpectrum hlam data hcard) delta energy := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin m → ℝ := orderedCompletionRetraction hlam data hcard
  obtain ⟨delta₀, energy₀, hdelta₀, henergy₀, hcurrent⟩ :=
    data.ordered_retraction_eventually_transitionCompact
      hlam hblock hcard
  let delta := delta₀ / 2
  let energy := energy₀ / 2
  have hdelta : 0 < delta := div_pos hdelta₀ (by norm_num)
  have henergy : 0 < energy := div_pos henergy₀ (by norm_num)
  have hdeltaEq : 2 * delta = delta₀ := by
    dsimp [delta]
    ring
  have henergyEq : 2 * energy = energy₀ := by
    dsimp [energy]
    ring
  have hstrong : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightTransitionCompact mu
        (2 * delta) (2 * energy) := by
    rw [hdeltaEq, henergyEq]
    simpa only [w, mu] using hcurrent
  have hdefect : Summable (fun n ↦
      dist (w (n + 1)) (threeStepWeightReturn mu (w n))) := by
    simpa only [w, mu] using
      data.ordered_retraction_pseudodefect_summable hlam hcard
  have hreturn : ∀ᶠ n in atTop,
      threeStepWeightReturn mu (w n) ∈
        threeStepWeightTransitionCompact mu delta energy :=
    eventually_threeStepWeightReturn_mem_transitionCompact_of_eventually_strong
      hdelta henergy hstrong hdefect
  have hcurrentWeak : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightTransitionCompact mu delta energy :=
    hstrong.mono fun _ hn ↦
      threeStepWeightTransitionCompact_mono
        (by linarith [hdelta]) (by linarith [henergy]) hn
  refine ⟨delta, energy, hdelta, henergy, ?_⟩
  filter_upwards [hcurrentWeak, hreturn] with n hn hTn
  simpa only [w, mu] using And.intro hn hTn

/-- The exact returns have the same limiting cubic coefficients `cEven` as
the next ordered retractions. -/
theorem ThreeStepCompletionData.ordered_retraction_return_coefficients_tendsto_even
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    Tendsto
      (fun n ↦ generalMonicCoefficients 3
        (orderedCompletionSpectrum hlam data hcard)
        (threeStepWeightReturn
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n)))
      atTop (nhds data.cEven) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin m → ℝ := orderedCompletionRetraction hlam data hcard
  obtain ⟨delta, energy, hdelta, _henergy, hboth⟩ :=
    data.exists_eventually_ordered_retraction_and_return_transitionCompact
      hlam hblock hcard
  have hnext : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightRegularCompact mu delta energy := by
    have hs := (tendsto_add_atTop_nat 1).eventually hboth
    simpa [Nat.add_comm, w, mu] using hs.mono (fun _ hn ↦ hn.1.1)
  have hreturn : ∀ᶠ n in atTop,
      threeStepWeightReturn mu (w n) ∈
        threeStepWeightRegularCompact mu delta energy :=
    hboth.mono (fun _ hn ↦ hn.2.1)
  have hdefectZero : Tendsto
      (fun n ↦ dist (w (n + 1)) (threeStepWeightReturn mu (w n)))
      atTop (nhds 0) := by
    exact (by
      simpa only [w, mu] using
        (data.ordered_retraction_pseudodefect_summable
          hlam hcard).tendsto_atTop_zero)
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_generalMonicCoefficients_three_regularCompact
      mu hdelta (energy := energy)
  have hscaled : Tendsto
      (fun n ↦ L * dist (w (n + 1))
        (threeStepWeightReturn mu (w n))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hdefectZero : Tendsto
      (fun n ↦ L * dist (w (n + 1))
        (threeStepWeightReturn mu (w n))) atTop (nhds (L * 0)))
  have hcoeffDist : Tendsto
      (fun n ↦ dist
        (generalMonicCoefficients 3 mu (w (n + 1)))
        (generalMonicCoefficients 3 mu
          (threeStepWeightReturn mu (w n))))
      atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      hscaled
    filter_upwards [hnext, hreturn] with n hn hTn
    exact hLip _ hn _ hTn
  have hnextCoefficients : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu (w (n + 1)))
      atTop (nhds data.cEven) := by
    have hbase : Tendsto
        (fun n ↦ generalMonicCoefficients 3 mu (w n))
        atTop (nhds data.cEven) := by
      simpa only [w, mu] using
        data.ordered_retraction_coefficients_tendsto_even
          hlam hblock hcard
    change Tendsto
      ((fun n ↦ generalMonicCoefficients 3 mu (w n)) ∘
        (fun n : ℕ ↦ n + 1)) atTop (nhds data.cEven)
    exact hbase.comp (tendsto_add_atTop_nat 1)
  simpa only [w, mu] using hnextCoefficients.congr_dist hcoeffDist

/-- Eventually the phase-two cubic, namely the cubic formed at the exact
two-block return, is nonzero at every ordered completion node. -/
theorem ThreeStepCompletionData.eventually_ordered_retraction_return_eval_ne_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    ∀ᶠ n in atTop, ∀ i : Fin m,
      threeStepWeightEval
        (orderedCompletionSpectrum hlam data hcard)
        (threeStepWeightReturn
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n))
        (orderedCompletionSpectrum hlam data hcard i) ≠ 0 := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin m → ℝ := orderedCompletionRetraction hlam data hcard
  have hcoeff := data.ordered_retraction_return_coefficients_tendsto_even
    hlam hblock hcard
  rw [Filter.eventually_all]
  intro i
  have hi := tendsto_threeStepLimitEval_of_coefficients hcoeff (mu i)
  have hne := hi.eventually
    (eventually_ne_nhds (data.ordered_even_eval_ne_zero hlam hcard i))
  simpa [mu, w, threeStepWeightEval] using hne

/-- All three cubic evaluations required to form a canonical three-update
factor chain are eventually nonzero.  The first two phases come from the
coefficient-limit module; the third is the exact-return result above. -/
theorem ThreeStepCompletionData.eventually_ordered_retraction_three_phase_eval_ne_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    ∀ᶠ n in atTop,
      (∀ i : Fin m,
        threeStepWeightEval
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n)
          (orderedCompletionSpectrum hlam data hcard i) ≠ 0) ∧
      (∀ i : Fin m,
        threeStepWeightEval
          (orderedCompletionSpectrum hlam data hcard)
          (threeStepWeightMap
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard n))
          (orderedCompletionSpectrum hlam data hcard i) ≠ 0) ∧
      (∀ i : Fin m,
        threeStepWeightEval
          (orderedCompletionSpectrum hlam data hcard)
          (threeStepWeightReturn
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard n))
          (orderedCompletionSpectrum hlam data hcard i) ≠ 0) := by
  have h01 := data.eventually_ordered_retraction_current_map_eval_ne_zero
    hlam hblock hcard
  have h2 := data.eventually_ordered_retraction_return_eval_ne_zero
    hlam hblock hcard
  filter_upwards [h01, h2] with n hn hn2
  exact ⟨hn.1, hn.2, hn2⟩

end

end ProofProject
