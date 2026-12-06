module

public import ProofProject.FiveNodeActualFaceDrift
public import ProofProject.SixNodeActualCoordinateDerivative
public import ProofProject.SixNodeCompletionJointChartTail
public import ProofProject.SixNodeRecoveryConvergence

@[expose] public section


/-!
# Six-node completion recovery from shifted root limits

This is the final bookkeeping bridge for the completion pseudo-orbit.  Once
the two labelled roots of its explicit recovered quadratic converge on any
tail, the exact recovery identity and the established completion
coefficient and energy limits give convergence of the ordered retracted
weights.  The standard completion-retraction bridge then recovers both
signed parities of the original ambient orbit.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace SixNodePseudoOrbitFactorSequenceData

/-- The phase-zero root pair in an independently chosen completion block
factors that block's explicit recovered quadratic. -/
theorem explicitRecoveredQuadratic_factorization
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (hlam : Function.Injective lam)
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (n : ℕ) :
    sixNodeExplicitRecoveredQuadratic lam (w n) =
      (Polynomial.X - Polynomial.C (rho n)) *
        (Polynomial.X - Polynomial.C (sigma n)) := by
  have hphase0 : IsSixNodeCanonicalFactorPhase lam (w n)
      (data.block n).phase0 := by
    simpa using (data.block n).phase0_canonical
  rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase0]
  exact monicQuadratic_eq_of_returnedRootPair
    (data.block n).phase0.secondKind_monic (data.root0 n).1

/-- Exact recovery of one coordinate of a shifted ordered completion tail
from its two labelled current roots. This is the finite-time form of the exceptional-face estimates, before taking either exceptional-face limit. -/
theorem orderedCompletionRetraction_recovery_formula
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam data hcard)
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (i : Fin 6) :
    orderedCompletionRetraction hlam data hcard (N + n) i =
      threeStepWeightEnergy
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard (N + n)) *
        sixNodeNodalWeight
          (orderedCompletionSpectrum hlam data hcard) i *
        ((orderedCompletionSpectrum hlam data hcard i - rho n) *
          (orderedCompletionSpectrum hlam data hcard i - sigma n)) /
        (sixNodeCanonicalCubic
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard (N + n))).eval
            (orderedCompletionSpectrum hlam data hcard i) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let wTail : ℕ → Fin 6 → ℝ := fun m ↦
    orderedCompletionRetraction hlam data hcard (N + m)
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hwpos : ∀ j, 0 < wTail n j := by
    intro j
    have hj := (factorData.block n).weight_positive (0 : Fin 4) j
    simpa [mu, wTail, sixNodeCanonicalWeightOrbit] using hj
  have heval :
      (sixNodeCanonicalCubic mu (wTail n)).eval (mu i) ≠ 0 := by
    have hphase0 : IsSixNodeCanonicalFactorPhase mu (wTail n)
        (factorData.block n).phase0 := by
      simpa [mu, wTail] using (factorData.block n).phase0_canonical
    have hphase1 : IsSixNodeCanonicalFactorPhase mu
        (threeStepWeightMap mu (wTail n)) (factorData.block n).phase1 := by
      simpa [mu, wTail, sixNodeCanonicalWeightOrbit] using
        (factorData.block n).phase1_canonical
    have hstep := hphase0.weightStep hphase1
    intro hz
    have hz0 : (factorData.block n).phase0.cubic.eval (mu i) = 0 := by
      rw [hphase0.cubic_eq]
      exact hz
    have hz1 : (factorData.block n).phase1.weight i = 0 := by
      simpa [hz0] using hstep i
    have hpos1 : 0 < (factorData.block n).phase1.weight i := by
      rw [hphase1.weight_eq]
      simpa [mu, wTail, sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (1 : Fin 4) i
    exact (ne_of_gt hpos1) hz1
  have hid := sixNode_explicit_recovery_identity_of_positive
    hmu hwpos i
  rw [factorData.explicitRecoveredQuadratic_factorization hmu n] at hid
  simp only [Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at hid
  apply (eq_div_iff heval).2
  simpa [mu, wTail] using hid

end SixNodePseudoOrbitFactorSequenceData

/-- Convergent labelled roots on a shifted ordered six-node completion tail
imply convergence of both signed parities of the original orbit.  The root
limits may lie at any endpoints of the two closed root intervals. -/
theorem threeStepOrbit_even_odd_tendsto_of_shifted_orderedCompletionRoots_tendsto
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {rhoStar sigmaStar : ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam data hcard)
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop (nhds rhoStar))
    (hsigma : Tendsto sigma atTop (nhds sigmaStar)) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 6 → ℝ :=
    orderedCompletionRetraction hlam data hcard
  let wTail : ℕ → Fin 6 → ℝ := fun n ↦ w (N + n)
  let energy : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu (wTail n)
  let cubic : ℕ → Polynomial ℝ := fun n ↦
    sixNodeCanonicalCubic mu (wTail n)
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hwpos (n : ℕ) (i : Fin 6) : 0 < wTail n i := by
    dsimp [wTail, w]
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simp only [spectralWeight, pow_ne_zero_iff two_ne_zero]
        exact hnonzero k j) hcard (N + n) i
  have heval (n : ℕ) (i : Fin 6) :
      (cubic n).eval (mu i) ≠ 0 := by
    have hphase0 : IsSixNodeCanonicalFactorPhase mu (wTail n)
        (factorData.block n).phase0 := by
      simpa [mu, wTail, w] using (factorData.block n).phase0_canonical
    have hphase1 : IsSixNodeCanonicalFactorPhase mu
        (threeStepWeightMap mu (wTail n)) (factorData.block n).phase1 := by
      simpa [mu, wTail, w, sixNodeCanonicalWeightOrbit] using
        (factorData.block n).phase1_canonical
    have hstep := hphase0.weightStep hphase1
    intro hz
    have hz0 : (factorData.block n).phase0.cubic.eval (mu i) = 0 := by
      rw [hphase0.cubic_eq]
      simpa [cubic] using hz
    have hz1 : (factorData.block n).phase1.weight i = 0 := by
      simpa [hz0] using hstep i
    have hpos1 : 0 < (factorData.block n).phase1.weight i := by
      rw [hphase1.weight_eq]
      simpa [mu, wTail, w, sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (1 : Fin 4) i
    exact (ne_of_gt hpos1) hz1
  have henergy : Tendsto energy atTop (nhds data.energy) := by
    have h := data.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [energy, wTail, w, mu, Function.comp_def, Nat.add_comm] using htail
  have hcoeff : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu (wTail n)) atTop
      (nhds data.cEven) := by
    have h := data.ordered_retraction_coefficients_tendsto_even
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [wTail, w, mu, Function.comp_def, Nat.add_comm] using htail
  have hcubic (i : Fin 6) : Tendsto
      (fun n ↦ (cubic n).eval (mu i)) atTop
      (nhds (threeStepLimitEval data.cEven (mu i))) := by
    simpa [cubic, sixNodeCanonicalCubic_eval, threeStepWeightEval] using
      tendsto_threeStepLimitEval_of_coefficients hcoeff (mu i)
  have hcubicNe (i : Fin 6) :
      threeStepLimitEval data.cEven (mu i) ≠ 0 := by
    simpa [mu] using data.ordered_even_eval_ne_zero hlam hcard i
  have hrecovery (n : ℕ) (i : Fin 6) :
      wTail n i = energy n * sixNodeNodalWeight mu i *
        ((mu i - rho n) * (mu i - sigma n)) /
          (cubic n).eval (mu i) := by
    have hid := sixNode_explicit_recovery_identity_of_positive
      hmu (hwpos n) i
    rw [show sixNodeExplicitRecoveredQuadratic mu (wTail n) =
        (Polynomial.X - Polynomial.C (rho n)) *
          (Polynomial.X - Polynomial.C (sigma n)) by
      simpa [mu, wTail, w] using
        factorData.explicitRecoveredQuadratic_factorization hmu n] at hid
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hid
    apply (eq_div_iff (heval n i)).2
    simpa [energy, cubic] using hid
  let wStar : Fin 6 → ℝ := fun i ↦
    data.energy * sixNodeNodalWeight mu i *
      ((mu i - rhoStar) * (mu i - sigmaStar)) /
        threeStepLimitEval data.cEven (mu i)
  have hwTail : Tendsto wTail atTop (nhds wStar) := by
    exact sixNodeWeights_tendsto_of_recovery_root_tendsto
      henergy hrho hsigma (tendsto_pi_nhds.2 hcubic) hcubicNe hrecovery
  have hw : Tendsto w atTop (nhds wStar) := by
    apply (tendsto_add_atTop_iff_nat N).mp
    simpa [wTail, Nat.add_comm] using hwTail
  exact threeStepOrbit_even_odd_tendsto_of_orderedCompletionRetraction_tendsto
    hlam hblock data hcard hw

end

end ProofProject
