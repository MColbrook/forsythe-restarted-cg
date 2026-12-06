module

public import ProofProject.SixNodeRecoveryConvergence
public import ProofProject.SixNodeSmoothRecoveredCoordinates
public import ProofProject.ThreeStepLimitFactors

@[expose] public section


/-!
# Final six-node recovery from convergent second-kind roots

This module closes the algebraic part of the six-node argument.  Once the
two labelled roots of the explicit recovered quadratic converge, coefficient
and energy convergence recover the squared weights, and the exact signed
block relation recovers both parity limits.
-/

namespace ProofProject

noncomputable section

open Filter

private theorem sixNode_orbit_explicit_recovery_identity
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (i : Fin 6) :
    w i * (sixNodeCanonicalCubic lam w).eval (lam i) =
      threeStepWeightEnergy lam w * sixNodeNodalWeight lam i *
        (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) := by
  obtain ⟨phase, hphase⟩ := exists_sixNodeCanonicalFactorPhase hlam hw
  rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
  simpa [hphase.weight_eq, hphase.cubic_eq, hphase.energy_eq] using
    phase.recovery i

/-- Root convergence is the sole remaining local dynamical input for an
exact positive six-node orbit whose limiting completion contains every
node. -/
theorem sixNodeOrbit_even_odd_tendsto_of_recoveredRoots_tendsto
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → Fin 6 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {rho sigma : ℕ → ℝ} {rhoStar sigmaStar : ℝ}
    (hfactor : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam
          (spectralWeight (y (2 * n))) =
        (Polynomial.X - Polynomial.C (rho n)) *
          (Polynomial.X - Polynomial.C (sigma n)))
    (hrho : Tendsto rho atTop (nhds rhoStar))
    (hsigma : Tendsto sigma atTop (nhds sigmaStar))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ}
    (hHpos : 0 < H)
    (hcEven : Tendsto
      (fun n ↦ threeStepCoefficients lam (y (2 * n)))
      atTop (nhds cEven))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (hcompletion : ∀ i : Fin 6,
      threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i) = H) :
    ∃ u v : Fin 6 → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let w : ℕ → Fin 6 → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let energy : ℕ → ℝ := fun n ↦ threeStepWeightEnergy lam (w n)
  let cubic : ℕ → Polynomial ℝ := fun n ↦ sixNodeCanonicalCubic lam (w n)
  have hwpos (n : ℕ) (i : Fin 6) : 0 < w n i := by
    exact sq_pos_of_ne_zero (hnonzero (2 * n) i)
  have heval (n : ℕ) (i : Fin 6) :
      (cubic n).eval (lam i) ≠ 0 := by
    intro hi
    have hi' : threeStepEval lam (y (2 * n)) (lam i) = 0 := by
      simpa [cubic, w] using hi
    have hnext := isThreeStepSpectralBlock_eq (hblock (2 * n)) i
    rw [hi'] at hnext
    norm_num at hnext
    exact hnonzero (2 * n + 1) i hnext
  have henergy : Tendsto energy atTop (nhds H) := by
    simpa [energy, w, threeStepOrbitEnergy, Function.comp_def] using
      hH.comp
        (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
  have hcubic (i : Fin 6) : Tendsto
      (fun n ↦ (cubic n).eval (lam i)) atTop
      (nhds (threeStepLimitEval cEven (lam i))) := by
    simpa [cubic, w, threeStepEval] using
      tendsto_threeStepLimitEval_of_coefficients hcEven (lam i)
  have hcubicNe (i : Fin 6) :
      threeStepLimitEval cEven (lam i) ≠ 0 := by
    intro hi
    have hcomp := hcompletion i
    rw [hi, zero_mul] at hcomp
    exact hHpos.ne' hcomp.symm
  have hrecovery (n : ℕ) (i : Fin 6) :
      w n i = energy n * sixNodeNodalWeight lam i *
        ((lam i - rho n) * (lam i - sigma n)) /
          (cubic n).eval (lam i) := by
    have hid := sixNode_orbit_explicit_recovery_identity
      hlam (hwpos n) i
    rw [hfactor n] at hid
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hid
    apply (eq_div_iff (heval n i)).2
    simpa [w, energy, cubic] using hid
  let wStar : Fin 6 → ℝ := fun i ↦
    H * sixNodeNodalWeight lam i *
      ((lam i - rhoStar) * (lam i - sigmaStar)) /
        threeStepLimitEval cEven (lam i)
  have hwTendsto : Tendsto w atTop (nhds wStar) := by
    exact sixNodeWeights_tendsto_of_recovery_root_tendsto
      henergy hrho hsigma (tendsto_pi_nhds.2 hcubic) hcubicNe hrecovery
  apply threeStepOrbit_even_odd_tendsto_of_weight_tendsto hblock
  simpa [w] using hwTendsto

end

end ProofProject
