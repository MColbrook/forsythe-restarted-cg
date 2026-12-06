module

public import ProofProject.ThreeStepCompletionReindexDynamics
public import ProofProject.SixNodeRecoveredQuadraticLipschitz
public import ProofProject.SixNodeSeparatedRootStability

@[expose] public section


/-!
# Root errors for a regular six-node pseudo-orbit

This file completes the regular perturbation bridge at the level of the two
labelled roots.  A summable defect in the two-block weight return first gives
a summable defect in the recovered quadratic coefficients.  Fixed separation
of the two root intervals then turns the two residual evaluations into
summable labelled-root errors.

All compact hypotheses below may hold only eventually: the finite prefix is
removed explicitly with `summable_nat_add_iff`.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

/-- If a pseudo-orbit lies in a stronger transition compact and has summable
return defect, then its exact returned points eventually lie in the weaker
transition compact. -/
theorem eventually_threeStepWeightReturn_mem_transitionCompact_of_summable_defect
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} {w : ℕ → ι → ℝ} {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hw : ∀ n, w n ∈ threeStepWeightTransitionCompact lam
      (2 * delta) (2 * energy))
    (hdefect : Summable (fun n ↦
      dist (w (n + 1)) (threeStepWeightReturn lam (w n)))) :
    ∀ᶠ n in atTop,
      threeStepWeightReturn lam (w n) ∈
        threeStepWeightTransitionCompact lam delta energy := by
  obtain ⟨r, hr, hstable⟩ :=
    exists_threeStepWeightTransitionCompact_stability_radius
      lam hdelta henergy
  have hzero : Tendsto
      (fun n ↦ dist (w (n + 1)) (threeStepWeightReturn lam (w n)))
      atTop (nhds 0) := hdefect.tendsto_atTop_zero
  have hsmall : ∀ᶠ n in atTop,
      dist (w (n + 1)) (threeStepWeightReturn lam (w n)) < r :=
    hzero.eventually (eventually_lt_nhds hr)
  filter_upwards [hsmall] with n hn
  have hreturnSimplex : threeStepWeightReturn lam (w n) ∈
      stdSimplex ℝ ι := by
    constructor
    · exact threeStepWeightReturn_nonneg (hw n).1.1.1.1
    · exact threeStepWeightReturn_sum
        (threeStepWeightRegularCompact_energy_ne
          (mul_pos (by norm_num) henergy) (hw n).2)
  exact hstable (w (n + 1)) (hw (n + 1))
    (threeStepWeightReturn lam (w n)) hreturnSimplex (by
      simpa [dist_comm] using hn)

/-- Eventual membership of both sides in one regular compact is enough for a
summable recovered-quadratic coefficient defect. -/
theorem summable_dist_sixNodeRecoveredQuadraticCoefficients_of_eventually_regular
    (lam : Fin 6 → ℝ) (hlam : Function.Injective lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy)
    {w v : ℕ → Fin 6 → ℝ}
    (hw : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightRegularCompact lam delta energy)
    (hv : ∀ᶠ n in atTop,
      v n ∈ threeStepWeightRegularCompact lam delta energy)
    (hWV : Summable (fun n ↦ dist (w n) (v n))) :
    Summable (fun n ↦
      dist (sixNodeExplicitRecoveredQuadraticCoefficients lam (w n))
        (sixNodeExplicitRecoveredQuadraticCoefficients lam (v n))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hw.and hv)
  have hshiftDist : Summable (fun n ↦
      dist (w (N + n)) (v (N + n))) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff N).2 hWV
  have hshiftCoeff : Summable (fun n ↦
      dist
        (sixNodeExplicitRecoveredQuadraticCoefficients lam (w (N + n)))
        (sixNodeExplicitRecoveredQuadraticCoefficients lam (v (N + n)))) := by
    apply summable_dist_sixNodeRecoveredQuadraticCoefficients
      lam hlam hdelta henergy
      (fun n ↦ (hN (N + n) (Nat.le_add_right N n)).1)
      (fun n ↦ (hN (N + n) (Nat.le_add_right N n)).2)
      hshiftDist
  apply (summable_nat_add_iff N).1
  simpa [Nat.add_comm] using hshiftCoeff

/-- Pointwise Lipschitz stability of both labelled roots on one regular
compact.  The constant is uniform through the two endpoint faces because
the lower and upper root intervals are separated by the fixed middle gap. -/
theorem exists_bound_sixNode_rootErrors_of_regular_weight_pseudoorbit
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (hregNext : ∀ n,
      w (n + 1) ∈ threeStepWeightRegularCompact lam delta energy)
    (hregReturn : ∀ n,
      threeStepWeightReturn lam (w n) ∈
        threeStepWeightRegularCompact lam delta energy)
    (hrho : ∀ n, rho n ∈ Icc (lam 1) (lam 2))
    (hsigma : ∀ n, sigma n ∈ Icc (lam 3) (lam 4))
    (hrhoReturn : ∀ n, rhoReturn n ∈ Icc (lam 1) (lam 2))
    (hsigmaReturn : ∀ n, sigmaReturn n ∈ Icc (lam 3) (lam 4))
    (hfactor : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam (w n) =
        (X - C (rho n)) * (X - C (sigma n)))
    (hfactorReturn : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam (w n)) =
        (X - C (rhoReturn n)) * (X - C (sigmaReturn n))) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ n, |rho (n + 1) - rhoReturn n| ≤
        K * dist (w (n + 1)) (threeStepWeightReturn lam (w n))) ∧
      ∀ n, |sigma (n + 1) - sigmaReturn n| ≤
        K * dist (w (n + 1)) (threeStepWeightReturn lam (w n)) := by
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_sixNodeRecoveredQuadraticCoefficients
      lam hord.injective hdelta henergy
  let gap : ℝ := lam 3 - lam 2
  have hgap : 0 < gap := sub_pos.mpr hord.2.2.1
  let R : ℝ := max |lam 1| |lam 4|
  have hR : 0 ≤ R := (abs_nonneg (lam 1)).trans (le_max_left _ _)
  have hrhoReturnBound (n : ℕ) : |rhoReturn n| ≤ R := by
    apply abs_le_max_abs_abs (hrhoReturn n).1
    exact (hrhoReturn n).2.trans
      ((hord.2.2.1.trans hord.2.2.2.1).le)
  have hsigmaReturnBound (n : ℕ) : |sigmaReturn n| ≤ R := by
    apply abs_le_max_abs_abs
    · exact ((hord.2.1.trans hord.2.2.1).le).trans
        (hsigmaReturn n).1
    · exact (hsigmaReturn n).2
  let K : ℝ := (1 / gap) * (R + 1) * L
  have hK : 0 ≤ K := by
    exact mul_nonneg
      (mul_nonneg (one_div_nonneg.mpr hgap.le) (by positivity)) hL
  let Knext : ℕ → Polynomial ℝ := fun n ↦
    sixNodeExplicitRecoveredQuadratic lam (w (n + 1))
  let Kreturn : ℕ → Polynomial ℝ := fun n ↦
    sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightReturn lam (w n))
  have hmonicNext (n : ℕ) :
      Polynomial.IsMonicOfDegree (Knext n) 2 := by
    rw [show Knext n =
      (X - C (rho (n + 1))) * (X - C (sigma (n + 1))) by
        simpa [Knext] using hfactor (n + 1)]
    simpa using (Polynomial.isMonicOfDegree_X_sub_one (rho (n + 1))).mul
      (Polynomial.isMonicOfDegree_X_sub_one (sigma (n + 1)))
  have hmonicReturn (n : ℕ) :
      Polynomial.IsMonicOfDegree (Kreturn n) 2 := by
    rw [show Kreturn n =
      (X - C (rhoReturn n)) * (X - C (sigmaReturn n)) by
        simpa [Kreturn] using hfactorReturn n]
    simpa using (Polynomial.isMonicOfDegree_X_sub_one (rhoReturn n)).mul
      (Polynomial.isMonicOfDegree_X_sub_one (sigmaReturn n))
  refine ⟨K, hK, ?_, ?_⟩
  · intro n
    have hcoeff :
        dist (fun j : Fin 2 ↦ (Knext n).coeff (j : ℕ))
            (fun j : Fin 2 ↦ (Kreturn n).coeff (j : ℕ)) ≤
          L * dist (w (n + 1))
            (threeStepWeightReturn lam (w n)) := by
      change dist
          (sixNodeExplicitRecoveredQuadraticCoefficients lam (w (n + 1)))
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam (w n))) ≤ _
      exact hLip _ (hregNext n) _ (hregReturn n)
    have heval :
        |(Knext n).eval (rhoReturn n) -
            (Kreturn n).eval (rhoReturn n)| ≤
          (R + 1) * L *
            dist (w (n + 1)) (threeStepWeightReturn lam (w n)) := by
      calc
        _ ≤ (|rhoReturn n| + 1) *
            dist (fun j : Fin 2 ↦ (Knext n).coeff (j : ℕ))
              (fun j : Fin 2 ↦ (Kreturn n).coeff (j : ℕ)) :=
          abs_monicQuadratic_eval_sub_le_coefficients_dist
            (hmonicNext n) (hmonicReturn n) _
        _ ≤ (R + 1) *
            (L * dist (w (n + 1))
              (threeStepWeightReturn lam (w n))) := by
          have hr : |rhoReturn n| + 1 ≤ R + 1 := by
            linarith [hrhoReturnBound n]
          exact mul_le_mul hr hcoeff dist_nonneg (by positivity)
        _ = _ := by ring
    have hraw := gap_mul_abs_lowerRoot_sub_le_abs_eval_sub
      hgap (hrhoReturn n).2 (hsigma (n + 1)).1
      (by simpa [Kreturn] using hfactorReturn n)
      (by simpa [Knext] using hfactor (n + 1))
    calc
      |rho (n + 1) - rhoReturn n| ≤
          |(Knext n).eval (rhoReturn n) -
              (Kreturn n).eval (rhoReturn n)| / gap := by
        apply (le_div_iff₀ hgap).2
        simpa [gap, Knext, Kreturn, mul_comm] using hraw
      _ = (1 / gap) *
            |(Knext n).eval (rhoReturn n) -
              (Kreturn n).eval (rhoReturn n)| := by ring
      _ ≤ (1 / gap) * ((R + 1) * L *
          dist (w (n + 1)) (threeStepWeightReturn lam (w n))) :=
        mul_le_mul_of_nonneg_left heval (one_div_nonneg.mpr hgap.le)
      _ = K * dist (w (n + 1))
          (threeStepWeightReturn lam (w n)) := by ring
  · intro n
    have hcoeff :
        dist (fun j : Fin 2 ↦ (Knext n).coeff (j : ℕ))
            (fun j : Fin 2 ↦ (Kreturn n).coeff (j : ℕ)) ≤
          L * dist (w (n + 1))
            (threeStepWeightReturn lam (w n)) := by
      change dist
          (sixNodeExplicitRecoveredQuadraticCoefficients lam (w (n + 1)))
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam (w n))) ≤ _
      exact hLip _ (hregNext n) _ (hregReturn n)
    have heval :
        |(Knext n).eval (sigmaReturn n) -
            (Kreturn n).eval (sigmaReturn n)| ≤
          (R + 1) * L *
            dist (w (n + 1)) (threeStepWeightReturn lam (w n)) := by
      calc
        _ ≤ (|sigmaReturn n| + 1) *
            dist (fun j : Fin 2 ↦ (Knext n).coeff (j : ℕ))
              (fun j : Fin 2 ↦ (Kreturn n).coeff (j : ℕ)) :=
          abs_monicQuadratic_eval_sub_le_coefficients_dist
            (hmonicNext n) (hmonicReturn n) _
        _ ≤ (R + 1) *
            (L * dist (w (n + 1))
              (threeStepWeightReturn lam (w n))) := by
          have hs : |sigmaReturn n| + 1 ≤ R + 1 := by
            linarith [hsigmaReturnBound n]
          exact mul_le_mul hs hcoeff dist_nonneg (by positivity)
        _ = _ := by ring
    have hraw := gap_mul_abs_upperRoot_sub_le_abs_eval_sub
      hgap (hrho (n + 1)).2 (hsigmaReturn n).1
      (by simpa [Kreturn] using hfactorReturn n)
      (by simpa [Knext] using hfactor (n + 1))
    calc
      |sigma (n + 1) - sigmaReturn n| ≤
          |(Knext n).eval (sigmaReturn n) -
              (Kreturn n).eval (sigmaReturn n)| / gap := by
        apply (le_div_iff₀ hgap).2
        simpa [gap, Knext, Kreturn, mul_comm] using hraw
      _ = (1 / gap) *
            |(Knext n).eval (sigmaReturn n) -
              (Kreturn n).eval (sigmaReturn n)| := by ring
      _ ≤ (1 / gap) * ((R + 1) * L *
          dist (w (n + 1)) (threeStepWeightReturn lam (w n))) :=
        mul_le_mul_of_nonneg_left heval (one_div_nonneg.mpr hgap.le)
      _ = K * dist (w (n + 1))
          (threeStepWeightReturn lam (w n)) := by ring

/-- On the separated six-node root rectangle, a summable regular weight
pseudo-orbit has summable errors relative to the roots of its exact return.
The statement assumes only the two displayed factorizations;
their monicity is proved algebraically. -/
theorem summable_sixNode_rootErrors_of_regular_weight_pseudoorbit
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (hregNext : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightRegularCompact lam delta energy)
    (hregReturn : ∀ᶠ n in atTop,
      threeStepWeightReturn lam (w n) ∈
        threeStepWeightRegularCompact lam delta energy)
    (hdefect : Summable (fun n ↦
      dist (w (n + 1)) (threeStepWeightReturn lam (w n))))
    (hrho : ∀ n, rho n ∈ Icc (lam 1) (lam 2))
    (hsigma : ∀ n, sigma n ∈ Icc (lam 3) (lam 4))
    (hrhoReturn : ∀ n, rhoReturn n ∈ Icc (lam 1) (lam 2))
    (hsigmaReturn : ∀ n, sigmaReturn n ∈ Icc (lam 3) (lam 4))
    (hfactor : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam (w n) =
        (X - C (rho n)) * (X - C (sigma n)))
    (hfactorReturn : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam (w n)) =
        (X - C (rhoReturn n)) * (X - C (sigmaReturn n))) :
    Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) := by
  let Knext : ℕ → Polynomial ℝ := fun n ↦
    sixNodeExplicitRecoveredQuadratic lam (w (n + 1))
  let Kreturn : ℕ → Polynomial ℝ := fun n ↦
    sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightReturn lam (w n))
  have hcoeff : Summable (fun n ↦
      dist (fun j : Fin 2 ↦ (Knext n).coeff (j : ℕ))
        (fun j : Fin 2 ↦ (Kreturn n).coeff (j : ℕ))) := by
    change Summable (fun n ↦
      dist
        (sixNodeExplicitRecoveredQuadraticCoefficients lam (w (n + 1)))
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam (w n))))
    exact
      summable_dist_sixNodeRecoveredQuadraticCoefficients_of_eventually_regular
        lam hord.injective hdelta henergy hregNext hregReturn hdefect
  have hmonicNext (n : ℕ) :
      Polynomial.IsMonicOfDegree (Knext n) 2 := by
    change Polynomial.IsMonicOfDegree
      (sixNodeExplicitRecoveredQuadratic lam (w (n + 1))) 2
    rw [hfactor (n + 1)]
    simpa using (Polynomial.isMonicOfDegree_X_sub_one (rho (n + 1))).mul
      (Polynomial.isMonicOfDegree_X_sub_one (sigma (n + 1)))
  have hmonicReturn (n : ℕ) :
      Polynomial.IsMonicOfDegree (Kreturn n) 2 := by
    change Polynomial.IsMonicOfDegree
      (sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam (w n))) 2
    rw [hfactorReturn n]
    simpa using (Polynomial.isMonicOfDegree_X_sub_one (rhoReturn n)).mul
      (Polynomial.isMonicOfDegree_X_sub_one (sigmaReturn n))
  let R : ℝ := max |lam 1| |lam 4|
  have hR : 0 ≤ R := le_max_of_le_left (abs_nonneg (lam 1))
  have hrhoBound (n : ℕ) : |rhoReturn n| ≤ R := by
    apply abs_le_max_abs_abs (hrhoReturn n).1
    exact (hrhoReturn n).2.trans
      ((hord.2.2.1.trans hord.2.2.2.1).le)
  have hsigmaBound (n : ℕ) : |sigmaReturn n| ≤ R := by
    apply abs_le_max_abs_abs
    · exact ((hord.2.1.trans hord.2.2.1).le).trans
        (hsigmaReturn n).1
    · exact (hsigmaReturn n).2
  have hlowerEval : Summable (fun n ↦
      |(Knext n).eval (rhoReturn n) -
        (Kreturn n).eval (rhoReturn n)|) :=
    summable_abs_monicQuadratic_eval_sub_of_coefficients_dist
      hR hrhoBound hmonicNext hmonicReturn hcoeff
  have hupperEval : Summable (fun n ↦
      |(Knext n).eval (sigmaReturn n) -
        (Kreturn n).eval (sigmaReturn n)|) :=
    summable_abs_monicQuadratic_eval_sub_of_coefficients_dist
      hR hsigmaBound hmonicNext hmonicReturn hcoeff
  apply summable_sixNode_rootErrors_of_summable_evalErrors
    hord hrho hsigma hrhoReturn hsigmaReturn
      (fun n ↦ by simpa [Knext] using hfactor (n + 1))
      (fun n ↦ by simpa [Kreturn] using hfactorReturn n)
      hlowerEval hupperEval

/-- Transition-compact wrapper: the exact returned weights acquire the
regularity required above automatically from the summable pseudo-orbit
defect. -/
theorem summable_sixNode_rootErrors_of_transitionCompact_pseudoorbit
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (htransition : ∀ n,
      w n ∈ threeStepWeightTransitionCompact lam
        (2 * delta) (2 * energy))
    (hdefect : Summable (fun n ↦
      dist (w (n + 1)) (threeStepWeightReturn lam (w n))))
    (hrho : ∀ n, rho n ∈ Icc (lam 1) (lam 2))
    (hsigma : ∀ n, sigma n ∈ Icc (lam 3) (lam 4))
    (hrhoReturn : ∀ n, rhoReturn n ∈ Icc (lam 1) (lam 2))
    (hsigmaReturn : ∀ n, sigmaReturn n ∈ Icc (lam 3) (lam 4))
    (hfactor : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam (w n) =
        (X - C (rho n)) * (X - C (sigma n)))
    (hfactorReturn : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam (w n)) =
        (X - C (rhoReturn n)) * (X - C (sigmaReturn n))) :
    Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) := by
  have hregNext : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightRegularCompact lam delta energy :=
    Filter.Eventually.of_forall fun n ↦
      threeStepWeightRegularCompact_mono
        (show delta ≤ 2 * delta by linarith)
        (show energy ≤ 2 * energy by linarith)
        (htransition (n + 1)).1
  have hregReturn : ∀ᶠ n in atTop,
      threeStepWeightReturn lam (w n) ∈
        threeStepWeightRegularCompact lam delta energy :=
    (eventually_threeStepWeightReturn_mem_transitionCompact_of_summable_defect
      hdelta henergy htransition hdefect).mono fun _ hn ↦ hn.1
  exact summable_sixNode_rootErrors_of_regular_weight_pseudoorbit
    hord hdelta henergy hregNext hregReturn hdefect
      hrho hsigma hrhoReturn hsigmaReturn hfactor hfactorReturn

end

end ProofProject
