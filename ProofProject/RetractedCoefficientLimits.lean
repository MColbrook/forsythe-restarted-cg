module

public import ProofProject.TwoStepRetractedTail
public import ProofProject.FourNodeLimit

@[expose] public section


/-!
# Coefficient limits survive geometric face retraction

The common restart-two/restart-three strategy first proves convergence of the
monic residual coefficients and only then studies the exceptional support
geometry. This module gives the restart-two transfer needed by the
four-node branch: a geometrically close retraction has the same current and
one-step coefficient limits as the exact orbit.
-/

namespace ProofProject

noncomputable section

open scoped Topology
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem twoMonicCoefficients_tendsto_of_geometric_close_on_regularCompact
    {lam : ι → ℝ} {w v : ℕ → ι → ℝ}
    {delta energy E theta : ℝ} {p : ℝ × ℝ}
    (hdelta : 0 < delta) (hE : 0 ≤ E)
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hw : ∀ n, w n ∈ twoStepRegularCompact lam delta energy)
    (hv : ∀ n, v n ∈ twoStepRegularCompact lam delta energy)
    (hclose : ∀ n, dist (w n) (v n) ≤ E * theta ^ n)
    (hlim : Tendsto (fun n ↦ twoMonicCoefficients lam (w n)) atTop (nhds p)) :
    Tendsto (fun n ↦ twoMonicCoefficients lam (v n)) atTop (nhds p) := by
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_twoMonicCoefficients_regularCompact
      lam hdelta
  have hpow : Tendsto (fun n : ℕ ↦ theta ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one htheta0 htheta1
  have henv : Tendsto (fun n : ℕ ↦ L * E * theta ^ n) atTop (nhds 0) := by
    have hconst : Tendsto (fun _ : ℕ ↦ L * E) atTop (nhds (L * E)) :=
      tendsto_const_nhds
    simpa [mul_assoc] using hconst.mul hpow
  have hdist : Tendsto
      (fun n ↦ dist (twoMonicCoefficients lam (w n))
        (twoMonicCoefficients lam (v n))) atTop (nhds 0) := by
    apply squeeze_zero (fun n ↦ dist_nonneg)
      (fun n ↦ ?_) henv
    calc
      dist (twoMonicCoefficients lam (w n))
          (twoMonicCoefficients lam (v n)) ≤ L * dist (w n) (v n) :=
        hLip (w n) (hw n) (v n) (hv n)
      _ ≤ L * (E * theta ^ n) :=
        mul_le_mul_of_nonneg_left (hclose n) hL
      _ = L * E * theta ^ n := by ring
  exact hlim.congr_dist hdist

theorem twoMonicCoefficients_tendsto_current_and_map_of_geometric_close
    {lam : ι → ℝ} {w v : ℕ → ι → ℝ}
    {delta energy E theta : ℝ} {p q : ℝ × ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) (hE : 0 ≤ E)
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hw : ∀ n, w n ∈ twoStepTransitionCompact lam delta energy)
    (hv : ∀ n, v n ∈ twoStepTransitionCompact lam delta energy)
    (hclose : ∀ n, dist (w n) (v n) ≤ E * theta ^ n)
    (hp : Tendsto (fun n ↦ twoMonicCoefficients lam (w n)) atTop (nhds p))
    (hq : Tendsto
      (fun n ↦ twoMonicCoefficients lam (twoStepWeightMap lam (w n)))
      atTop (nhds q)) :
    Tendsto (fun n ↦ twoMonicCoefficients lam (v n)) atTop (nhds p) ∧
      Tendsto
        (fun n ↦ twoMonicCoefficients lam (twoStepWeightMap lam (v n)))
        atTop (nhds q) := by
  have hcurrent :=
    twoMonicCoefficients_tendsto_of_geometric_close_on_regularCompact
      hdelta hE htheta0 htheta1 (fun n ↦ (hw n).1) (fun n ↦ (hv n).1)
      hclose hp
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_twoStepWeightMap_regularCompact
      lam hdelta henergy
  have hmapClose (n : ℕ) :
      dist (twoStepWeightMap lam (w n)) (twoStepWeightMap lam (v n)) ≤
        (L * E) * theta ^ n := by
    calc
      dist (twoStepWeightMap lam (w n)) (twoStepWeightMap lam (v n)) ≤
          L * dist (w n) (v n) := hLip (w n) (hw n).1 (v n) (hv n).1
      _ ≤ L * (E * theta ^ n) :=
        mul_le_mul_of_nonneg_left (hclose n) hL
      _ = (L * E) * theta ^ n := by ring
  have hmapped :=
    twoMonicCoefficients_tendsto_of_geometric_close_on_regularCompact
      hdelta (mul_nonneg hL hE) htheta0 htheta1
      (fun n ↦ (hw n).2) (fun n ↦ (hv n).2) hmapClose hq
  exact ⟨hcurrent, hmapped⟩

theorem fourNodeWeightDefect_tendsto_zero_of_coefficient_limits
    {lam : ι → ℝ} {S : Finset ι} {v : ℕ → ι → ℝ}
    {aE bE aO bO h : ℝ}
    (hcurrent : Tendsto (fun n ↦ twoMonicCoefficients lam (v n))
      atTop (nhds (aE, bE)))
    (hmapped : Tendsto
      (fun n ↦ twoMonicCoefficients lam (twoStepWeightMap lam (v n)))
      atTop (nhds (aO, bO)))
    (hfactor :
      twoStepLimitPolynomial aE bE * twoStepLimitPolynomial aO bO =
        fourNodeNodal lam S + Polynomial.C h) :
    Tendsto (fun n ↦ fourNodeWeightDefect lam S (v n))
      atTop (nhds 0) := by
  have haE : Tendsto (fun n ↦ twoMonicLinearCoeff lam (v n))
      atTop (nhds aE) := by
    simpa [twoMonicCoefficients, Function.comp_def] using
      (continuous_fst.tendsto (aE, bE)).comp hcurrent
  have haO : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (twoStepWeightMap lam (v n)))
      atTop (nhds aO) := by
    simpa [twoMonicCoefficients, Function.comp_def] using
      (continuous_fst.tendsto (aO, bO)).comp hmapped
  have hsum := fourNode_limit_linear_coeff_sum hfactor
  have ht := (haE.add haO).sub
    (tendsto_const_nhds : Tendsto
      (fun _ : ℕ ↦ (fourNodeNodal lam S).coeff 3) atTop
      (nhds ((fourNodeNodal lam S).coeff 3)))
  simpa [fourNodeWeightDefect_eq, hsum] using ht

theorem tendsto_twoMonicEval_of_twoMonicCoefficients
    {lam : ι → ℝ} {v : ℕ → ι → ℝ} {a b t : ℝ}
    (hcoeff : Tendsto (fun n ↦ twoMonicCoefficients lam (v n))
      atTop (nhds (a, b))) :
    Tendsto (fun n ↦ twoMonicEval lam (v n) t)
      atTop (nhds (twoStepLimitEval a b t)) := by
  have ha : Tendsto (fun n ↦ twoMonicLinearCoeff lam (v n))
      atTop (nhds a) := by
    simpa [twoMonicCoefficients, Function.comp_def] using
      (continuous_fst.tendsto (a, b)).comp hcoeff
  have hb : Tendsto (fun n ↦ twoMonicConstantCoeff lam (v n))
      atTop (nhds b) := by
    simpa [twoMonicCoefficients, Function.comp_def] using
      (continuous_snd.tendsto (a, b)).comp hcoeff
  unfold twoMonicEval twoStepLimitEval
  exact (tendsto_const_nhds.add (ha.mul tendsto_const_nhds)).add hb

/-- Geometric retraction preserves the limiting monic energy on a regular
compact set. -/
theorem twoMonicEnergy_tendsto_of_geometric_close_on_regularCompact
    {lam : ι → ℝ} {w v : ℕ → ι → ℝ}
    {delta energy E theta H : ℝ}
    (hdelta : 0 < delta) (hE : 0 ≤ E)
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hw : ∀ n, w n ∈ twoStepRegularCompact lam delta energy)
    (hv : ∀ n, v n ∈ twoStepRegularCompact lam delta energy)
    (hclose : ∀ n, dist (w n) (v n) ≤ E * theta ^ n)
    (hlim : Tendsto (fun n ↦ twoMonicEnergy lam (w n)) atTop (nhds H)) :
    Tendsto (fun n ↦ twoMonicEnergy lam (v n)) atTop (nhds H) := by
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_twoMonicEnergy_regularCompact lam hdelta
  have hpow : Tendsto (fun n : ℕ ↦ theta ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one htheta0 htheta1
  have henv : Tendsto (fun n : ℕ ↦ L * E * theta ^ n) atTop (nhds 0) := by
    simpa [mul_assoc] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ L * E) atTop
        (nhds (L * E))).mul hpow
  have hdist : Tendsto
      (fun n ↦ dist (twoMonicEnergy lam (w n))
        (twoMonicEnergy lam (v n))) atTop (nhds 0) := by
    apply squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) henv
    calc
      dist (twoMonicEnergy lam (w n)) (twoMonicEnergy lam (v n)) ≤
          L * dist (w n) (v n) := hLip (w n) (hw n) (v n) (hv n)
      _ ≤ L * (E * theta ^ n) :=
        mul_le_mul_of_nonneg_left (hclose n) hL
      _ = L * E * theta ^ n := by ring
  exact hlim.congr_dist hdist

end

end ProofProject
