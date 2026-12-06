module

public import ProofProject.FourNodePseudoOrbit
public import ProofProject.Perturbation

@[expose] public section


/-!
# Four-node orientation for a geometric weight pseudo-orbit

This is the analytic assembly of the simplified restart-two core.  The exact
weight return supplies the multiplicative defect and oriented drift.  A single
compact Lipschitz bound for `(alpha, defect)` supplies both perturbation errors.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000

theorem fourNodeWeightPseudoOrbit_alpha_tendsto
    {lam : ι → ℝ} (hlamPos : ∀ i, 0 < lam i)
    (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {v : ℕ → ι → ℝ} {delta energy D theta B : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hD : 0 ≤ D) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hB : 0 ≤ B)
    (hv : ∀ n, v n ∈ twoStepTransitionCompact lam delta energy)
    (hGv : ∀ n, twoStepWeightReturn lam (v n) ∈
      twoStepTransitionCompact lam delta energy)
    (hsupport : ∀ n i, i ∉ S → v n i = 0)
    (hL1 : ∀ n, fourNodeTransportFactor lam S
      (fourNodeAlpha lam S (twoStepWeightMap lam (v n)))
      (twoStepWeightMap lam (v n)) ≠ 0)
    (hL2 : ∀ n, fourNodeTransportFactor lam S
      (fourNodeAlpha lam S (twoStepWeightReturn lam (v n)))
      (twoStepWeightReturn lam (v n)) ≠ 0)
    (hpseudo : ∀ n,
      dist (v (n + 1)) (twoStepWeightReturn lam (v n)) ≤ D * theta ^ n)
    (hbelow : BddBelow (Set.range (fun n ↦ fourNodeAlpha lam S (v n))))
    (habove : BddAbove (Set.range (fun n ↦ fourNodeAlpha lam S (v n))))
    (hMlim : Tendsto
      (fun n ↦ fourNodeWeightReturnMultiplier lam S (v n))
      atTop (nhds 1))
    (hAbound : ∀ n, |fourNodeWeightReturnDriftCoeff lam S (v n)| ≤ B)
    (hAsign :
      (∀ n, 0 ≤ fourNodeWeightReturnDriftCoeff lam S (v n)) ∨
      (∀ n, fourNodeWeightReturnDriftCoeff lam S (v n) ≤ 0)) :
    ∃ a : ℝ,
      Tendsto (fun n ↦ fourNodeAlpha lam S (v n)) atTop (nhds a) := by
  let alpha : ℕ → ℝ := fun n ↦ fourNodeAlpha lam S (v n)
  let c : ℕ → ℝ := fun n ↦ fourNodeWeightDefect lam S (v n)
  let M : ℕ → ℝ := fun n ↦ fourNodeWeightReturnMultiplier lam S (v n)
  let A : ℕ → ℝ := fun n ↦ fourNodeWeightReturnDriftCoeff lam S (v n)
  let xi : ℕ → ℝ := fun n ↦
    fourNodeWeightDefect lam S (v (n + 1)) -
      fourNodeWeightDefect lam S (twoStepWeightReturn lam (v n))
  let eta : ℕ → ℝ := fun n ↦
    fourNodeAlpha lam S (v (n + 1)) -
      fourNodeAlpha lam S (twoStepWeightReturn lam (v n))
  have hexact (n : ℕ) := fourNodeWeight_exact_return hlam hS
    (isRegularTwoStepWeight_of_mem_regularCompact hlamPos hdelta henergy (hv n).1)
    (isRegularTwoStepWeight_of_mem_regularCompact hlamPos hdelta henergy (hv n).2)
    (isRegularTwoStepWeight_of_mem_regularCompact hlamPos hdelta henergy (hGv n).1)
    (isRegularTwoStepWeight_of_mem_regularCompact hlamPos hdelta henergy (hGv n).2)
    (hsupport n) (hL1 n) (hL2 n)
  have hc (n : ℕ) : c (n + 1) = M n * c n + xi n := by
    dsimp [c, M, xi]
    rw [(hexact n).1]
    ring
  have halpha (n : ℕ) :
      alpha (n + 1) - alpha n = A n * c n + eta n := by
    dsimp [alpha, A, c, eta]
    rw [show fourNodeAlpha lam S (v (n + 1)) -
          fourNodeAlpha lam S (v n) =
        (fourNodeAlpha lam S (v (n + 1)) -
            fourNodeAlpha lam S (twoStepWeightReturn lam (v n))) +
      (fourNodeAlpha lam S (twoStepWeightReturn lam (v n)) -
            fourNodeAlpha lam S (v n)) by ring,
      (hexact n).2]
    ring
  obtain ⟨L, hL, hcoordLip⟩ :=
    exists_real_lipschitz_bound_fourNodeWeightCoordinates_transitionCompact
      lam S hdelta henergy
  have hcoord (n : ℕ) :
      dist (fourNodeWeightCoordinates lam S (v (n + 1)))
          (fourNodeWeightCoordinates lam S
            (twoStepWeightReturn lam (v n))) ≤
        L * D * theta ^ n := by
    calc
      dist (fourNodeWeightCoordinates lam S (v (n + 1)))
          (fourNodeWeightCoordinates lam S
            (twoStepWeightReturn lam (v n))) ≤
        L * dist (v (n + 1)) (twoStepWeightReturn lam (v n)) :=
          hcoordLip _ (hv (n + 1)) _ (hGv n)
      _ ≤ L * (D * theta ^ n) :=
        mul_le_mul_of_nonneg_left (hpseudo n) hL
      _ = L * D * theta ^ n := by ring
  have hetaBound (n : ℕ) : |eta n| ≤ L * D * theta ^ n := by
    have h := hcoord n
    rw [fourNodeWeightCoordinates, Prod.dist_eq] at h
    have hfirst := (le_max_left
      (dist (fourNodeAlpha lam S (v (n + 1)))
        (fourNodeAlpha lam S (twoStepWeightReturn lam (v n))))
      (dist (fourNodeWeightDefect lam S (v (n + 1)))
        (fourNodeWeightDefect lam S (twoStepWeightReturn lam (v n))))).trans h
    simpa [eta, Real.dist_eq] using hfirst
  have hxiBound (n : ℕ) : |xi n| ≤ L * D * theta ^ n := by
    have h := hcoord n
    rw [fourNodeWeightCoordinates, Prod.dist_eq] at h
    have hsecond := (le_max_right
      (dist (fourNodeAlpha lam S (v (n + 1)))
        (fourNodeAlpha lam S (twoStepWeightReturn lam (v n))))
      (dist (fourNodeWeightDefect lam S (v (n + 1)))
        (fourNodeWeightDefect lam S (twoStepWeightReturn lam (v n))))).trans h
    simpa [xi, Real.dist_eq] using hsecond
  let Ctotal : ℝ := 2 * L * D + B + 1
  have hLD : 0 ≤ L * D := mul_nonneg hL hD
  have hCtotal : 0 < Ctotal := by
    dsimp [Ctotal]
    nlinarith
  have herr (n : ℕ) : |xi n| + |eta n| ≤ Ctotal * theta ^ n := by
    calc
      |xi n| + |eta n| ≤
          2 * (L * D * theta ^ n) := by
        linarith [hxiBound n, hetaBound n]
      _ = (2 * L * D) * theta ^ n := by ring
      _ ≤ Ctotal * theta ^ n := by
        apply mul_le_mul_of_nonneg_right
        · dsimp [Ctotal]
          linarith
        · exact pow_nonneg htheta0 n
  have hAwide (n : ℕ) : |A n| ≤ Ctotal := by
    have hBC : B ≤ Ctotal := by
      dsimp [Ctotal]
      nlinarith
    have hAn : |A n| ≤ B := by simpa [A] using hAbound n
    exact hAn.trans hBC
  apply orientation_under_geometric_perturbations
    hCtotal htheta0 htheta1
    (by simpa [alpha] using hbelow)
    (by simpa [alpha] using habove)
    hc
    (by simpa [M] using hMlim)
    halpha herr hAwide
    (by simpa [A] using hAsign)

end

end ProofProject
