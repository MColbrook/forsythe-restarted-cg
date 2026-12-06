module

public import ProofProject.FourNodeNeutralExclusion

@[expose] public section


/-!
# Geometric decay of every external restart-two weight

After the neutral `-1` multiplier has been excluded, the finite-dimensional
external classification is exact: contractive modes are geometric and
expansive modes are eventually deleted.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem twoStepOrbit_external_weight_geometric
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {aE bE aO bO h : ℝ}
    (hq : ∀ t : ℝ, Tendsto
      (fun k ↦ twoBlockProduct lam (spectralWeight (y k))
        (spectralWeight (y (k + 1))) t)
      atTop (nhds (twoStepLimitEval aE bE t * twoStepLimitEval aO bO t)))
    (haE : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds aE))
    (hbE : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds bE))
    (haO : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds aO))
    (hbO : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds bO))
    (hh : 0 < h)
    (hH : Tendsto (twoStepOrbitEnergy lam y) atTop (nhds h))
    (hprod : ∀ j ∈ S,
      twoStepLimitEval aE bE (lam j) * twoStepLimitEval aO bO (lam j) = h)
    (hcomplete : ∀ i,
      twoStepLimitEval aE bE (lam i) * twoStepLimitEval aO bO (lam i) = h →
        i ∈ S)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ι → ℝ}
    (hu : Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u))
    (huSupport : activeIndices u = S)
    (i : ι) (hi : i ∉ S) :
    ∃ (theta C : ℝ) (N : ℕ),
      0 < theta ∧ theta < 1 ∧ 0 ≤ C ∧
        ∀ j : ℕ,
          spectralWeight (y (2 * (N + j))) i ≤ C * theta ^ j := by
  let Q := twoStepLimitEval aE bE (lam i) * twoStepLimitEval aO bO (lam i)
  let w : ℕ → ℝ := fun n ↦ spectralWeight (y (2 * n)) i
  let r : ℕ → ℝ := fun n ↦
    twoBlockProduct lam (spectralWeight (y (2 * n)))
        (spectralWeight (y (2 * n + 1))) (lam i) ^ 2 /
      (twoStepOrbitEnergy lam y (2 * n) * twoStepOrbitEnergy lam y (2 * n + 1))
  let rho := Q ^ 2 / (h * h)
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; exact sq_nonneg _
  have hrec (n : ℕ) : w (n + 1) = r n * w n := by
    have hr := twoStepOrbit_weight_twoBlock_recurrence hblock (2 * n) i
    dsimp only [w, r]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega]
    exact hr
  have hHe : Tendsto (fun n ↦ twoStepOrbitEnergy lam y (2 * n)) atTop (nhds h) :=
    hH.comp ((strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop)
  have hHo : Tendsto (fun n ↦ twoStepOrbitEnergy lam y (2 * n + 1)) atTop (nhds h) := by
    let psi : ℕ → ℕ := fun n ↦ 2 * n + 1
    have hpsi : StrictMono psi :=
      (strictMono_id.const_mul (by omega : 0 < 2)).add_const 1
    exact hH.comp hpsi.tendsto_atTop
  have hqEven : Tendsto
      (fun n ↦ twoBlockProduct lam (spectralWeight (y (2 * n)))
        (spectralWeight (y (2 * n + 1))) (lam i)) atTop (nhds Q) := by
    change Tendsto
      (fun n ↦ twoBlockProduct lam (spectralWeight (y (2 * n)))
        (spectralWeight (y (2 * n + 1))) (lam i)) atTop
      (nhds (twoStepLimitEval aE bE (lam i) * twoStepLimitEval aO bO (lam i)))
    simpa [Function.comp_def] using (hq (lam i)).comp
      ((strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop)
  have hr : Tendsto r atTop (nhds rho) := by
    have ht := (hqEven.pow 2).div (hHe.mul hHo) (mul_ne_zero hh.ne' hh.ne')
    change Tendsto
      (fun n ↦
        twoBlockProduct lam (spectralWeight (y (2 * n)))
            (spectralWeight (y (2 * n + 1))) (lam i) ^ 2 /
          (twoStepOrbitEnergy lam y (2 * n) * twoStepOrbitEnergy lam y (2 * n + 1)))
      atTop (nhds (Q ^ 2 / (h * h))) at ht
    exact ht
  have hQne : Q ≠ h := by
    intro heq
    exact hi (hcomplete i (by simpa [Q] using heq))
  have hiNonres : lam i ∉ twoStepResonantValues lam aE bE aO bO h := by
    intro hmem
    rw [twoStepResonantValues, Finset.mem_image] at hmem
    obtain ⟨j, hj, hji⟩ := hmem
    have hjprod := (Finset.mem_filter.mp hj).2
    have : Q = h := by simpa [Q, hji] using hjprod
    exact hQne this
  have hwzero : Tendsto w atTop (nhds 0) := by
    simpa [w] using
      (twoStepOrbit_nonresonant_weight_tendsto_zero_by_parity
        hblock hq hH i hiNonres).1
  have hrhoNonneg : 0 ≤ rho := by
    dsimp [rho]
    positivity
  rcases lt_trichotomy rho 1 with hrhoLt | hrhoEq | hrhoGt
  · let theta := (rho + 1) / 2
    have hthetaPos : 0 < theta := by dsimp [theta]; linarith
    have hrhoTheta : rho < theta := by dsimp [theta]; linarith
    have hthetaOne : theta < 1 := by dsimp [theta]; linarith
    have hlate : ∀ᶠ n in atTop, r n ≤ theta :=
      (hr.eventually (eventually_lt_nhds hrhoTheta)).mono fun _ hn ↦ hn.le
    obtain ⟨N, hbound⟩ := geometric_bound_of_eventually_multiplicative_ratio
      hw hrec hthetaPos.le hthetaOne hlate
    exact ⟨theta, w N, N, hthetaPos, hthetaOne, hw N, hbound⟩
  · have hQsq : Q ^ 2 = h ^ 2 := by
      dsimp [rho] at hrhoEq
      have hhh : h * h ≠ 0 := mul_ne_zero hh.ne' hh.ne'
      have hsquare := (div_eq_one_iff_eq hhh).mp hrhoEq
      simpa [pow_two] using hsquare
    have hQneg : Q = -h := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hQsq with heq | heq
      · exact False.elim (hQne heq)
      · exact heq
    obtain ⟨K, hK⟩ := twoStepOrbit_neutral_external_eventually_zero
      hlam hS hblock hq haE hbE haO hbO hh hH hprod hφ hu huSupport i
      (by simpa [Q] using hQneg)
    refine ⟨1 / 2, 0, K, by norm_num, by norm_num, le_rfl, fun j ↦ ?_⟩
    have hz : y (2 * (K + j)) i = 0 := hK _ (by omega)
    simp [spectralWeight, hz]
  · obtain ⟨N, hN⟩ := eventually_zero_of_multiplier_limit_gt_one
      hw hrec hr hwzero hrhoGt
    refine ⟨1 / 2, 0, N, by norm_num, by norm_num, le_rfl, fun j ↦ ?_⟩
    change w (N + j) ≤ _
    rw [hN (N + j) (by omega)]
    simp

end

end ProofProject
