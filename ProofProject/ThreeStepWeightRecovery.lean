module

public import ProofProject.ThreeStepFourSupportConvergence

@[expose] public section


/-!
# Recovering signed restart-three convergence from squared weights

Once one parity of the squared spectral weights converges, only finitely many
signed cluster points remain.  Same-parity asymptotic regularity selects one
of them, and the exact one-block formula then gives the other parity.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem threeStepOrbit_evenClusterSet_finite_of_weight_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ} {wStar : ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hw : Tendsto (fun n ↦ spectralWeight (y (2 * n))) atTop (nhds wStar)) :
    (sequentialClusterSet (fun n ↦ y (2 * n))).Finite := by
  apply Set.Finite.of_finite_image
    (f := signedSupportCode)
    (Set.toFinite (signedSupportCode ''
      sequentialClusterSet (fun n ↦ y (2 * n))))
  intro u hu v hv hcode
  obtain ⟨φ, hφ, huLim⟩ := hu
  obtain ⟨ψ, hψ, hvLim⟩ := hv
  have huLim' : Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u) := by
    simpa [Function.comp_def] using huLim
  have hvLim' : Tendsto (fun n ↦ y (2 * ψ n)) atTop (nhds v) := by
    simpa [Function.comp_def] using hvLim
  have hwu : Tendsto (fun n ↦ spectralWeight (y (2 * φ n))) atTop
      (nhds (spectralWeight u)) := by
    apply tendsto_pi_nhds.2
    intro i
    exact (tendsto_pi_nhds.1 huLim' i).pow 2
  have hwv : Tendsto (fun n ↦ spectralWeight (y (2 * ψ n))) atTop
      (nhds (spectralWeight v)) := by
    apply tendsto_pi_nhds.2
    intro i
    exact (tendsto_pi_nhds.1 hvLim' i).pow 2
  have huWeight : spectralWeight u = wStar :=
    tendsto_nhds_unique hwu (hw.comp hφ.tendsto_atTop)
  have hvWeight : spectralWeight v = wStar :=
    tendsto_nhds_unique hwv (hw.comp hψ.tendsto_atTop)
  exact eq_of_sq_eq_of_signedSupportCode_eq
    (huWeight.trans hvWeight.symm) hcode

theorem threeStepOrbit_even_tendsto_of_weight_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ} {wStar : ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hw : Tendsto (fun n ↦ spectralWeight (y (2 * n))) atTop (nhds wStar)) :
    ∃ u : ι → ℝ, Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) := by
  let z : ℕ → ι → ℝ := fun n ↦ y (2 * n)
  have hzunit : ∀ n, ∑ i, z n i ^ 2 = 1 := by
    intro n
    exact isThreeStepSpectralBlock_source_unit (hblock (2 * n))
  have hdiff : Tendsto (fun n ↦ z (n + 1) - z n) atTop (nhds 0) := by
    have ht := (threeStepOrbit_sameParity_difference_tendsto_zero hblock).comp
      ((strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop)
    simpa [z, Pi.sub_apply, Nat.mul_add, Nat.add_assoc,
      Function.comp_def] using ht
  have hstep : Tendsto (fun n ↦ dist (z (n + 1)) (z n)) atTop
      (nhds 0) := by
    have hn := (continuous_norm.tendsto 0).comp hdiff
    simpa [dist_eq_norm, Function.comp_def] using hn
  exact unitSequence_tendsto_of_finite_clusterSet hzunit hstep
    (threeStepOrbit_evenClusterSet_finite_of_weight_tendsto hblock hw)

theorem threeStepOrbit_even_odd_tendsto_of_weight_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ} {wStar : ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hw : Tendsto (fun n ↦ spectralWeight (y (2 * n))) atTop (nhds wStar)) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  obtain ⟨cEven, cOdd, H, hHpos, hcEven, -, hH, -, -⟩ :=
    threeStepOrbit_exists_limit_factors hblock
  obtain ⟨u, hu⟩ :=
    threeStepOrbit_even_tendsto_of_weight_tendsto hblock hw
  let v : ι → ℝ := fun i ↦
    -(threeStepLimitEval cEven (lam i) * u i) / Real.sqrt H
  have hv : Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
    apply tendsto_pi_nhds.2
    intro i
    have heval : Tendsto (fun n ↦ threeStepEval lam (y (2 * n)) (lam i))
        atTop (nhds (threeStepLimitEval cEven (lam i))) := by
      simpa [threeStepEval] using
        tendsto_threeStepLimitEval_of_coefficients hcEven (lam i)
    have henergy : Tendsto (fun n ↦ threeStepEnergy lam (y (2 * n)))
        atTop (nhds H) := by
      simpa [threeStepOrbitEnergy, Function.comp_def] using hH.comp
        ((strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop)
    have ht := (heval.mul (tendsto_pi_nhds.1 hu i)).neg.div
      ((Real.continuous_sqrt.tendsto H).comp henergy)
      (Real.sqrt_pos.2 hHpos).ne'
    apply ht.congr'
    filter_upwards [] with n
    symm
    simpa [v] using isThreeStepSpectralBlock_eq (hblock (2 * n)) i
  exact ⟨u, v, hu, hv⟩

end

end ProofProject
