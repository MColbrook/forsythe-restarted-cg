module

public import ProofProject.TwoStepThreeConvergence

@[expose] public section


/-!
# Recovering signed convergence from squared-weight convergence
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem twoStepOrbit_evenClusterSet_finite_of_weight_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ} {wStar : ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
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
    exact ((tendsto_pi_nhds.1 huLim' i).pow 2)
  have hwv : Tendsto (fun n ↦ spectralWeight (y (2 * ψ n))) atTop
      (nhds (spectralWeight v)) := by
    apply tendsto_pi_nhds.2
    intro i
    exact ((tendsto_pi_nhds.1 hvLim' i).pow 2)
  have huWeight : spectralWeight u = wStar :=
    tendsto_nhds_unique hwu (hw.comp hφ.tendsto_atTop)
  have hvWeight : spectralWeight v = wStar :=
    tendsto_nhds_unique hwv (hw.comp hψ.tendsto_atTop)
  exact eq_of_sq_eq_of_signedSupportCode_eq
    (huWeight.trans hvWeight.symm) hcode

theorem twoStepOrbit_even_tendsto_of_weight_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ} {wStar : ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (hw : Tendsto (fun n ↦ spectralWeight (y (2 * n))) atTop (nhds wStar)) :
    ∃ u : ι → ℝ, Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) := by
  let z : ℕ → ι → ℝ := fun n ↦ y (2 * n)
  have hzunit : ∀ n, ∑ i, z n i ^ 2 = 1 := fun n ↦ (hblock (2 * n)).1
  have hdiffsq : Tendsto
      (fun n ↦ ∑ i, (z (n + 1) i - z n i) ^ 2) atTop (nhds 0) := by
    have ht := (twoStepOrbit_sameParity_sqDistance_tendsto_zero hblock).comp
      ((strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop)
    simpa [z, Function.comp_def, Nat.mul_add, Nat.add_assoc] using ht
  have hdiff : Tendsto (fun n ↦ z (n + 1) - z n) atTop (nhds 0) := by
    apply tendsto_zero_of_sum_sq_tendsto_zero
    simpa [Pi.sub_apply] using hdiffsq
  have hstep : Tendsto (fun n ↦ dist (z (n + 1)) (z n)) atTop (nhds 0) := by
    have hn := (continuous_norm.tendsto 0).comp hdiff
    simpa [dist_eq_norm, Function.comp_def] using hn
  exact unitSequence_tendsto_of_finite_clusterSet hzunit hstep
    (twoStepOrbit_evenClusterSet_finite_of_weight_tendsto hblock hw)

theorem twoStepOrbit_even_odd_tendsto_of_weight_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ} {wStar : ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (hw : Tendsto (fun n ↦ spectralWeight (y (2 * n))) atTop (nhds wStar)) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  obtain ⟨u, hu⟩ := twoStepOrbit_even_tendsto_of_weight_tendsto hblock hw
  let φe : ℕ → ℕ := fun n ↦ 2 * n
  have hφe : StrictMono φe := strictMono_id.const_mul (by omega)
  have huunit : ∑ i, u i ^ 2 = 1 :=
    sum_sq_eq_one_of_tendsto (fun n ↦ (hblock (φe n)).1) hu
  have hunot : ¬ HasAtMostTwoActiveSpectralValues lam u :=
    twoStepOrbit_cluster_not_atMostTwo hblock hφe hu
  have hudet : twoMomentDet lam (spectralWeight u) ≠ 0 :=
    twoMomentDet_ne_zero_of_not_atMostTwo huunit hunot
  have huenergy : 0 < twoMonicEnergy lam (spectralWeight u) :=
    twoMonicEnergy_pos_of_not_atMostTwo huunit hunot
  let v := twoStepSignedMap lam u
  have hv : Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
    have hm := tendsto_twoStepSignedMap hu lam hudet huenergy
    apply hm.congr'
    filter_upwards [] with n
    symm
    simpa [v] using isTwoStepSpectralBlock_eq_signedMap (hblock (2 * n))
  exact ⟨u, v, hu, hv⟩

end

end ProofProject
