module

public import ProofProject.ThreeStepContinuity
public import ProofProject.ThreeStepLimitChord
public import ProofProject.ThreeStepOmega

@[expose] public section


/-!
# Two-cycle equation at restart-three omega limits

This is the cubic analogue of `TwoStepOmegaCycle`.  It packages the only
continuity argument needed to pass a one-block restart-three update to a
cluster point.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

def threeStepSignedMap (lam y : ι → ℝ) : ι → ℝ := fun i ↦
  -(threeStepEval lam y (lam i) * y i) /
    Real.sqrt (threeStepEnergy lam y)

theorem isThreeStepSpectralBlock_eq_signedMap {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) :
    z = threeStepSignedMap lam y := by
  ext i
  exact isThreeStepSpectralBlock_eq h i

theorem tendsto_threeStepSignedMap
    {z : ℕ → ι → ℝ} {zStar : ι → ℝ}
    (hz : Tendsto z atTop (nhds zStar)) (lam : ι → ℝ)
    (hdet : (finiteMomentGram 3 lam (spectralWeight zStar)).det ≠ 0)
    (henergy : 0 < threeStepEnergy lam zStar) :
    Tendsto (fun k ↦ threeStepSignedMap lam (z k)) atTop
      (nhds (threeStepSignedMap lam zStar)) := by
  apply tendsto_pi_nhds.2
  intro i
  unfold threeStepSignedMap
  exact (((continuousAt_threeStepEval lam hdet (lam i)).tendsto.comp hz).mul
      (tendsto_pi_nhds.1 hz i)).neg.div
    ((Real.continuous_sqrt.tendsto _).comp
      (tendsto_threeStepEnergy hz lam hdet))
    (Real.sqrt_pos.2 henergy).ne'

theorem threeStepOrbit_cluster_is_twoCycle
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {yStar : ι → ℝ}
    (hyStar : Tendsto (fun k ↦ y (φ k)) atTop (nhds yStar)) :
    let zStar := threeStepSignedMap lam yStar
    Tendsto (fun k ↦ y (φ k + 1)) atTop (nhds zStar) ∧
      threeStepSignedMap lam zStar = yStar := by
  obtain ⟨H, hHpos, hHtend⟩ :=
    threeStepOrbit_exists_energy_limit hblock
  have hynot := threeStepOrbit_cluster_not_atMostThree hblock hφ hyStar
  have hyunit : ∑ i, yStar i ^ 2 = 1 := by
    apply sum_sq_eq_one_of_tendsto (z := fun k ↦ y (φ k))
    · intro k
      exact isThreeStepSpectralBlock_source_unit (hblock (φ k))
    · exact hyStar
  have hydet := finiteMomentGram_three_det_ne_zero_of_not_atMostThree
    hyunit hynot
  have hyenergyEq : threeStepEnergy lam yStar = H :=
    tendsto_nhds_unique (tendsto_threeStepEnergy hyStar lam hydet)
      (hHtend.comp hφ.tendsto_atTop)
  have hyenergy : 0 < threeStepEnergy lam yStar := by
    simpa [hyenergyEq] using hHpos
  let zStar := threeStepSignedMap lam yStar
  have hzlim : Tendsto (fun k ↦ y (φ k + 1)) atTop (nhds zStar) := by
    have hm := tendsto_threeStepSignedMap hyStar lam hydet hyenergy
    apply hm.congr'
    filter_upwards [] with k
    symm
    exact isThreeStepSpectralBlock_eq_signedMap (hblock (φ k))
  have hφone : StrictMono (fun k ↦ φ k + 1) :=
    (strictMono_id.add_const 1).comp hφ
  have hznot : ¬ HasAtMostThreeActiveSpectralValues lam zStar :=
    threeStepOrbit_cluster_not_atMostThree hblock hφone hzlim
  have hzunit : ∑ i, zStar i ^ 2 = 1 := by
    apply sum_sq_eq_one_of_tendsto (z := fun k ↦ y (φ k + 1))
    · intro k
      exact isThreeStepSpectralBlock_unit (hblock (φ k))
    · exact hzlim
  have hzdet := finiteMomentGram_three_det_ne_zero_of_not_atMostThree
    hzunit hznot
  have hzenergyEq : threeStepEnergy lam zStar = H := by
    exact tendsto_nhds_unique (tendsto_threeStepEnergy hzlim lam hzdet)
      (hHtend.comp hφone.tendsto_atTop)
  have hzenergy : 0 < threeStepEnergy lam zStar := by
    simpa [hzenergyEq] using hHpos
  have htwoMap : Tendsto
      (fun k ↦ threeStepSignedMap lam (y (φ k + 1))) atTop
      (nhds (threeStepSignedMap lam zStar)) :=
    tendsto_threeStepSignedMap hzlim lam hzdet hzenergy
  have htwoActual : Tendsto (fun k ↦ y (φ k + 2)) atTop
      (nhds (threeStepSignedMap lam zStar)) := by
    apply htwoMap.congr'
    filter_upwards [] with k
    have heq := isThreeStepSpectralBlock_eq_signedMap (hblock (φ k + 1))
    simpa [Nat.add_assoc] using heq.symm
  have hdiff :=
    (threeStepOrbit_sameParity_difference_tendsto_zero hblock).comp
      hφ.tendsto_atTop
  have htwoStar : Tendsto (fun k ↦ y (φ k + 2)) atTop
      (nhds yStar) := by
    have hadd := hdiff.add hyStar
    convert hadd using 1 <;> simp [Pi.sub_apply, sub_add_cancel]
  refine ⟨hzlim, ?_⟩
  exact tendsto_nhds_unique htwoActual htwoStar

end

end ProofProject
