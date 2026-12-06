module

public import ProofProject.TwoStepOmega

@[expose] public section


/-!
# Regularity of the restart-two block at nondegenerate states
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

def twoStepSignedMap (lam y : ι → ℝ) : ι → ℝ := fun i ↦
  twoMonicEval lam (spectralWeight y) (lam i) * y i /
    Real.sqrt (twoMonicEnergy lam (spectralWeight y))

theorem isTwoStepSpectralBlock_eq_signedMap {lam y z : ι → ℝ}
    (h : IsTwoStepSpectralBlock lam y z) :
    z = twoStepSignedMap lam y := by
  ext i
  exact h.2.2.2.2 i

theorem sum_sq_eq_one_of_tendsto {z : ℕ → ι → ℝ} {zStar : ι → ℝ}
    (hz : ∀ k, ∑ i, z k i ^ 2 = 1)
    (hconv : Tendsto z atTop (𝓝 zStar)) :
    ∑ i, zStar i ^ 2 = 1 := by
  have hsum : Tendsto (fun k ↦ ∑ i, z k i ^ 2) atTop
      (𝓝 (∑ i, zStar i ^ 2)) := by
    apply tendsto_finsetSum
    intro i _
    exact (tendsto_pi_nhds.1 hconv i).pow 2
  have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hsum' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop
      (𝓝 (∑ i, zStar i ^ 2)) := by simpa [hz] using hsum
  exact tendsto_nhds_unique hsum' hone

theorem twoMomentDet_ne_zero_of_not_atMostTwo {lam y : ι → ℝ}
    (hy : ∑ i, y i ^ 2 = 1)
    (hnot : ¬ HasAtMostTwoActiveSpectralValues lam y) :
    twoMomentDet lam (spectralWeight y) ≠ 0 := by
  intro hzero
  have hw : ∀ i, 0 ≤ spectralWeight y i := fun i ↦ sq_nonneg _
  have hsum : ∑ i, spectralWeight y i = 1 := by
    simpa [spectralWeight] using hy
  have hall := (twoMomentDet_eq_zero_iff hw hsum).1 hzero
  apply hnot
  let a := spectralMoment lam (spectralWeight y) 1
  refine ⟨a, a, ?_⟩
  intro i hi
  have hwi : spectralWeight y i ≠ 0 := by
    exact pow_ne_zero 2 hi
  exact Or.inl ((hall i).resolve_left hwi)

theorem twoMonicEnergy_pos_of_not_atMostTwo {lam y : ι → ℝ}
    (hy : ∑ i, y i ^ 2 = 1)
    (hnot : ¬ HasAtMostTwoActiveSpectralValues lam y) :
    0 < twoMonicEnergy lam (spectralWeight y) := by
  have hnonneg : 0 ≤ twoMonicEnergy lam (spectralWeight y) := by
    unfold twoMonicEnergy
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  by_contra hpos
  have hzero : twoMonicEnergy lam (spectralWeight y) = 0 :=
    le_antisymm (le_of_not_gt hpos) hnonneg
  have hterm (i : ι) :
      spectralWeight y i *
          twoMonicEval lam (spectralWeight y) (lam i) ^ 2 = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp hzero
        i (Finset.mem_univ i)
  have hexists : ∃ i, y i ≠ 0 := by
    by_contra hall
    push_neg at hall
    have : ∑ i, y i ^ 2 = 0 := by simp [hall]
    linarith
  obtain ⟨i₀, hi₀⟩ := hexists
  let a := lam i₀
  let b := -(a + twoMonicLinearCoeff lam (spectralWeight y))
  have hroot (i : ι) (hi : y i ≠ 0) :
      twoMonicEval lam (spectralWeight y) (lam i) = 0 := by
    have hwi : spectralWeight y i ≠ 0 := pow_ne_zero 2 hi
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm i)).resolve_left hwi)
  have hroot₀ := hroot i₀ hi₀
  apply hnot
  refine ⟨a, b, ?_⟩
  intro i hi
  have hri := hroot i hi
  have hfactor :
      (lam i - a) *
          (lam i + a + twoMonicLinearCoeff lam (spectralWeight y)) = 0 := by
    dsimp [a] at hroot₀ ⊢
    unfold twoMonicEval at hri hroot₀
    nlinarith
  rcases mul_eq_zero.mp hfactor with hai | hbi
  · exact Or.inl (sub_eq_zero.mp hai)
  · right
    dsimp [b, a]
    linarith

theorem tendsto_spectralMoment_spectralWeight
    {z : ℕ → ι → ℝ} {zStar : ι → ℝ}
    (hconv : Tendsto z atTop (𝓝 zStar)) (lam : ι → ℝ) (j : ℕ) :
    Tendsto (fun k ↦ spectralMoment lam (spectralWeight (z k)) j) atTop
      (𝓝 (spectralMoment lam (spectralWeight zStar) j)) := by
  unfold spectralMoment spectralWeight
  apply tendsto_finsetSum
  intro i _
  exact ((tendsto_pi_nhds.1 hconv i).pow 2).mul tendsto_const_nhds

theorem tendsto_twoMomentDet_spectralWeight
    {z : ℕ → ι → ℝ} {zStar : ι → ℝ}
    (hconv : Tendsto z atTop (𝓝 zStar)) (lam : ι → ℝ) :
    Tendsto (fun k ↦ twoMomentDet lam (spectralWeight (z k))) atTop
      (𝓝 (twoMomentDet lam (spectralWeight zStar))) := by
  unfold twoMomentDet
  exact ((tendsto_spectralMoment_spectralWeight hconv lam 0).mul
    (tendsto_spectralMoment_spectralWeight hconv lam 2)).sub
      ((tendsto_spectralMoment_spectralWeight hconv lam 1).pow 2)

theorem tendsto_twoMonicLinearCoeff_spectralWeight
    {z : ℕ → ι → ℝ} {zStar : ι → ℝ}
    (hconv : Tendsto z atTop (𝓝 zStar)) (lam : ι → ℝ)
    (hdet : twoMomentDet lam (spectralWeight zStar) ≠ 0) :
    Tendsto (fun k ↦ twoMonicLinearCoeff lam (spectralWeight (z k))) atTop
      (𝓝 (twoMonicLinearCoeff lam (spectralWeight zStar))) := by
  unfold twoMonicLinearCoeff
  exact (((tendsto_spectralMoment_spectralWeight hconv lam 1).mul
      (tendsto_spectralMoment_spectralWeight hconv lam 2)).sub
    ((tendsto_spectralMoment_spectralWeight hconv lam 0).mul
      (tendsto_spectralMoment_spectralWeight hconv lam 3))).div
        (tendsto_twoMomentDet_spectralWeight hconv lam) hdet

theorem tendsto_twoMonicConstantCoeff_spectralWeight
    {z : ℕ → ι → ℝ} {zStar : ι → ℝ}
    (hconv : Tendsto z atTop (𝓝 zStar)) (lam : ι → ℝ)
    (hdet : twoMomentDet lam (spectralWeight zStar) ≠ 0) :
    Tendsto (fun k ↦ twoMonicConstantCoeff lam (spectralWeight (z k))) atTop
      (𝓝 (twoMonicConstantCoeff lam (spectralWeight zStar))) := by
  unfold twoMonicConstantCoeff
  exact (((tendsto_spectralMoment_spectralWeight hconv lam 1).mul
      (tendsto_spectralMoment_spectralWeight hconv lam 3)).sub
    ((tendsto_spectralMoment_spectralWeight hconv lam 2).pow 2)).div
      (tendsto_twoMomentDet_spectralWeight hconv lam) hdet

theorem tendsto_twoMonicEval_spectralWeight
    {z : ℕ → ι → ℝ} {zStar : ι → ℝ}
    (hconv : Tendsto z atTop (𝓝 zStar)) (lam : ι → ℝ)
    (hdet : twoMomentDet lam (spectralWeight zStar) ≠ 0) (i : ι) :
    Tendsto (fun k ↦ twoMonicEval lam (spectralWeight (z k)) (lam i)) atTop
      (𝓝 (twoMonicEval lam (spectralWeight zStar) (lam i))) := by
  unfold twoMonicEval
  exact (tendsto_const_nhds.add
    ((tendsto_twoMonicLinearCoeff_spectralWeight hconv lam hdet).mul
      tendsto_const_nhds)).add
        (tendsto_twoMonicConstantCoeff_spectralWeight hconv lam hdet)

theorem tendsto_twoMonicEnergy_spectralWeight
    {z : ℕ → ι → ℝ} {zStar : ι → ℝ}
    (hconv : Tendsto z atTop (𝓝 zStar)) (lam : ι → ℝ)
    (hdet : twoMomentDet lam (spectralWeight zStar) ≠ 0) :
    Tendsto (fun k ↦ twoMonicEnergy lam (spectralWeight (z k))) atTop
      (𝓝 (twoMonicEnergy lam (spectralWeight zStar))) := by
  unfold twoMonicEnergy spectralWeight
  apply tendsto_finsetSum
  intro i _
  exact ((tendsto_pi_nhds.1 hconv i).pow 2).mul
    ((tendsto_twoMonicEval_spectralWeight hconv lam hdet i).pow 2)

theorem tendsto_twoStepSignedMap
    {z : ℕ → ι → ℝ} {zStar : ι → ℝ}
    (hconv : Tendsto z atTop (𝓝 zStar)) (lam : ι → ℝ)
    (hdet : twoMomentDet lam (spectralWeight zStar) ≠ 0)
    (henergy : 0 < twoMonicEnergy lam (spectralWeight zStar)) :
    Tendsto (fun k ↦ twoStepSignedMap lam (z k)) atTop
      (𝓝 (twoStepSignedMap lam zStar)) := by
  apply tendsto_pi_nhds.2
  intro i
  unfold twoStepSignedMap
  exact ((tendsto_twoMonicEval_spectralWeight hconv lam hdet i).mul
      (tendsto_pi_nhds.1 hconv i)).div
    ((Real.continuous_sqrt.tendsto _).comp
      (tendsto_twoMonicEnergy_spectralWeight hconv lam hdet))
    (Real.sqrt_pos.2 henergy).ne'

end

end ProofProject
