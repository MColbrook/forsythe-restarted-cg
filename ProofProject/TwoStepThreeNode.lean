module

public import ProofProject.FiniteMomentRigidity

@[expose] public section


/-!
# Rigidity of three-node omega limits for restart two
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate support of a signed spectral state. -/
def activeIndices (y : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ y i ≠ 0

@[simp]
theorem mem_activeIndices {y : ι → ℝ} {i : ι} :
    i ∈ activeIndices y ↔ y i ≠ 0 := by
  simp [activeIndices]

theorem spectralWeight_eq_zero_of_not_mem_activeIndices {y : ι → ℝ} {i : ι}
    (hi : i ∉ activeIndices y) : spectralWeight y i = 0 := by
  simp only [mem_activeIndices, not_not] at hi
  simp [spectralWeight, hi]

/-- The fixed even limiting quadratic and limiting energy determine the
squared weights of a three-node even omega point once its support is fixed. -/
theorem twoStepOrbit_evenCluster_three_support_weight_rigid
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {aE bE h : ℝ}
    (haE : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n))))
      atTop (𝓝 aE))
    (hbE : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n))))
      atTop (𝓝 bE))
    (hH : Tendsto (twoStepOrbitEnergy lam y) atTop (𝓝 h))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {u v : ι → ℝ}
    (hu : Tendsto (fun n ↦ y (2 * φ n)) atTop (𝓝 u))
    (hv : Tendsto (fun n ↦ y (2 * ψ n)) atTop (𝓝 v))
    (hsupp : activeIndices u = activeIndices v)
    (hcard : (activeIndices u).card = 3) :
    spectralWeight u = spectralWeight v := by
  let φe : ℕ → ℕ := fun n ↦ 2 * φ n
  let ψe : ℕ → ℕ := fun n ↦ 2 * ψ n
  have hφe : StrictMono φe := hφ.const_mul (by omega)
  have hψe : StrictMono ψe := hψ.const_mul (by omega)
  have huunit : ∑ i, u i ^ 2 = 1 :=
    sum_sq_eq_one_of_tendsto (fun n ↦ (hblock (φe n)).1) hu
  have hvunit : ∑ i, v i ^ 2 = 1 :=
    sum_sq_eq_one_of_tendsto (fun n ↦ (hblock (ψe n)).1) hv
  have hunot : ¬ HasAtMostTwoActiveSpectralValues lam u :=
    twoStepOrbit_cluster_not_atMostTwo hblock hφe hu
  have hvnot : ¬ HasAtMostTwoActiveSpectralValues lam v :=
    twoStepOrbit_cluster_not_atMostTwo hblock hψe hv
  have hudet : twoMomentDet lam (spectralWeight u) ≠ 0 :=
    twoMomentDet_ne_zero_of_not_atMostTwo huunit hunot
  have hvdet : twoMomentDet lam (spectralWeight v) ≠ 0 :=
    twoMomentDet_ne_zero_of_not_atMostTwo hvunit hvnot
  have hua : twoMonicLinearCoeff lam (spectralWeight u) = aE := by
    exact tendsto_nhds_unique
      (tendsto_twoMonicLinearCoeff_spectralWeight hu lam hudet)
      (haE.comp hφ.tendsto_atTop)
  have hub : twoMonicConstantCoeff lam (spectralWeight u) = bE := by
    exact tendsto_nhds_unique
      (tendsto_twoMonicConstantCoeff_spectralWeight hu lam hudet)
      (hbE.comp hφ.tendsto_atTop)
  have hva : twoMonicLinearCoeff lam (spectralWeight v) = aE := by
    exact tendsto_nhds_unique
      (tendsto_twoMonicLinearCoeff_spectralWeight hv lam hvdet)
      (haE.comp hψ.tendsto_atTop)
  have hvb : twoMonicConstantCoeff lam (spectralWeight v) = bE := by
    exact tendsto_nhds_unique
      (tendsto_twoMonicConstantCoeff_spectralWeight hv lam hvdet)
      (hbE.comp hψ.tendsto_atTop)
  have huH : twoMonicEnergy lam (spectralWeight u) = h := by
    exact tendsto_nhds_unique
      (tendsto_twoMonicEnergy_spectralWeight hu lam hudet)
      (hH.comp hφe.tendsto_atTop)
  have hvH : twoMonicEnergy lam (spectralWeight v) = h := by
    exact tendsto_nhds_unique
      (tendsto_twoMonicEnergy_spectralWeight hv lam hvdet)
      (hH.comp hψe.tendsto_atTop)
  have hPeval_u (t : ℝ) :
      twoMonicEval lam (spectralWeight u) t = twoStepLimitEval aE bE t := by
    simp only [twoMonicEval, twoStepLimitEval, hua, hub]
  have hPeval_v (t : ℝ) :
      twoMonicEval lam (spectralWeight v) t = twoStepLimitEval aE bE t := by
    simp only [twoMonicEval, twoStepLimitEval, hva, hvb]
  have huorth0 :
      ∑ i, spectralWeight u i * twoStepLimitEval aE bE (lam i) = 0 := by
    simpa only [← hPeval_u] using
      (twoMonic_orthogonal_zero (lam := lam) (w := spectralWeight u) hudet)
  have huorth1 :
      ∑ i, spectralWeight u i * twoStepLimitEval aE bE (lam i) * lam i = 0 := by
    simpa only [← hPeval_u] using
      (twoMonic_orthogonal_one (lam := lam) (w := spectralWeight u) hudet)
  have hvorth0 :
      ∑ i, spectralWeight v i * twoStepLimitEval aE bE (lam i) = 0 := by
    simpa only [← hPeval_v] using
      (twoMonic_orthogonal_zero (lam := lam) (w := spectralWeight v) hvdet)
  have hvorth1 :
      ∑ i, spectralWeight v i * twoStepLimitEval aE bE (lam i) * lam i = 0 := by
    simpa only [← hPeval_v] using
      (twoMonic_orthogonal_one (lam := lam) (w := spectralWeight v) hvdet)
  have huenergy :
      ∑ i, spectralWeight u i * twoStepLimitEval aE bE (lam i) ^ 2 = h := by
    calc
      ∑ i, spectralWeight u i * twoStepLimitEval aE bE (lam i) ^ 2 =
          ∑ i, spectralWeight u i *
            twoMonicEval lam (spectralWeight u) (lam i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hPeval_u]
      _ = twoMonicEnergy lam (spectralWeight u) := rfl
      _ = h := huH
  have hvenergy :
      ∑ i, spectralWeight v i * twoStepLimitEval aE bE (lam i) ^ 2 = h := by
    calc
      ∑ i, spectralWeight v i * twoStepLimitEval aE bE (lam i) ^ 2 =
          ∑ i, spectralWeight v i *
            twoMonicEval lam (spectralWeight v) (lam i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hPeval_v]
      _ = twoMonicEnergy lam (spectralWeight v) := rfl
      _ = h := hvH
  obtain ⟨_, hucycle⟩ := twoStepOrbit_cluster_is_twoCycle hblock hφe hu
  have hnonzero : ∀ i ∈ activeIndices u,
      twoStepLimitEval aE bE (lam i) ≠ 0 := by
    intro i hi hzero
    have hui : u i ≠ 0 := mem_activeIndices.mp hi
    have huzi : twoStepSignedMap lam u i = 0 := by
      unfold twoStepSignedMap
      rw [hPeval_u, hzero, zero_mul, zero_div]
    have hback := congrFun hucycle i
    change twoStepSignedMap lam (twoStepSignedMap lam u) i = u i at hback
    have hbackzero : twoStepSignedMap lam (twoStepSignedMap lam u) i = 0 := by
      apply (show ∀ {z : ι → ℝ}, z i = 0 → twoStepSignedMap lam z i = 0 by
        intro z hz
        simp [twoStepSignedMap, hz])
      exact huzi
    rw [hbackzero] at hback
    exact hui hback.symm
  apply three_point_weight_rigidity hlam hcard
    (fun i hi ↦ spectralWeight_eq_zero_of_not_mem_activeIndices hi)
    (fun i hi ↦ by
      apply spectralWeight_eq_zero_of_not_mem_activeIndices
      simpa [hsupp] using hi)
    aE bE h huorth0 huorth1 hvorth0 hvorth1 huenergy hvenergy hnonzero

end

end ProofProject
