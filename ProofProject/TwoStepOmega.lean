module

public import ProofProject.TwoStepOrbitBasics

@[expose] public section


/-!
# Nondegeneracy of restart-two omega-limit points

The only compactness fact needed later is paired with a variational argument:
no convergent subsequence of a nonterminating orbit can lose all but two
distinct active spectral values.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

def signedUnitCube (ι : Type*) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Icc (-1) 1)

theorem isCompact_signedUnitCube : IsCompact (signedUnitCube ι) := by
  exact isCompact_univ_pi (fun _ ↦ isCompact_Icc)

theorem sum_sq_one_mem_signedUnitCube {z : ι → ℝ}
    (hz : ∑ i, z i ^ 2 = 1) : z ∈ signedUnitCube ι := by
  intro i _
  have hi : z i ^ 2 ≤ 1 := by
    calc
      z i ^ 2 ≤ ∑ j, z j ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)
      _ = 1 := hz
  constructor <;> nlinarith [sq_nonneg (z i - 1), sq_nonneg (z i + 1)]

theorem unitSequence_has_convergent_subsequence {z : ℕ → ι → ℝ}
    (hz : ∀ k, ∑ i, z k i ^ 2 = 1) :
    ∃ zStar : ι → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ z (φ k)) atTop (𝓝 zStar) := by
  obtain ⟨zStar, -, φ, hφ, hconv⟩ :=
    (isCompact_signedUnitCube (ι := ι)).tendsto_subseq
      (fun k ↦ sum_sq_one_mem_signedUnitCube (hz k))
  exact ⟨zStar, φ, hφ, by simpa [Function.comp_def] using hconv⟩

def HasAtMostTwoActiveSpectralValues
    (lam y : ι → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ i, y i ≠ 0 → lam i = a ∨ lam i = b

theorem twoStepOrbit_cluster_not_atMostTwo_of_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {yStar : ι → ℝ}
    (hyStar : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 yStar)) :
    ¬ HasAtMostTwoActiveSpectralValues lam yStar := by
  rintro ⟨a, b, hab⟩
  obtain ⟨H, hHpos, hHtend⟩ := twoStepOrbit_exists_energy_limit hblock
  let competitor : (ι → ℝ) → ℝ := fun z ↦
    ∑ i, spectralWeight z i * ((lam i - a) * (lam i - b)) ^ 2
  have hbound (k : ℕ) :
      twoStepOrbitEnergy lam y (φ k) ≤ competitor (y (φ k)) := by
    have hk := hblock (φ k)
    have hk' := hk
    dsimp [IsTwoStepSpectralBlock] at hk'
    have hmin := twoMonicEnergy_le_monicQuadraticEnergy
      (lam := lam) (w := spectralWeight (y (φ k)))
      (fun i ↦ sq_nonneg _) hk'.2.1 (-(a + b)) (a * b)
    refine hmin.trans_eq ?_
    dsimp [competitor]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcompetitorStar : competitor yStar = 0 := by
    dsimp [competitor]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : yStar i = 0
    · simp [spectralWeight, hi]
    · rcases hab i hi with hai | hbi
      · simp [hai]
      · simp [hbi]
  have hcompetitorTend :
      Tendsto (fun k ↦ competitor (y (φ k))) atTop (𝓝 0) := by
    have hcoord (i : ι) :
        Tendsto (fun k ↦ y (φ k) i) atTop (𝓝 (yStar i)) :=
      (continuous_apply i).tendsto yStar |>.comp hyStar
    have hsum : Tendsto (fun k ↦ competitor (y (φ k))) atTop
        (𝓝 (competitor yStar)) := by
      dsimp [competitor]
      apply tendsto_finsetSum
      intro i _
      exact (hcoord i).pow 2 |>.mul tendsto_const_nhds
    simpa [hcompetitorStar] using hsum
  have henergyTend :
      Tendsto (fun k ↦ twoStepOrbitEnergy lam y (φ k)) atTop (𝓝 H) :=
    hHtend.comp hφ
  have hHnonpos : H ≤ 0 :=
    le_of_tendsto_of_tendsto' henergyTend hcompetitorTend hbound
  exact (not_lt_of_ge hHnonpos) hHpos

theorem twoStepOrbit_cluster_not_atMostTwo
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {yStar : ι → ℝ}
    (hyStar : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 yStar)) :
    ¬ HasAtMostTwoActiveSpectralValues lam yStar :=
  twoStepOrbit_cluster_not_atMostTwo_of_tendsto hblock hφ.tendsto_atTop hyStar

end

end ProofProject
