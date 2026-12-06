module

public import ProofProject.SixNodeFactorReflection
public import ProofProject.SixNodeCompletionClusterFixedPairRegularity

@[expose] public section


/-! # Reflection of regular fixed-pair cluster data, including support loss -/

namespace ProofProject

noncomputable section

open Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 4000000

theorem threeStepUnnormalizedNextWeight_sixNodeReflect
    {lam w : Fin 6 → ℝ} (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    threeStepUnnormalizedNextWeight (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w) =
      sixNodeReverseWeight (threeStepUnnormalizedNextWeight lam w) := by
  funext i
  unfold threeStepUnnormalizedNextWeight
  simp_rw [threeStepWeightPolynomial_eval]
  rw [threeStepWeightEval_sixNodeReflect hdet]
  simp [sixNodeReverseWeight, sixNodeReflectSpectrum]

def SixNodeCompletionClusterFixedPairData.reflect
    {lam w : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    (cluster : SixNodeCompletionClusterFixedPairData lam w P Q H)
    (hlam : Function.Injective lam) (hH : 0 < H) :
    SixNodeCompletionClusterFixedPairData (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w)
      (-(P.comp (-X))) (-(Q.comp (-X))) H where
  lowerRoot := -cluster.upperRoot
  upperRoot := -cluster.lowerRoot
  lowerRoot_mem := by
    change -lam 4 ≤ -cluster.upperRoot ∧ -cluster.upperRoot ≤ -lam 3
    exact ⟨neg_le_neg cluster.upperRoot_mem.2, neg_le_neg cluster.upperRoot_mem.1⟩
  upperRoot_mem := by
    change -lam 2 ≤ -cluster.lowerRoot ∧ -cluster.lowerRoot ≤ -lam 1
    exact ⟨neg_le_neg cluster.lowerRoot_mem.2, neg_le_neg cluster.lowerRoot_mem.1⟩
  zero_iff := by
    intro i
    change w i.rev = 0 ↔ -lam i.rev = -cluster.upperRoot ∨ -lam i.rev = -cluster.lowerRoot
    rw [cluster.zero_iff i.rev]
    simp only [neg_inj]
    exact or_comm
  weight_nonneg i := cluster.weight_nonneg i.rev
  weight_sum := (sixNode_sum_reverse _).trans cluster.weight_sum
  det_ne := by
    rw [finiteMomentGram_three_sixNodeReflect_det]
    exact cluster.det_ne
  cubic_eq := by
    rw [sixNodeCanonicalCubic_sixNodeReflect cluster.det_ne, cluster.cubic_eq]
  energy_eq := by
    rw [threeStepWeightEnergy_sixNodeReflect cluster.det_ne, cluster.energy_eq]
  raw_det_ne := by
    rw [threeStepUnnormalizedNextWeight_sixNodeReflect cluster.det_ne,
      finiteMomentGram_three_sixNodeReflect_det]
    exact cluster.raw_det_ne
  next_det_ne := by
    rw [threeStepWeightMap_sixNodeReflect cluster.det_ne,
      finiteMomentGram_three_sixNodeReflect_det]
    exact cluster.next_det_ne
  next_cubic_eq := by
    rw [threeStepWeightMap_sixNodeReflect cluster.det_ne,
      sixNodeCanonicalCubic_sixNodeReflect cluster.next_det_ne, cluster.next_cubic_eq]
  next_energy_pos := by
    rw [threeStepWeightMap_sixNodeReflect cluster.det_ne,
      threeStepWeightEnergy_sixNodeReflect cluster.next_det_ne]
    exact cluster.next_energy_pos
  recovered_eq := by
    rw [sixNodeExplicitRecoveredQuadratic_sixNodeReflect hlam cluster.det_ne
      (by rw [cluster.energy_eq]; exact hH.ne'), cluster.recovered_eq]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, Polynomial.C_neg]
    ring
  fixedSheet := by
    rw [threeStepWeightMap_sixNodeReflect cluster.det_ne,
      sixNodeCanonicalCubic_sixNodeReflect cluster.det_ne,
      sixNodeCanonicalCubic_sixNodeReflect cluster.next_det_ne,
      threeStepWeightEnergy_sixNodeReflect cluster.det_ne, sixNodeNodalPolynomial_reflect]
    have h := congrArg (fun f : ℝ[X] ↦ f.comp (-X)) cluster.fixedSheet
    simpa only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.C_comp,
      neg_mul_neg] using h

theorem polynomial_neg_comp_neg_X_ne {P Q : ℝ[X]} (h : P ≠ Q) :
    -(P.comp (-X)) ≠ -(Q.comp (-X)) := by
  intro heq
  have hc := congrArg (fun f : ℝ[X] ↦ f.comp (-X)) (neg_injective heq)
  exact h (by simpa only [Polynomial.comp_neg_X_comp_neg_X] using hc)

end

end ProofProject
