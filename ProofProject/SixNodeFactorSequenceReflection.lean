module

public import ProofProject.SixNodeFactorReflection
public import ProofProject.SixNodeFaceCoefficientRawBound

@[expose] public section


/-! # Exact reflection of the four-phase factor data and raw bounds -/

namespace ProofProject

noncomputable section

open Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 5000000

theorem sixNodeCanonicalWeightOrbit_reflect
    {lam w : Fin 6 → ℝ} (n : ℕ)
    (hdet : ∀ k < n, (finiteMomentGram 3 lam (sixNodeCanonicalWeightOrbit lam w k)).det ≠ 0) :
    sixNodeCanonicalWeightOrbit (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w) n =
      sixNodeReverseWeight (sixNodeCanonicalWeightOrbit lam w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sixNodeCanonicalWeightOrbit_succ, ih (fun k hk ↦ hdet k (by omega)),
      threeStepWeightMap_sixNodeReflect (hdet n (by omega))]
    rfl

namespace SixNodeCanonicalThreeStepData

theorem reflected_orbit {lam w : Fin 6 → ℝ} (data : SixNodeCanonicalThreeStepData lam w)
    (hlam : Function.Injective lam) (n : ℕ) (hn : n < 4) :
    sixNodeCanonicalWeightOrbit (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w) n =
      sixNodeReverseWeight (sixNodeCanonicalWeightOrbit lam w n) := by
  apply sixNodeCanonicalWeightOrbit_reflect
  intro k hk
  exact sixNode_finiteMomentGram_three_det_ne_zero hlam
    (data.weight_positive ⟨k, by omega⟩)

def reflect {lam w : Fin 6 → ℝ} (data : SixNodeCanonicalThreeStepData lam w)
    (hlam : Function.Injective lam) :
    SixNodeCanonicalThreeStepData (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w) where
  phase0 := data.phase0.reflect
  phase1 := data.phase1.reflect
  phase2 := data.phase2.reflect
  phase3 := data.phase3.reflect
  normal0 := data.normal0.comp (-X)
  normal1 := data.normal1.comp (-X)
  normal2 := data.normal2.comp (-X)
  phase0_canonical := by
    rw [data.reflected_orbit hlam 0 (by decide)]
    exact data.phase0_canonical.reflect (sixNode_finiteMomentGram_three_det_ne_zero hlam (data.weight_positive 0))
  phase1_canonical := by
    rw [data.reflected_orbit hlam 1 (by decide)]
    exact data.phase1_canonical.reflect (sixNode_finiteMomentGram_three_det_ne_zero hlam (data.weight_positive 1))
  phase2_canonical := by
    rw [data.reflected_orbit hlam 2 (by decide)]
    exact data.phase2_canonical.reflect (sixNode_finiteMomentGram_three_det_ne_zero hlam (data.weight_positive 2))
  phase3_canonical := by
    rw [data.reflected_orbit hlam 3 (by decide)]
    exact data.phase3_canonical.reflect (sixNode_finiteMomentGram_three_det_ne_zero hlam (data.weight_positive 3))
  weight_positive := by
    intro n i
    rw [data.reflected_orbit hlam n n.isLt]
    exact data.weight_positive n i.rev
  weight_sum := by
    intro n
    rw [data.reflected_orbit hlam n n.isLt]
    exact (sixNode_sum_reverse _).trans (data.weight_sum n)
  chain := ⟨data.chain.1.reflect, data.chain.2.1.reflect, data.chain.2.2.reflect⟩

end SixNodeCanonicalThreeStepData

theorem IsSixNodeInteriorRootPair.reflect
    {lam : Fin 6 → ℝ} {K : ℝ[X]} {r s : ℝ}
    (h : IsSixNodeInteriorRootPair lam K r s) :
    IsSixNodeInteriorRootPair (sixNodeReflectSpectrum lam) (K.comp (-X)) (-s) (-r) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [IsSixNodeReturnedRoot] using h.1.2.1
  · simpa [IsSixNodeReturnedRoot] using h.1.1
  · exact fun heq ↦ h.1.2.2 (neg_injective heq).symm
  · change -lam 4 < -s ∧ -s < -lam 3
    exact ⟨neg_lt_neg h.2.2.2, neg_lt_neg h.2.2.1⟩
  · change -lam 2 < -r ∧ -r < -lam 1
    exact ⟨neg_lt_neg h.2.1.2, neg_lt_neg h.2.1.1⟩

namespace SixNodePseudoOrbitFactorSequenceData

def reflect {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData lam w rho sigma rhoReturn sigmaReturn)
    (hlam : Function.Injective lam) :
    SixNodePseudoOrbitFactorSequenceData (sixNodeReflectSpectrum lam)
      (fun n ↦ sixNodeReverseWeight (w n)) (fun n ↦ -sigma n) (fun n ↦ -rho n)
      (fun n ↦ -sigmaReturn n) (fun n ↦ -rhoReturn n) where
  block n := (data.block n).reflect hlam
  root0 n := (data.root0 n).reflect
  rootReturn n := (data.rootReturn n).reflect

theorem reflected_upperIncomingNormal {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData lam w rho sigma rhoReturn sigmaReturn)
    (hlam : Function.Injective lam) (n : ℕ) :
    (data.reflect hlam).upperIncomingNormal n = data.lowerIncomingNormal n := by
  simp [reflect, SixNodeCanonicalThreeStepData.reflect, upperIncomingNormal, lowerIncomingNormal]

theorem reflected_lowerIncomingNormal {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData lam w rho sigma rhoReturn sigmaReturn)
    (hlam : Function.Injective lam) (n : ℕ) :
    (data.reflect hlam).lowerIncomingNormal n = data.upperIncomingNormal n := by
  simp [reflect, SixNodeCanonicalThreeStepData.reflect, upperIncomingNormal, lowerIncomingNormal]

theorem reflected_upperReturnedNormal {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData lam w rho sigma rhoReturn sigmaReturn)
    (hlam : Function.Injective lam) (n : ℕ) :
    (data.reflect hlam).upperReturnedNormal n = data.lowerReturnedNormal n := by
  simp [reflect, SixNodeCanonicalThreeStepData.reflect, upperReturnedNormal, lowerReturnedNormal]

theorem faceCoefficientRawBoundAt_reflected_upper_iff_lower
    {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData lam w rho sigma rhoReturn sigmaReturn)
    (hlam : Function.Injective lam) (c M F K : ℝ) (n : ℕ) :
    (data.reflect hlam).faceCoefficientRawBoundAt true c M F K n ↔
      data.faceCoefficientRawBoundAt false c M F K n := by
  unfold faceCoefficientRawBoundAt
  simp only [↓reduceIte, Bool.false_eq_true, upperExceptionalPhysicalA,
    upperExceptionalPhysicalQ, lowerExceptionalPhysicalA, lowerExceptionalPhysicalQ,
    reflected_upperIncomingNormal, reflected_lowerIncomingNormal, reflected_upperReturnedNormal]
  have hd : sixNodeUpperExceptionalPivotDissipation (sixNodeReflectSpectrum lam)
      (fun n ↦ -sigma n) n = sixNodeLowerExceptionalPivotDissipation lam sigma n := by
    change (-sigma n - -lam 4) * (-lam 3 - -sigma n) =
      (sigma n - lam 3) * (lam 4 - sigma n)
    ring
  rw [hd]
  change ((_ ≤ _) ∧ _ ≤ _) ↔ ((_ ≤ _) ∧ _ ≤ _)
  simp only [sixNodeReverseWeight]
  have hgap : -rho n - -sigma n = sigma n - rho n := by ring
  have hrGap : -rhoReturn n - -sigmaReturn n = sigmaReturn n - rhoReturn n := by ring
  rw [hgap, hrGap, show (4 : Fin 6).rev = 1 by decide]

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
