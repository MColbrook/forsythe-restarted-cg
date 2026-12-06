module

public import ProofProject.SixNodeCompletionOppositeFaceConormal

@[expose] public section


/-!
# Six-node moving conormals away from the exceptional horizontal faces

For the lower moving root, the only cluster geometry not covered by the
positive Jacobi chart or deletion of the *upper* root is collision of the
lower root with one of its own support endpoints. The upper statement is
the exact reflection. These lemmas package that exhaustive distinction so
the sequence-level proof can isolate precisely the two faces.
-/

namespace ProofProject

noncomputable section

open Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sixNodeStrictOrder_strictMono
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu) : StrictMono mu := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · simpa using hord.1
  · simpa using hord.2.1
  · simpa using hord.2.2.1
  · simpa using hord.2.2.2.1
  · simpa using hord.2.2.2.2

private theorem sixNode_fixedPair_weight_pos_of_both_roots_interior
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    (hord : SixNodeStrictOrder mu)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hlower : d.lowerRoot ∈ Ioo (mu 1) (mu 2))
    (hupper : d.upperRoot ∈ Ioo (mu 3) (mu 4)) :
    ∀ i, 0 < w i := by
  intro i
  apply lt_of_le_of_ne (d.weight_nonneg i)
  intro hzero
  have hroot := (d.zero_iff i).1 hzero.symm
  have hmono : StrictMono mu := sixNodeStrictOrder_strictMono hord
  rcases hroot with hi | hi
  · have h1i : (1 : Fin 6) < i := hmono.lt_iff_lt.mp (by
      rw [hi]
      exact hlower.1)
    have hi2 : i < (2 : Fin 6) := hmono.lt_iff_lt.mp (by
      rw [hi]
      exact hlower.2)
    omega
  · have h3i : (3 : Fin 6) < i := hmono.lt_iff_lt.mp (by
      rw [hi]
      exact hupper.1)
    have hi4 : i < (4 : Fin 6) := hmono.lt_iff_lt.mp (by
      rw [hi]
      exact hupper.2)
    omega

/-- If the lower recovered root is strictly inside its allowed interval,
its neutral external response is positive.  The upper root may be interior
or may occupy either endpoint of its own interval; the latter two cases are
handled by the checked six-to-five opposite-face incidence. -/
theorem sixNodeCompletionClusterFixedPair_lowerMovingResponse_pos_of_lowerInterior
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    (hord : SixNodeStrictOrder mu) (hHpos : 0 < H)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hPmonic : P.IsMonicOfDegree 3)
    (hQmonic : Q.IsMonicOfDegree 3)
    (hQsign : SixNodeFixedSheetCubicSigns mu Q)
    (eta : ι → ℝ) (k : ι)
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -H)
    (hlower : d.lowerRoot ∈ Ioo (mu 1) (mu 2))
    (hside : mu 2 < eta k) :
    0 < (fderiv ℝ
      (sixNodeExternalReturnedMovingLowerNormalJoint mu eta)
        ((w, d.lowerRoot), 0)) (sixNodeExternalJointDirection k) := by
  by_cases hupper3 : d.upperRoot = mu 3
  · exact sixNodeCompletionClusterFixedPair_lowerMovingResponse_pos_of_upperFace
      hord hHpos d hPmonic hQmonic hQsign eta k hneutral
        (alpha := 3) hupper3.symm hside
  by_cases hupper4 : d.upperRoot = mu 4
  · exact sixNodeCompletionClusterFixedPair_lowerMovingResponse_pos_of_upperFace
      hord hHpos d hPmonic hQmonic hQsign eta k hneutral
        (alpha := 4) hupper4.symm hside
  have hupper : d.upperRoot ∈ Ioo (mu 3) (mu 4) :=
    ⟨lt_of_le_of_ne d.upperRoot_mem.1 (Ne.symm hupper3),
      lt_of_le_of_ne d.upperRoot_mem.2 hupper4⟩
  have hwpos : ∀ i, 0 < w i :=
    sixNode_fixedPair_weight_pos_of_both_roots_interior hord d hlower hupper
  have hfixedNeutral :
      (sixNodeCanonicalCubic mu w).eval (eta k) *
          (sixNodeCanonicalCubic mu
            (threeStepWeightMap mu w)).eval (eta k) =
        -threeStepWeightEnergy mu w := by
    rw [d.cubic_eq, d.next_cubic_eq, d.energy_eq]
    exact hneutral
  have hregular : SixNodeExternalReturnedMovingRootRegular
      mu eta ((w, d.lowerRoot), 0) :=
    sixNodeCompletionClusterFixedPair_movingRootRegular
      (lam := eta) (t := d.lowerRoot) eta hord hHpos d
  exact
    sixNodeExternalReturnedMovingLowerNormalJoint_fderiv_pos_of_positiveFixedSheet
      hord.injective hwpos d.weight_sum d.fixedSheet d.recovered_eq
        hfixedNeutral
        (d.lowerRoot_mem.2.trans_lt
          (hord.2.2.1.trans_le d.upperRoot_mem.1))
        (d.lowerRoot_mem.2.trans_lt hside) hregular

/-- Reflected nonexceptional statement for the upper moving root. -/
theorem sixNodeCompletionClusterFixedPair_upperMovingResponse_pos_of_upperInterior
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    (hord : SixNodeStrictOrder mu) (hHpos : 0 < H)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hPmonic : P.IsMonicOfDegree 3)
    (hQmonic : Q.IsMonicOfDegree 3)
    (hQsign : SixNodeFixedSheetCubicSigns mu Q)
    (eta : ι → ℝ) (k : ι)
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -H)
    (hupper : d.upperRoot ∈ Ioo (mu 3) (mu 4))
    (hside : eta k < mu 3) :
    0 < (fderiv ℝ
      (sixNodeExternalReturnedMovingUpperNormalJoint mu eta)
        ((w, d.upperRoot), 0)) (sixNodeExternalJointDirection k) := by
  by_cases hlower1 : d.lowerRoot = mu 1
  · exact sixNodeCompletionClusterFixedPair_upperMovingResponse_pos_of_lowerFace
      hord hHpos d hPmonic hQmonic hQsign eta k hneutral
        (alpha := 1) hlower1.symm hside
  by_cases hlower2 : d.lowerRoot = mu 2
  · exact sixNodeCompletionClusterFixedPair_upperMovingResponse_pos_of_lowerFace
      hord hHpos d hPmonic hQmonic hQsign eta k hneutral
        (alpha := 2) hlower2.symm hside
  have hlower : d.lowerRoot ∈ Ioo (mu 1) (mu 2) :=
    ⟨lt_of_le_of_ne d.lowerRoot_mem.1 (Ne.symm hlower1),
      lt_of_le_of_ne d.lowerRoot_mem.2 hlower2⟩
  have hwpos : ∀ i, 0 < w i :=
    sixNode_fixedPair_weight_pos_of_both_roots_interior hord d hlower hupper
  have hfixedNeutral :
      (sixNodeCanonicalCubic mu w).eval (eta k) *
          (sixNodeCanonicalCubic mu
            (threeStepWeightMap mu w)).eval (eta k) =
        -threeStepWeightEnergy mu w := by
    rw [d.cubic_eq, d.next_cubic_eq, d.energy_eq]
    exact hneutral
  have hregular : SixNodeExternalReturnedMovingRootRegular
      mu eta ((w, d.upperRoot), 0) :=
    sixNodeCompletionClusterFixedPair_movingRootRegular
      (lam := eta) (t := d.upperRoot) eta hord hHpos d
  exact
    sixNodeExternalReturnedMovingUpperNormalJoint_fderiv_pos_of_positiveFixedSheet
      hord.injective hwpos d.weight_sum d.fixedSheet d.recovered_eq
        hfixedNeutral
        (d.lowerRoot_mem.2.trans_lt
          (hord.2.2.1.trans_le d.upperRoot_mem.1))
        (hside.trans_le d.upperRoot_mem.1) hregular

end

end ProofProject
