module

public import ProofProject.TwoStepExternalMass

@[expose] public section


/-!
# The restart-two map on squared spectral weights

The retraction argument is cleaner on probability weights than on signed
vectors.  These definitions package exactly the weight update already present
in `IsTwoStepSpectralBlock` and provide the small regularity API needed later.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def twoStepWeightMap (lam w : ι → ℝ) : ι → ℝ := fun i ↦
  w i * twoMonicEval lam w (lam i) ^ 2 / twoMonicEnergy lam w

def twoStepWeightReturn (lam w : ι → ℝ) : ι → ℝ :=
  twoStepWeightMap lam (twoStepWeightMap lam w)

def IsRegularTwoStepWeight (lam w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧
  (∑ i, w i) = 1 ∧
  twoMomentDet lam w ≠ 0 ∧
  0 < twoMonicConstantCoeff lam w ∧
  0 < twoMonicEnergy lam w

def weightSqrt (w : ι → ℝ) : ι → ℝ := fun i ↦ Real.sqrt (w i)

theorem spectralWeight_weightSqrt
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    spectralWeight (weightSqrt w) = w := by
  funext i
  simp [spectralWeight, weightSqrt, Real.sq_sqrt (hw i)]

theorem spectralWeight_eq_twoStepWeightMap
    {lam y z : ι → ℝ} (h : IsTwoStepSpectralBlock lam y z) :
    spectralWeight z = twoStepWeightMap lam (spectralWeight y) := by
  funext i
  exact isTwoStepSpectralBlock_weight_update h i

theorem twoStepOrbit_weight_return
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (k : ℕ) :
    spectralWeight (y (k + 2)) =
      twoStepWeightReturn lam (spectralWeight (y k)) := by
  calc
    spectralWeight (y (k + 2)) =
        twoStepWeightMap lam (spectralWeight (y (k + 1))) := by
      simpa [Nat.add_assoc] using spectralWeight_eq_twoStepWeightMap (hblock (k + 1))
    _ = twoStepWeightReturn lam (spectralWeight (y k)) := by
      rw [spectralWeight_eq_twoStepWeightMap (hblock k)]
      rfl

theorem twoStepWeightMap_nonneg
    {lam w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι) :
    0 ≤ twoStepWeightMap lam w i := by
  unfold twoStepWeightMap
  exact div_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (by
    unfold twoMonicEnergy
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (sq_nonneg _))

theorem twoStepWeightMap_sum
    {lam w : ι → ℝ} (hH : twoMonicEnergy lam w ≠ 0) :
    ∑ i, twoStepWeightMap lam w i = 1 := by
  unfold twoStepWeightMap twoMonicEnergy
  rw [← Finset.sum_div]
  exact div_self hH

theorem twoStepWeightMap_zero_of_zero
    {lam w : ι → ℝ} {i : ι} (hi : w i = 0) :
    twoStepWeightMap lam w i = 0 := by
  simp [twoStepWeightMap, hi]

theorem twoStepWeightMap_supported
    {lam w : ι → ℝ} {S : Finset ι}
    (hw : ∀ i ∉ S, w i = 0) :
    ∀ i ∉ S, twoStepWeightMap lam w i = 0 := by
  intro i hi
  exact twoStepWeightMap_zero_of_zero (hw i hi)

theorem isTwoStepSpectralBlock_signedMap
    {lam y : ι → ℝ}
    (hy : ∑ i, y i ^ 2 = 1)
    (hdet : twoMomentDet lam (spectralWeight y) ≠ 0)
    (hb : 0 < twoMonicConstantCoeff lam (spectralWeight y))
    (hH : 0 < twoMonicEnergy lam (spectralWeight y)) :
    IsTwoStepSpectralBlock lam y (twoStepSignedMap lam y) := by
  exact ⟨hy, hdet, hb, hH, fun _ ↦ rfl⟩

theorem spectralWeight_signedMap
    {lam y : ι → ℝ}
    (hy : ∑ i, y i ^ 2 = 1)
    (hdet : twoMomentDet lam (spectralWeight y) ≠ 0)
    (hb : 0 < twoMonicConstantCoeff lam (spectralWeight y))
    (hH : 0 < twoMonicEnergy lam (spectralWeight y)) :
    spectralWeight (twoStepSignedMap lam y) =
      twoStepWeightMap lam (spectralWeight y) :=
  spectralWeight_eq_twoStepWeightMap
    (isTwoStepSpectralBlock_signedMap hy hdet hb hH)

theorem regularWeight_sqrt_block
    {lam w : ι → ℝ} (hw : IsRegularTwoStepWeight lam w) :
    IsTwoStepSpectralBlock lam (weightSqrt w)
      (twoStepSignedMap lam (weightSqrt w)) := by
  have hsq := spectralWeight_weightSqrt hw.1
  apply isTwoStepSpectralBlock_signedMap
  · simpa [weightSqrt, Real.sq_sqrt, hw.1] using hw.2.1
  · simpa [hsq] using hw.2.2.1
  · simpa [hsq] using hw.2.2.2.1
  · simpa [hsq] using hw.2.2.2.2

theorem regularWeight_signedMap_weight
    {lam w : ι → ℝ} (hw : IsRegularTwoStepWeight lam w) :
    spectralWeight (twoStepSignedMap lam (weightSqrt w)) =
      twoStepWeightMap lam w := by
  calc
    spectralWeight (twoStepSignedMap lam (weightSqrt w)) =
        twoStepWeightMap lam (spectralWeight (weightSqrt w)) :=
      spectralWeight_eq_twoStepWeightMap (regularWeight_sqrt_block hw)
    _ = twoStepWeightMap lam w := by rw [spectralWeight_weightSqrt hw.1]

theorem contDiffAt_spectralMoment
    (lam : ι → ℝ) (j : ℕ) (w : ι → ℝ) :
    ContDiffAt ℝ 1 (fun v : ι → ℝ ↦ spectralMoment lam v j) w := by
  unfold spectralMoment
  fun_prop

theorem contDiffAt_twoMomentDet (lam w : ι → ℝ) :
    ContDiffAt ℝ 1 (twoMomentDet lam) w := by
  unfold twoMomentDet
  exact ((contDiffAt_spectralMoment lam 0 w).mul
      (contDiffAt_spectralMoment lam 2 w)).sub
    ((contDiffAt_spectralMoment lam 1 w).pow 2)

theorem contDiffAt_twoMonicLinearCoeff
    {lam w : ι → ℝ} (hdet : twoMomentDet lam w ≠ 0) :
    ContDiffAt ℝ 1 (twoMonicLinearCoeff lam) w := by
  unfold twoMonicLinearCoeff
  exact (((contDiffAt_spectralMoment lam 1 w).mul
      (contDiffAt_spectralMoment lam 2 w)).sub
    ((contDiffAt_spectralMoment lam 0 w).mul
      (contDiffAt_spectralMoment lam 3 w))).div
    (contDiffAt_twoMomentDet lam w) hdet

theorem contDiffAt_twoMonicConstantCoeff
    {lam w : ι → ℝ} (hdet : twoMomentDet lam w ≠ 0) :
    ContDiffAt ℝ 1 (twoMonicConstantCoeff lam) w := by
  unfold twoMonicConstantCoeff
  exact (((contDiffAt_spectralMoment lam 1 w).mul
      (contDiffAt_spectralMoment lam 3 w)).sub
    ((contDiffAt_spectralMoment lam 2 w).pow 2)).div
    (contDiffAt_twoMomentDet lam w) hdet

theorem contDiffAt_twoMonicEval
    {lam w : ι → ℝ} (hdet : twoMomentDet lam w ≠ 0) (t : ℝ) :
    ContDiffAt ℝ 1 (fun v : ι → ℝ ↦ twoMonicEval lam v t) w := by
  unfold twoMonicEval
  exact (contDiffAt_const.add
    ((contDiffAt_twoMonicLinearCoeff hdet).mul contDiffAt_const)).add
    (contDiffAt_twoMonicConstantCoeff hdet)

theorem contDiffAt_twoMonicEnergy
    {lam w : ι → ℝ} (hdet : twoMomentDet lam w ≠ 0) :
    ContDiffAt ℝ 1 (twoMonicEnergy lam) w := by
  unfold twoMonicEnergy
  apply ContDiffAt.sum
  intro i _
  exact (by fun_prop : ContDiffAt ℝ 1 (fun v : ι → ℝ ↦ v i) w) |>.mul
    ((contDiffAt_twoMonicEval hdet (lam i)).pow 2)

theorem contDiffAt_twoStepWeightMap
    {lam w : ι → ℝ}
    (hdet : twoMomentDet lam w ≠ 0)
    (hH : twoMonicEnergy lam w ≠ 0) :
    ContDiffAt ℝ 1 (twoStepWeightMap lam) w := by
  apply contDiffAt_pi'
  intro i
  have hnum := (by fun_prop : ContDiffAt ℝ 1 (fun v : ι → ℝ ↦ v i) w) |>.mul
    ((contDiffAt_twoMonicEval hdet (lam i)).pow 2)
  change ContDiffAt ℝ 1
    ((fun v : ι → ℝ ↦ v i * twoMonicEval lam v (lam i) ^ 2) /
      twoMonicEnergy lam) w
  exact hnum.div (contDiffAt_twoMonicEnergy hdet) hH

theorem continuousAt_twoStepWeightMap
    {lam w : ι → ℝ}
    (hdet : twoMomentDet lam w ≠ 0)
    (hH : twoMonicEnergy lam w ≠ 0) :
    ContinuousAt (twoStepWeightMap lam) w :=
  (contDiffAt_twoStepWeightMap hdet hH).continuousAt

end

end ProofProject
