module

public import ProofProject.SixNodeBoundaryFactorCoordinates
public import ProofProject.SixNodeRootRectangle
public import Mathlib.Data.Fin.Rev

@[expose] public section


/-!
# Spectral reflection of the actual restart-three weight map

Reversing the six node labels and negating the spectrum interchanges the
lower and upper boundary problems.  These are identities of the actual
moment-defined map; no positivity or dynamical conclusion is inferred
merely from relabelling the boundary formulas.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 4000000

def sixNodeReverseWeight (w : Fin 6 → ℝ) : Fin 6 → ℝ := fun i ↦ w i.rev

def sixNodeReflectSpectrum (lam : Fin 6 → ℝ) : Fin 6 → ℝ := fun i ↦ -lam i.rev

@[simp] theorem sixNodeReverseWeight_reverse (w : Fin 6 → ℝ) :
    sixNodeReverseWeight (sixNodeReverseWeight w) = w := by
  funext i
  simp [sixNodeReverseWeight]

@[simp] theorem sixNodeReflectSpectrum_reflect (lam : Fin 6 → ℝ) :
    sixNodeReflectSpectrum (sixNodeReflectSpectrum lam) = lam := by
  funext i
  simp [sixNodeReflectSpectrum]

theorem SixNodeStrictOrder.reflect {lam : Fin 6 → ℝ} (h : SixNodeStrictOrder lam) :
    SixNodeStrictOrder (sixNodeReflectSpectrum lam) := by
  change -lam 5 < -lam 4 ∧ -lam 4 < -lam 3 ∧ -lam 3 < -lam 2 ∧
    -lam 2 < -lam 1 ∧ -lam 1 < -lam 0
  exact ⟨neg_lt_neg h.2.2.2.2, neg_lt_neg h.2.2.2.1, neg_lt_neg h.2.2.1,
    neg_lt_neg h.2.1, neg_lt_neg h.1⟩

theorem sixNodeReflectSpectrum_injective {lam : Fin 6 → ℝ}
    (h : Function.Injective lam) : Function.Injective (sixNodeReflectSpectrum lam) := by
  intro i j hij
  have hrev : i.rev = j.rev := h (neg_injective hij)
  simpa using congrArg Fin.rev hrev

theorem sixNode_sum_reverse (f : Fin 6 → ℝ) : ∑ i : Fin 6, f i.rev = ∑ i, f i :=
  Equiv.sum_comp (Fin.revPerm : Fin 6 ≃ Fin 6) f

theorem finiteMomentGram_sixNodeReflect_apply
    (r : ℕ) (lam w : Fin 6 → ℝ) (j k : Fin r) :
    finiteMomentGram r (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w) j k =
      (-1 : ℝ) ^ ((j : ℕ) + (k : ℕ)) * finiteMomentGram r lam w j k := by
  unfold finiteMomentGram sixNodeReflectSpectrum sixNodeReverseWeight
  calc
    ∑ i : Fin 6, w i.rev * (-lam i.rev) ^ ((j : ℕ) + (k : ℕ)) =
        (-1 : ℝ) ^ ((j : ℕ) + (k : ℕ)) *
          ∑ i : Fin 6, w i.rev * lam i.rev ^ ((j : ℕ) + (k : ℕ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [neg_pow]
      ring
    _ = _ := by rw [sixNode_sum_reverse (fun i ↦ w i * lam i ^ ((j : ℕ) + (k : ℕ)))]

theorem finiteMomentGram_three_sixNodeReflect_det (lam w : Fin 6 → ℝ) :
    (finiteMomentGram 3 (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w)).det =
      (finiteMomentGram 3 lam w).det := by
  simp only [Matrix.det_fin_three, finiteMomentGram_sixNodeReflect_apply]
  norm_num

def sixNodeReflectCubicCoefficients (a : Fin 3 → ℝ) : Fin 3 → ℝ := ![-a 0, a 1, -a 2]

theorem generalMonicEval_three_reflect (a : Fin 3 → ℝ) (t : ℝ) :
    generalMonicEval 3 (sixNodeReflectCubicCoefficients a) t =
      -generalMonicEval 3 a (-t) := by
  simp [generalMonicEval, lowerPolynomialEval, Fin.sum_univ_three,
    sixNodeReflectCubicCoefficients]
  ring

theorem generalMonicCoefficients_three_sixNodeReflect
    {lam w : Fin 6 → ℝ} (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    generalMonicCoefficients 3 (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w) =
      sixNodeReflectCubicCoefficients (generalMonicCoefficients 3 lam w) := by
  symm
  apply generalMonicCoefficients_eq_of_orthogonal
    (by rwa [finiteMomentGram_three_sixNodeReflect_det])
  intro j
  let a := generalMonicCoefficients 3 lam w
  change (∑ i : Fin 6, w i.rev * generalMonicEval 3 (sixNodeReflectCubicCoefficients a)
      (-lam i.rev) * (-lam i.rev) ^ (j : ℕ)) = 0
  simp_rw [generalMonicEval_three_reflect, neg_neg]
  calc
    (∑ i : Fin 6, w i.rev * -generalMonicEval 3 a (lam i.rev) *
      (-lam i.rev) ^ (j : ℕ)) =
        -((-1 : ℝ) ^ (j : ℕ)) *
          ∑ i : Fin 6, w i.rev * generalMonicEval 3 a (lam i.rev) * lam i.rev ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [neg_pow]
      ring
    _ = 0 := by
      rw [sixNode_sum_reverse (fun i ↦ w i * generalMonicEval 3 a (lam i) * lam i ^ (j : ℕ))]
      rw [generalMonicCoefficients_orthogonal 3 lam w hdet j]
      ring

theorem threeStepWeightEval_sixNodeReflect
    {lam w : Fin 6 → ℝ} (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (t : ℝ) :
    threeStepWeightEval (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w) t =
      -threeStepWeightEval lam w (-t) := by
  unfold threeStepWeightEval
  rw [generalMonicCoefficients_three_sixNodeReflect hdet, generalMonicEval_three_reflect]

theorem sixNodeCanonicalCubic_sixNodeReflect
    {lam w : Fin 6 → ℝ} (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    sixNodeCanonicalCubic (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w) =
      -(sixNodeCanonicalCubic lam w).comp (-X) := by
  apply Polynomial.funext
  intro t
  simp only [sixNodeCanonicalCubic_eval, Polynomial.eval_neg, Polynomial.eval_comp,
    Polynomial.eval_X]
  exact threeStepWeightEval_sixNodeReflect hdet t

theorem threeStepWeightEnergy_sixNodeReflect
    {lam w : Fin 6 → ℝ} (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    threeStepWeightEnergy (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w) =
      threeStepWeightEnergy lam w := by
  change (∑ i, sixNodeReverseWeight w i *
    threeStepWeightEval (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w)
      (sixNodeReflectSpectrum lam i) ^ 2) = _
  simp_rw [threeStepWeightEval_sixNodeReflect hdet]
  simp only [sixNodeReflectSpectrum, sixNodeReverseWeight, neg_neg, neg_sq]
  exact sixNode_sum_reverse (fun i ↦ w i * threeStepWeightEval lam w (lam i) ^ 2)

theorem threeStepWeightMap_sixNodeReflect
    {lam w : Fin 6 → ℝ} (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    threeStepWeightMap (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w) =
      sixNodeReverseWeight (threeStepWeightMap lam w) := by
  funext i
  unfold threeStepWeightMap
  rw [threeStepWeightEnergy_sixNodeReflect hdet, threeStepWeightEval_sixNodeReflect hdet]
  simp only [sixNodeReflectSpectrum, sixNodeReverseWeight, neg_neg, neg_sq]

end

end ProofProject
