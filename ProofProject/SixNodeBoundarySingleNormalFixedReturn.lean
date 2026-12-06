module

public import ProofProject.SixNodeBoundaryNormalFixedSheet
public import ProofProject.SixNodeFiveNodeFixedEndpointConormal

@[expose] public section


/-!
# A single moving-root normal fixes a deleted six-node face

On a face obtained by deleting one of the two recovered roots, vanishing of
the affine factor normal at the other root already makes the two-block return
exactly fixed.  The possible affine defect is a multiple of the five-node
nodal polynomial, hence is invisible at every retained spectral node.  Mass
normalization then identifies the two consecutive cubic energies.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

/-- Boundary-regular single-normal fixedness.  The deleted node is recorded
as the second root only to orient the five-node factor; no positivity or
root-order hypothesis is used. -/
theorem threeStepWeightReturn_eq_of_deleted_root_single_normal_zero
    {lam w : Fin 6 → ℝ} {alpha : Fin 6} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzero : w alpha = 0)
    (halpha : lam alpha = sigma)
    (hKfactor : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hnormal :
      (sixNodeExplicitFactorNormal lam w).eval rho = 0) :
    threeStepWeightReturn lam w = w := by
  let H := threeStepWeightEnergy lam w
  let H₁ := threeStepWeightEnergy lam (threeStepWeightMap lam w)
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let K₁ := sixNodeExplicitRecoveredQuadratic lam
    (threeStepWeightMap lam w)
  let U := sixNodeExplicitFactorNormal lam w
  let D := sixNodeNodalPolynomial lam
  let D₅ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum alpha lam)
  let Lrho : Polynomial ℝ := Polynomial.X - Polynomial.C rho
  let Lsigma : Polynomial ℝ := Polynomial.X - Polynomial.C sigma
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  have hK : Polynomial.IsMonicOfDegree K 2 := by
    simpa [K] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdet henergy
  have hK₁ : Polynomial.IsMonicOfDegree K₁ 2 := by
    simpa [K₁] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdetNext henergyNext
  have hUdegree : U.natDegree ≤ 1 := by
    simpa [U] using
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hdet henergy hdetNext henergyNext
  have hfactor : K * P * Q =
      D * (K + U) + Polynomial.C H₁ * K₁ := by
    simpa [K, P, Q, D, U, H₁] using
      sixNode_explicit_factor_identity_of_regular
        hlam hdet henergy hdetNext henergyNext
  have hKfac : K = Lrho * Lsigma := by
    simpa [K, Lrho, Lsigma] using hKfactor
  have hDfac : D = Lsigma * D₅ := by
    simpa [D, D₅, Lsigma, halpha] using
      sixNodeNodalPolynomial_eq_face_mul alpha lam
  have hUroot : U.eval rho = 0 := by
    simpa [U] using hnormal
  have hUdiv : Lrho ∣ U := by
    exact Polynomial.dvd_iff_isRoot.mpr hUroot
  obtain ⟨V, hV⟩ := hUdiv
  have hDU : D * U = K * (D₅ * V) := by
    calc
      D * U = (Lsigma * D₅) * (Lrho * V) := by
        rw [hDfac, hV]
      _ = (Lrho * Lsigma) * (D₅ * V) := by ring
      _ = K * (D₅ * V) := by rw [hKfac]
  have hdivScaled : K ∣ Polynomial.C H₁ * K₁ := by
    refine ⟨P * Q - D - D₅ * V, ?_⟩
    calc
      Polynomial.C H₁ * K₁ = K * P * Q - D * (K + U) := by
        rw [hfactor]
        ring
      _ = K * (P * Q - D - D₅ * V) := by
        rw [mul_add, hDU]
        ring
  have hunit : IsUnit (Polynomial.C H₁) := by
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      simpa [H₁] using henergyNext))
  have hdiv : K ∣ K₁ := hunit.dvd_mul_left.mp hdivScaled
  have hK₁eq : K₁ = K :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      hK.monic hK₁.monic hdiv (by rw [hK.natDegree_eq, hK₁.natDegree_eq])
  have hcompleted : P * Q = D + D₅ * V + Polynomial.C H₁ := by
    apply mul_left_cancel₀ hK.monic.ne_zero
    calc
      K * (P * Q) = K * P * Q := by ring
      _ = D * (K + U) + Polynomial.C H₁ * K₁ := hfactor
      _ = K * (D + D₅ * V + Polynomial.C H₁) := by
        rw [hK₁eq, mul_add, hDU]
        ring
  have hproductFace (i : Fin 5) :
      P.eval (sixNodeFaceSpectrum alpha lam i) *
          Q.eval (sixNodeFaceSpectrum alpha lam i) = H₁ := by
    have hDzero :
        D.eval (sixNodeFaceSpectrum alpha lam i) = 0 := by
      simpa [D, sixNodeFaceSpectrum] using
        sixNodeNodalPolynomial_eval_node lam (alpha.succAbove i)
    have hD₅zero :
        D₅.eval (sixNodeFaceSpectrum alpha lam i) = 0 := by
      simpa [D₅] using
        (Lagrange.eval_nodal_at_node
          (s := (Finset.univ : Finset (Fin 5)))
          (v := sixNodeFaceSpectrum alpha lam)
          (i := i) (Finset.mem_univ i))
    have hi := congrArg
      (fun F : Polynomial ℝ ↦
        F.eval (sixNodeFaceSpectrum alpha lam i)) hcompleted
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hi
    rw [hDzero, hD₅zero, zero_mul, zero_add] at hi
    simpa using hi
  have hKQmonic : Polynomial.IsMonicOfDegree (K * Q) 5 := by
    simpa [Q] using hK.mul
      (sixNodeCanonicalCubic_isMonicOfDegree lam
        (threeStepWeightMap lam w))
  have hKQdegree : (K * Q).degree < (6 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hKQmonic.monic.ne_zero,
      hKQmonic.natDegree_eq]
    norm_num
  have hKQcoeff : (K * Q).coeff 5 = 1 := by
    rw [← hKQmonic.natDegree_eq]
    exact hKQmonic.monic.coeff_natDegree
  have hKQsum :
      ∑ i : Fin 6, sixNodeNodalWeight lam i *
          K.eval (lam i) * Q.eval (lam i) = 1 := by
    have hlag := lagrange_six_coeff_five hlam hKQdegree
    calc
      ∑ i : Fin 6, sixNodeNodalWeight lam i *
          K.eval (lam i) * Q.eval (lam i) =
          ∑ i : Fin 6, (K * Q).eval (lam i) *
            sixNodeNodalWeight lam i := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [Polynomial.eval_mul]
              ring
      _ = (K * Q).coeff 5 := hlag
      _ = 1 := hKQcoeff
  have hsumProduct :
      ∑ i : Fin 6, w i * P.eval (lam i) * Q.eval (lam i) = H := by
    calc
      ∑ i : Fin 6, w i * P.eval (lam i) * Q.eval (lam i) =
          ∑ i : Fin 6, (H * sixNodeNodalWeight lam i *
            K.eval (lam i)) * Q.eval (lam i) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [sixNode_explicit_recovery_identity_of_regular
                hlam hdet henergy i]
      _ = H * (∑ i : Fin 6, sixNodeNodalWeight lam i *
          K.eval (lam i) * Q.eval (lam i)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = H := by rw [hKQsum, mul_one]
  have hweightedProduct (i : Fin 6) :
      w i * P.eval (lam i) * Q.eval (lam i) = w i * H₁ := by
    refine alpha.succAboveCases ?_ (fun j ↦ ?_) i
    · simp [hzero]
    · have hj := hproductFace j
      change w (alpha.succAbove j) *
          P.eval (lam (alpha.succAbove j)) *
            Q.eval (lam (alpha.succAbove j)) =
        w (alpha.succAbove j) * H₁
      calc
        w (alpha.succAbove j) * P.eval (lam (alpha.succAbove j)) *
              Q.eval (lam (alpha.succAbove j)) =
            w (alpha.succAbove j) *
              (P.eval (lam (alpha.succAbove j)) *
                Q.eval (lam (alpha.succAbove j))) := by ring
        _ = w (alpha.succAbove j) * H₁ := by
          rw [show P.eval (lam (alpha.succAbove j)) *
              Q.eval (lam (alpha.succAbove j)) = H₁ by
            simpa [sixNodeFaceSpectrum] using hj]
  have hsumProductH₁ :
      ∑ i : Fin 6, w i * P.eval (lam i) * Q.eval (lam i) = H₁ := by
    calc
      ∑ i : Fin 6, w i * P.eval (lam i) * Q.eval (lam i) =
          ∑ i : Fin 6, w i * H₁ := by
            apply Finset.sum_congr rfl
            intro i _
            exact hweightedProduct i
      _ = H₁ * ∑ i : Fin 6, w i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = H₁ := by rw [hsum, mul_one]
  have hHeq : H₁ = H := hsumProductH₁.symm.trans hsumProduct
  funext i
  refine alpha.succAboveCases ?_ (fun j ↦ ?_) i
  · simp [threeStepWeightReturn, threeStepWeightMap, hzero]
  · have hprod := hproductFace j
    rw [hHeq] at hprod
    unfold threeStepWeightReturn
    change (w (alpha.succAbove j) *
        threeStepWeightEval lam w (lam (alpha.succAbove j)) ^ 2 / H *
          threeStepWeightEval lam (threeStepWeightMap lam w)
            (lam (alpha.succAbove j)) ^ 2 / H₁) =
      w (alpha.succAbove j)
    simp only [← sixNodeCanonicalCubic_eval] at hprod ⊢
    rw [hHeq]
    have hH : H ≠ 0 := by simpa [H] using henergy
    field_simp [hH]
    calc
      w (alpha.succAbove j) * P.eval (lam (alpha.succAbove j)) ^ 2 *
            Q.eval (lam (alpha.succAbove j)) ^ 2 =
          w (alpha.succAbove j) *
            (P.eval (lam (alpha.succAbove j)) *
              Q.eval (lam (alpha.succAbove j))) ^ 2 := by ring
      _ = w (alpha.succAbove j) * H ^ 2 := by
        rw [show P.eval (lam (alpha.succAbove j)) *
            Q.eval (lam (alpha.succAbove j)) = H by
          simpa [sixNodeFaceSpectrum] using hprod]

end

end ProofProject
