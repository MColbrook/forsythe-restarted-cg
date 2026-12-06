module

public import RestartedCG.HopfReductionStatement
public import ProofProject.RestartFourCharacteristicAlgebra

@[expose] public section


namespace RestartedCG

open Matrix

theorem secondOrderDeterminant : secondOrderDeterminantStatement := by
  intro ι R _ _ _ D t
  let I : Matrix ι ι R := 1
  let B := fromBlocks (t • I) (-I) (-D) ((t - 1) • I)
  let E := fromBlocks I 0 (t • I) I
  let U := fromBlocks I I 0 I
  let L := fromBlocks I 0 (-I) I
  let J := fromBlocks 0 I (-I) 0
  have hB : t • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) - secondOrderLinearization D = B := by
    rw [← fromBlocks_one, fromBlocks_smul, secondOrderLinearization, sub_eq_add_neg,
      fromBlocks_neg, fromBlocks_add]
    simp [B, I, sub_eq_add_neg, add_smul]
  have hE : E.det = 1 := by simp [E, I]
  have hU : U.det = 1 := by simp [U, I]
  have hL : L.det = 1 := by simp [L, I]
  have hULU : U * L * U = J := by
    simp [U, L, J, I, fromBlocks_multiply]
  have hJ : J.det = 1 := by rw [← hULU, det_mul, det_mul, hU, hL]; simp
  have hrow : J * (B * E) = fromBlocks ((t * (t - 1)) • I - D) ((t - 1) • I) 0 I := by
    simp [J, B, E, I, fromBlocks_multiply, smul_smul, sub_eq_add_neg, add_comm]
  have hdet := congrArg Matrix.det hrow
  rw [det_mul, det_mul, hJ, hE, one_mul, mul_one, det_fromBlocks_zero₂₁, show I.det = 1 by simp [I],
    mul_one] at hdet
  rw [hB]
  exact hdet

theorem hopfDerivativeSimilarity : hopfDerivativeSimilarityStatement := by
  intro κ hκ p b g ell S
  let H := hopfRecoveryChange κ ell
  let K := hopfRecoveryChangeInv κ ell
  let D := hopfForceDerivative κ p b g ell S
  let M := hopfCertificateMatrix κ p b g ell S
  have hHK : H * K = 1 := by
    simp [H, K, hopfRecoveryChange, hopfRecoveryChangeInv, fromBlocks_multiply,
      Matrix.mul_smul, smul_smul, hκ, fromBlocks_one]
  have hKH : K * H = 1 := by
    simp [H, K, hopfRecoveryChange, hopfRecoveryChangeInv, fromBlocks_multiply,
      Matrix.mul_smul, smul_smul, hκ, fromBlocks_one]
  have hDH : D * H = H * M := by
    simp [D, H, M, hopfForceDerivative, hopfRecoveryChange, hopfCertificateMatrix,
      fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc, smul_add, smul_smul, add_assoc, add_left_comm, add_comm]
  refine ⟨hHK, hKH, ?_⟩
  calc
    D = (D * H) * K := by rw [Matrix.mul_assoc, hHK, Matrix.mul_one]
    _ = H * M * K := by rw [hDH]

open Polynomial ProofProject

private theorem scalar_eq_smul_identity {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (t : R) : Matrix.scalar ι t = t • (1 : Matrix ι ι R) := by
  ext i j
  by_cases hij : i = j
  · subst j; simp [Matrix.scalar_apply]
  · simp [Matrix.scalar_apply, hij]

private theorem hopfCertificateMatrix_det (θ κ : ℝ)
    (p : Matrix (Fin 1) (Fin 1) ℝ) (b : Matrix (Fin 1) (Fin 2) ℝ)
    (g ell : Matrix (Fin 2) (Fin 1) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hbal : b 0 0 + b 0 1 = 0)
    (hrow0 : S 0 0 + S 0 1 = 2) (hrow1 : S 1 0 + S 1 1 = 2) :
    (θ • (1 : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) -
      hopfCertificateMatrix κ p b g ell S).det =
      (θ - 2) * (θ ^ 2 - hopfTraceCoefficient κ p b ell S * θ +
        hopfConstantCoefficient κ p b g S) := by
  let M := hopfCertificateMatrix κ p b g ell S
  let Z : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ := fromBlocks 1 0 (-ell) 1
  let T : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
    fromBlocks (θ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - κ • p) (-b)
      (-(θ • ell + κ • g)) (θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - S)
  have hZ : Z.det = 1 := by simp [Z]
  have hTZ : (θ • (1 : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) - M) * Z = T := by
    rw [← fromBlocks_one, fromBlocks_smul]
    simp [M, Z, T, hopfCertificateMatrix, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
      fromBlocks_multiply, Matrix.add_mul, add_left_comm, add_comm, add_assoc]
  have hTdet : T.det = (θ • (1 : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) - M).det := by
    rw [← hTZ, det_mul, hZ, mul_one]
  let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv
  have he0 : e.symm 0 = Sum.inl 0 := rfl
  have he1 : e.symm 1 = Sum.inr 0 := rfl
  have he2 : e.symm 2 = Sum.inr 1 := rfl
  have hmatrix : reindex e e T = restartFourGenericThetaMatrix θ κ (p 0 0)
      (b 0 0) (b 0 1) (ell 0 0) (ell 1 0) (g 0 0) (g 1 0)
      (S 0 0) (S 0 1) (S 1 0) (S 1 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reindex_apply, he0, he1, he2, T, restartFourGenericThetaMatrix]
  rw [← hTdet, ← det_reindex_self e T, hmatrix]
  exact restartFourGenericThetaMatrix_det θ κ _ _ _ _ _ _ _ _ _ _ _ hbal hrow0 hrow1

theorem hopfReducedCharpoly : hopfReducedCharpolyStatement := by
  intro κ hκ p b g ell S hbal hrow0 hrow1
  let D := hopfForceDerivative κ p b g ell S
  let M := hopfCertificateMatrix κ p b g ell S
  let H := hopfRecoveryChange κ ell
  let K := hopfRecoveryChangeInv κ ell
  obtain ⟨hHK, hKH, hD⟩ := hopfDerivativeSimilarity κ hκ p b g ell S
  change D = H * M * K at hD
  change K * H = 1 at hKH
  have hchar : D.charpoly = M.charpoly := by
    rw [hD, charpoly_mul_comm (H * M) K, ← Matrix.mul_assoc, hKH, Matrix.one_mul]
  apply Polynomial.funext
  intro t
  change (secondOrderLinearization D).charpoly.eval t = _
  rw [eval_charpoly, scalar_eq_smul_identity, secondOrderDeterminant]
  have he :
      ((t * (t - 1)) • (1 : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) - D).det =
        ((t * (t - 1)) • (1 : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) - M).det := by
    have h := congrArg (fun pol : ℝ[X] ↦ pol.eval (t * (t - 1))) hchar
    simpa only [eval_charpoly, scalar_eq_smul_identity] using h
  rw [he, hopfCertificateMatrix_det _ _ _ _ _ _ _ hbal hrow0 hrow1]
  simp only [eval_mul, eval_sub, eval_pow, eval_add, eval_C, eval_X, eval_one]
  ring

end RestartedCG

#print axioms RestartedCG.secondOrderDeterminant
#print axioms RestartedCG.hopfDerivativeSimilarity
#print axioms RestartedCG.hopfReducedCharpoly
