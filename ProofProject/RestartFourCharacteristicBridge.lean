module

public import ProofProject.RestartFourCharacteristicAlgebra

@[expose] public section


/-!
# The restart-four Jacobian in block coordinates

The trusted Jacobian is ordered as `(a,u,B_C,B_0,B_1,φ_-,φ_+)`, whereas
the Schur-complement calculation groups the four variables `(a,B_C,B_0,B_1)`
before `(u,φ_-,φ_+)`. This module gives that permutation and the exact
identification with the generic block matrix.
-/

namespace ProofProject

noncomputable section

open Matrix Polynomial

def restartFourScalarToBlockIndex (i : Fin 7) : Fin 4 ⊕ Fin 3 :=
  ![Sum.inl (0 : Fin 4), Sum.inr (0 : Fin 3),
    Sum.inl (1 : Fin 4), Sum.inl (2 : Fin 4), Sum.inl (3 : Fin 4),
    Sum.inr (1 : Fin 3), Sum.inr (2 : Fin 3)] i

def restartFourBlockToScalarIndex : Fin 4 ⊕ Fin 3 → Fin 7
  | Sum.inl i => ![(0 : Fin 7), 2, 3, 4] i
  | Sum.inr i => ![(1 : Fin 7), 5, 6] i

def restartFourScalarBlockEquiv : Fin 7 ≃ Fin 4 ⊕ Fin 3 where
  toFun := restartFourScalarToBlockIndex
  invFun := restartFourBlockToScalarIndex
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by
    rcases i with i | i <;> fin_cases i <;> rfl

def restartFourJacobianQComponent
    (d : RestartFourAlgebraicData) (q : ℝ) (j : Fin 3) : ℝ :=
  ∑ g : Fin 2, d.amplitude q g *
    deriv (fun x ↦ d.tangent q x g j) (d.alpha q)

def restartFourJacobianWeightedTangent
    (d : RestartFourAlgebraicData) (q : ℝ) (j : Fin 3) (g : Fin 2) : ℝ :=
  d.amplitude q g * d.tangent q (d.alpha q) g j

def restartFourJacobianWeightedNormal
    (d : RestartFourAlgebraicData) (q : ℝ) (g : Fin 2) : ℝ :=
  d.amplitude q g * restartFourNormalCoeff d q (d.alpha q) g

def restartFourJacobianDComponent
    (d : RestartFourAlgebraicData) (q : ℝ) (h : Fin 2) (j : Fin 3) : ℝ :=
  let x := restartFourExternalRoot d q h
  let delta := (restartFourDelta d q).eval x
  ![-4 / restartFourC,
    (-2 / restartFourC) * delta,
    (-2 / restartFourC) * delta * x] j

def restartFourBlockJacobian
    (d : RestartFourAlgebraicData) (q : ℝ) :
    Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) ℝ :=
  restartFourGenericBlockJacobian
    (restartFourKappa d q (d.alpha q))
    (restartFourPLinear d q)
    (restartFourJacobianQComponent d q 0)
    (restartFourJacobianQComponent d q 1)
    (restartFourJacobianQComponent d q 2)
    (restartFourJacobianWeightedNormal d q 0)
    (restartFourJacobianWeightedNormal d q 1)
    (restartFourJacobianWeightedTangent d q 0 0)
    (restartFourJacobianWeightedTangent d q 0 1)
    (restartFourJacobianWeightedTangent d q 1 0)
    (restartFourJacobianWeightedTangent d q 1 1)
    (restartFourJacobianWeightedTangent d q 2 0)
    (restartFourJacobianWeightedTangent d q 2 1)
    (restartFourEll d q (d.alpha q) 0)
    (restartFourEll d q (d.alpha q) 1)
    (restartFourJacobianDComponent d q 0 0)
    (restartFourJacobianDComponent d q 0 1)
    (restartFourJacobianDComponent d q 0 2)
    (restartFourJacobianDComponent d q 1 0)
    (restartFourJacobianDComponent d q 1 1)
    (restartFourJacobianDComponent d q 1 2)

theorem restartFourScalarJacobian_reindex
    (d : RestartFourAlgebraicData) (q : ℝ) :
    Matrix.reindex restartFourScalarBlockEquiv restartFourScalarBlockEquiv
        (restartFourScalarJacobian d q) =
      restartFourBlockJacobian d q := by
  rw [Matrix.reindex_apply]
  unfold restartFourBlockJacobian restartFourGenericBlockJacobian
  ext i j
  rw [Matrix.submatrix_apply]
  rcases i with i | i
  · rcases j with j | j
    · rw [Matrix.fromBlocks_apply₁₁]
      fin_cases i <;> fin_cases j <;> simp [restartFourScalarBlockEquiv,
        restartFourBlockToScalarIndex, restartFourGenericJ11,
        restartFourScalarJacobian, restartFourJacobianQComponent]
    · rw [Matrix.fromBlocks_apply₁₂]
      fin_cases i <;> fin_cases j <;> simp [restartFourScalarBlockEquiv,
        restartFourBlockToScalarIndex, restartFourGenericJ12,
        restartFourScalarJacobian, restartFourJacobianWeightedTangent]
  · rcases j with j | j
    · rw [Matrix.fromBlocks_apply₂₁]
      fin_cases i <;> fin_cases j <;> simp [restartFourScalarBlockEquiv,
        restartFourBlockToScalarIndex, restartFourGenericJ21,
        restartFourScalarJacobian, restartFourJacobianDComponent]
    · rw [Matrix.fromBlocks_apply₂₂]
      fin_cases i <;> fin_cases j <;> simp [restartFourScalarBlockEquiv,
        restartFourBlockToScalarIndex, restartFourGenericJ22,
        restartFourScalarJacobian, restartFourJacobianWeightedNormal]

theorem restartFourBlockJacobian_charpoly_eq_scalar
    (d : RestartFourAlgebraicData) (q : ℝ) :
    (restartFourBlockJacobian d q).charpoly =
      (restartFourScalarJacobian d q).charpoly := by
  rw [← restartFourScalarJacobian_reindex d q]
  exact Matrix.charpoly_reindex restartFourScalarBlockEquiv _

end

end ProofProject
