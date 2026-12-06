module

public import RestartedCG.PrescribedEuclideanComplexificationIdentitiesStatement
public import RestartedCG.PrescribedStateComplexification
public import RestartedCG.FiniteMaxComplexification
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import RestartedCG.PrescribedComplexVectorCoordinates

@[expose] public section


namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 2500000 in
theorem prescribedEuclideanComplexificationIdentities : PrescribedEuclideanComplexificationIdentities := by
  classical
  unfold PrescribedEuclideanComplexificationIdentities
  intro E C Q p
  let T := prescribedComplexStateEquiv
  let U := T.conjContinuousAlgEquiv
  obtain ⟨A₀,hA₀,_,_,_⟩ := finiteMaxComplexification 7
  let A : (E →L[ℝ] E) →ₐ[ℝ] (C →L[ℂ] C) :=
    (U.toAlgHom.restrictScalars ℝ).comp A₀
  have hA (L : E →L[ℝ] E) : A L = Q L := by
    apply ContinuousLinearMap.ext
    intro x
    change T (A₀ L (T.symm x)) = _
    rw [hA₀]
    have hh := (prescribedStateComplexification (prescribedComplexVectorCoordinates 7) L).1 (T.symm x)
    rw [T.apply_symm_apply] at hh
    exact hh.symm
  refine ⟨⟨A,hA⟩,?_,?_,?_⟩
  · intro L hL x
    let M := LinearMap.toMatrix' L.toLinearMap
    have hRow (j : Fin 7) : M 0 j = (Pi.single (0 : Fin 7) (1 : ℝ) : Fin 7 → ℝ) j := by
      let u : E := Pi.single j (1:ℝ)
      have h' : L u 0 = u 0 := DFunLike.congr_fun hL u
      change L u 0 = _
      simpa only [u,Pi.single_apply,eq_comm] using h'
    change (Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℂ) (M.map Complex.ofRealHom) x).ofLp 0 = _
    rw [Matrix.ofLp_toEuclideanCLM]
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,hRow,Pi.single_apply,apply_ite,map_one,map_zero,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · intro d q x
    unfold Q prescribedEuclideanComplexification prescribedScalarJacobian
    rw [show (((restartFourScalarJacobian d q).toLin').toContinuousLinearMap).toLinearMap =
      (restartFourScalarJacobian d q).toLin' from rfl,LinearMap.toMatrix'_toLin']
    rfl
  · intro L hL
    have hSur : Function.Surjective L := LinearMap.surjective_of_injective
      (f := L.toLinearMap) hL
    let F := (LinearEquiv.ofBijective L.toLinearMap ⟨hL,hSur⟩).toContinuousLinearEquiv
    have hF : F.toContinuousLinearMap = L := rfl
    have hInv : F.symm.toContinuousLinearMap*L = 1 := by
      rw [← hF]
      apply ContinuousLinearMap.ext
      intro x
      exact F.symm_apply_apply x
    have hInv' : A (F.symm.toContinuousLinearMap)*Q L = 1 := by
      rw [← hA,← map_mul,hInv,map_one]
    intro x y hxy
    have hx := DFunLike.congr_fun hInv' x
    have hy := DFunLike.congr_fun hInv' y
    exact hx.symm.trans ((congrArg (A F.symm.toContinuousLinearMap) hxy).trans hy)

end ForsytheCG
