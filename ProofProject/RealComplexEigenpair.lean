module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Data.Complex.BigOperators

@[expose] public section


/-!
# Recovering a real Hopf eigenpair from a complex characteristic root
-/

namespace ProofProject

noncomputable section

open scoped ComplexConjugate

/-- A root `i * omega` of the complexified characteristic polynomial gives
real vectors satisfying the corresponding two-vector Hopf equations. -/
theorem exists_real_hopf_eigenpair_of_complex_charpoly_root
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (omega : ℝ)
    (hroot :
      ((A.map Complex.ofRealHom).charpoly).IsRoot
        ((omega : ℂ) * Complex.I)) :
    ∃ u v : Fin n → ℝ,
      (u ≠ 0 ∨ v ≠ 0) ∧
      A.mulVec u = (-omega) • v ∧
      A.mulVec v = omega • u := by
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofRealHom
  let mu : ℂ := (omega : ℂ) * Complex.I
  have heigen : Module.End.HasEigenvalue AC.toLin' mu := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    simpa [AC, mu] using hroot
  obtain ⟨z, hz⟩ := Module.End.HasEigenvalue.exists_hasEigenvector heigen
  have hzeq := hz.apply_eq_smul
  change AC.mulVec z = mu • z at hzeq
  let u : Fin n → ℝ := fun i ↦ (z i).re
  let v : Fin n → ℝ := fun i ↦ (z i).im
  have hnonzero : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    rcases not_or.mp h with ⟨hu, hv⟩
    have hu0 : u = 0 := not_ne_iff.mp hu
    have hv0 : v = 0 := not_ne_iff.mp hv
    apply hz.2
    funext i
    apply Complex.ext
    · simpa [u] using congrFun hu0 i
    · simpa [v] using congrFun hv0 i
  have huEq : A.mulVec u = (-omega) • v := by
    funext i
    have hi := congrArg Complex.re (congrFun hzeq i)
    simp only [AC, mu, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.re_sum, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, Pi.smul_apply,
      smul_eq_mul, zero_mul, mul_zero, sub_zero] at hi
    simpa [Matrix.mulVec, dotProduct, u, v] using hi
  have hvEq : A.mulVec v = omega • u := by
    funext i
    have hi := congrArg Complex.im (congrFun hzeq i)
    simp only [AC, mu, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Pi.smul_apply,
      smul_eq_mul, zero_mul, mul_zero, zero_add] at hi
    simpa [Matrix.mulVec, dotProduct, u, v] using hi
  exact ⟨u, v, hnonzero, huEq, hvEq⟩

end

end ProofProject
