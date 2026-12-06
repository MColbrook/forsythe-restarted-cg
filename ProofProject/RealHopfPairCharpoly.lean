module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Data.Complex.BigOperators

@[expose] public section


/-!
# A real Hopf pair supplies a complex characteristic root

This is the converse direction to `RealComplexEigenpair`: combining the two
real eigenvector equations gives a nonzero complex eigenvector.
-/

namespace ProofProject

noncomputable section

/-- A nonzero real Hopf pair for a real matrix produces the corresponding
complex root of its characteristic polynomial. -/
theorem complex_charpoly_isRoot_of_realHopfPair
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (sigma omega : ℝ) (u v : Fin n → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : A.mulVec u = sigma • u - omega • v)
    (hv : A.mulVec v = omega • u + sigma • v) :
    ((A.map Complex.ofRealHom).charpoly).IsRoot
      ((sigma : ℂ) + (omega : ℂ) * Complex.I) := by
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofRealHom
  let lambda : ℂ := (sigma : ℂ) + (omega : ℂ) * Complex.I
  let z : Fin n → ℂ := fun i => (u i : ℂ) + (v i : ℂ) * Complex.I
  have hznonzero : z ≠ 0 := by
    intro hz
    have hu0 : u = 0 := by
      funext i
      have hi := congrArg Complex.re (congrFun hz i)
      simpa [z] using hi
    have hv0 : v = 0 := by
      funext i
      have hi := congrArg Complex.im (congrFun hz i)
      simpa [z] using hi
    exact hnonzero.elim (fun h => h hu0) (fun h => h hv0)
  have hzeq : AC.mulVec z = lambda • z := by
    funext i
    have hui := congrFun hu i
    have hvi := congrFun hv i
    apply Complex.ext
    · simp only [AC, z, lambda, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Complex.re_sum, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Pi.smul_apply, smul_eq_mul,
        mul_zero, sub_zero, zero_mul, add_zero]
      simpa [Matrix.mulVec, dotProduct] using hui
    · simp only [AC, z, lambda, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Complex.im_sum, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Pi.smul_apply, smul_eq_mul,
        mul_zero, sub_zero, zero_mul, add_zero]
      simpa [Matrix.mulVec, dotProduct, add_comm] using hvi
  have heigenvector : Module.End.HasEigenvector AC.toLin' lambda z := by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨by simpa only [Matrix.toLin'_apply] using hzeq, hznonzero⟩
  have heigenvalue : Module.End.HasEigenvalue AC.toLin' lambda :=
    Module.End.hasEigenvalue_of_hasEigenvector heigenvector
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly] at heigenvalue
  simpa only [AC, lambda, Matrix.charpoly_toLin'] using heigenvalue

end

end ProofProject
