module
public import Krylov.MixedSpectrum
public import ProofProject.SpectralExpectedHopfSpectrum

/-! Characteristic polynomial of the linearization of z′=v, v′=v+f(z).
The block elimination is polynomial in the spectral parameter. -/
@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed
open Matrix Polynomial

def companion {K : Type*} [CommRing K] (J : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 6) (Fin 6) K :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks (0 : Matrix (Fin 3) (Fin 3) K) (1 : Matrix (Fin 3) (Fin 3) K) J (1 : Matrix (Fin 3) (Fin 3) K))

theorem companion_eval {K : Type*} [CommRing K] (J : Matrix (Fin 3) (Fin 3) K) (x : K) :
    (companion J).charpoly.eval x = ((x*(x-1)) • (1 : Matrix (Fin 3) (Fin 3) K)-J).det := by
  let I : Matrix (Fin 3) (Fin 3) K := 1
  let Z : Matrix (Fin 3) (Fin 3) K := 0
  let L := fromBlocks I Z (-I) I
  let U := fromBlocks I I Z I
  let R := fromBlocks Z I (-I) Z
  have rot : L*U*L=R := by simp [L,U,R,I,Z,fromBlocks_multiply]
  have detR : R.det=1 := by
    rw [←rot,det_mul,det_mul]
    simp [L,U,I,Z]
  let S := fromBlocks I Z ((x-1) • I) I
  have detS : S.det=1 := by simp [S,I,Z]
  let M := fromBlocks (x • I) (-I) (-J) ((x-1) • I)
  let K₀ := (x*(x-1)) • I - J
  have mulblock : S*M*R=fromBlocks I (x • I) Z K₀ := by
    simp [S,M,R,K₀,I,Z,fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,smul_smul,
      mul_comm x (x-1),sub_eq_add_neg]
  have detM : M.det=K₀.det := by
    have heq := congrArg det mulblock
    rw [det_mul,det_mul,detR,detS,one_mul,mul_one,det_fromBlocks_zero₂₁] at heq
    simpa [I] using heq
  rw [companion,charpoly_reindex,eval_charpoly]
  convert detM using 2
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> by_cases h : i=j <;>
    simp [M,I,Z,Matrix.scalar,Matrix.diagonal_apply,Matrix.one_apply,h,sub_smul]

theorem companion_expected (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (hf : Quartic.force.eval ins=0) :
    (companion (forceMatrix ins)).charpoly =
      ProofProject.scalarHopfExpectedCharpoly 3 (Quartic.tau.eval ins) (Quartic.k.eval ins) := by
  apply Polynomial.funext
  intro x
  apply Complex.ofReal_injective
  have h := characteristic_factor ins hi hf (x:ℂ)
  rw [companion_eval]
  change Complex.ofRealHom _ = _
  rw [RingHom.map_det]
  convert h using 1
  · congr 1
    ext i j
    by_cases hij : i=j <;> simp [Matrix.map_apply,Matrix.one_apply,hij]
  · simp [ProofProject.scalarHopfExpectedCharpoly]
    ring_nf <;> simp

end KrylovAnalysis.Mixed
