module

public import ProofProject.SpectralLocalHopfShootingBase
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Eigenspace.Zero

@[expose] public section


/-!
# Generic simple real Hopf kernel

This module isolates the dimension-independent linear algebra needed after
the characteristic reduction: a simple complex root `i * omega` makes the
real kernel of `A^2 + omega^2` exactly the plane spanned by any nonzero real
Hopf pair.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The real quadratic Hopf kernel of a finite real matrix. -/
def spectralRealHopfKernel {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (omega : ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (aeval A.toLin' (X ^ 2 + C (omega ^ 2)))

theorem spectral_aeval_hopfQuadratic_apply
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) (omega : ℝ) (x : E) :
    aeval A (X ^ 2 + C (omega ^ 2)) x =
      A (A x) + omega ^ 2 • x := by
  simp [pow_two]
  rw [smul_smul]

/-- A real vector killed by `A² + omega²` maps injectively to the
positive-frequency eigenspace of the complexified matrix. -/
def spectralHopfKernelToComplexEigenspace
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (omega : ℝ) (homega : omega ≠ 0) :
    spectralRealHopfKernel A omega →ₗ[ℝ]
      Module.End.eigenspace
        (((A.map Complex.ofRealHom).toLin') :
          Module.End ℂ (Fin n → ℂ))
        ((omega : ℂ) * Complex.I) := by
  let AR : Module.End ℝ (Fin n → ℝ) := A.toLin'
  let AC : Module.End ℂ (Fin n → ℂ) :=
    (A.map Complex.ofRealHom).toLin'
  let phi : spectralRealHopfKernel A omega →ₗ[ℝ]
      (Fin n → ℂ) :=
    { toFun := fun x i ↦ ⟨x.1 i, -(omega⁻¹ * AR x.1 i)⟩
      map_add' := by
        intro x y
        funext i
        apply Complex.ext
        · simp [AR]
        · change -(omega⁻¹ * (AR (x.1 + y.1)) i) = _
          rw [map_add]
          simp
          ring
      map_smul' := by
        intro c x
        funext i
        apply Complex.ext
        · simp [AR]
        · change -(omega⁻¹ * (AR (c • x.1)) i) = _
          rw [map_smul]
          simp
          ring }
  have hAC_re (z : Fin n → ℂ) (i : Fin n) :
      (AC z i).re = AR (fun j ↦ (z j).re) i := by
    simp [AC, AR, Matrix.mulVec, dotProduct, Complex.mul_re]
  have hAC_im (z : Fin n → ℂ) (i : Fin n) :
      (AC z i).im = AR (fun j ↦ (z j).im) i := by
    simp [AC, AR, Matrix.mulVec, dotProduct, Complex.mul_im]
  have hphi (x : spectralRealHopfKernel A omega) :
      phi x ∈ Module.End.eigenspace AC ((omega : ℂ) * Complex.I) := by
    rw [Module.End.mem_eigenspace_iff]
    change AC (phi x) = ((omega : ℂ) * Complex.I) • phi x
    have hxquad : AR (AR x.1) + omega ^ 2 • x.1 = 0 := by
      simpa only [spectralRealHopfKernel,
        spectral_aeval_hopfQuadratic_apply,
        LinearMap.mem_ker] using x.2
    funext i
    apply Complex.ext
    · rw [hAC_re]
      simp [phi]
      field_simp [homega]
    · have hi := congrFun hxquad i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hi
      rw [hAC_im]
      have him : (fun j ↦ (phi x j).im) =
          -(omega⁻¹) • AR x.1 := by
        funext j
        simp [phi]
      rw [him, map_smul]
      simp [phi]
      have hAA : AR (AR x.1) i = -(omega ^ 2 * x.1 i) := by
        linarith
      rw [hAA]
      field_simp [homega]
  exact
    { toFun := fun x ↦ ⟨phi x, hphi x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact phi.map_add x y
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact phi.map_smul c x }

theorem spectralHopfKernelToComplexEigenspace_injective
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (omega : ℝ) (homega : omega ≠ 0) :
    Function.Injective
      (spectralHopfKernelToComplexEigenspace A omega homega) := by
  intro x y hxy
  apply Subtype.ext
  funext i
  have hi := congrArg
    (fun z : Module.End.eigenspace
      (((A.map Complex.ofRealHom).toLin') :
        Module.End ℂ (Fin n → ℂ))
      ((omega : ℂ) * Complex.I) ↦ z.1 i |>.re) hxy
  simpa [spectralHopfKernelToComplexEigenspace] using hi

/-- A nonzero derivative at the positive-frequency characteristic root
bounds its complex eigenspace by one complex dimension. -/
theorem spectral_hopfComplexEigenspace_finrank_le_one
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (omega : ℝ)
    (hsimple : Polynomial.eval ((omega : ℂ) * Complex.I)
      (derivative ((A.map Complex.ofRealHom).charpoly)) ≠ 0) :
    Module.finrank ℂ
      (Module.End.eigenspace
        (((A.map Complex.ofRealHom).toLin') :
          Module.End ℂ (Fin n → ℂ))
        ((omega : ℂ) * Complex.I)) ≤ 1 := by
  let AC : Module.End ℂ (Fin n → ℂ) :=
    (A.map Complex.ofRealHom).toLin'
  let mu : ℂ := (omega : ℂ) * Complex.I
  have hrootMultiplicity : AC.charpoly.rootMultiplicity mu ≤ 1 := by
    apply Nat.le_of_not_gt
    intro hgt
    have hcharpoly : AC.charpoly ≠ 0 := AC.charpoly_monic.ne_zero
    have hderivativeRoot : (derivative AC.charpoly).IsRoot mu :=
      ((one_lt_rootMultiplicity_iff_isRoot hcharpoly).mp hgt).2
    have hderivativeRoot' :
        (derivative ((A.map Complex.ofRealHom).charpoly)).IsRoot
          ((omega : ℂ) * Complex.I) := by
      simpa only [AC, mu, Matrix.charpoly_toLin'] using hderivativeRoot
    exact hsimple hderivativeRoot'
  exact (AC.finrank_eigenspace_le mu).trans hrootMultiplicity

/-- The real quadratic Hopf kernel has dimension at most two. -/
theorem spectralRealHopfKernel_finrank_le_two
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (omega : ℝ)
    (homega : omega ≠ 0)
    (hsimple : Polynomial.eval ((omega : ℂ) * Complex.I)
      (derivative ((A.map Complex.ofRealHom).charpoly)) ≠ 0) :
    Module.finrank ℝ (spectralRealHopfKernel A omega) ≤ 2 := by
  have hinj := spectralHopfKernelToComplexEigenspace_injective
    A omega homega
  have hle :=
    (spectralHopfKernelToComplexEigenspace A omega homega
      ).finrank_le_finrank_of_injective hinj
  rw [finrank_real_of_complex] at hle
  have hcomplex := spectral_hopfComplexEigenspace_finrank_le_one
    A omega hsimple
  omega

/-- Any nonzero real Hopf pair at nonzero frequency is linearly
independent. -/
theorem spectral_realHopfPair_linearIndependent
    {n : ℕ} {A : Module.End ℝ (Fin n → ℝ)} {omega : ℝ}
    (homega : omega ≠ 0) (u v : Fin n → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : A u = (-omega) • v)
    (hv : A v = omega • u) :
    LinearIndependent ℝ ![u, v] := by
  have hu0 : u ≠ 0 := by
    intro huzero
    have hvzero : v = 0 := by
      have h : (-omega) • v = 0 := by
        rw [← hu, huzero, map_zero]
      exact (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr homega)
    exact hnonzero.elim (fun h ↦ h huzero) (fun h ↦ h hvzero)
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hA := congrArg A hst
  rw [map_add, map_smul, map_smul, hu, hv, map_zero] at hA
  have hrotScaled : omega • (t • u - s • v) = 0 := by
    calc
      omega • (t • u - s • v) =
          s • ((-omega) • v) + t • (omega • u) := by module
      _ = 0 := hA
  have hrot : t • u - s • v = 0 :=
    (smul_eq_zero.mp hrotScaled).resolve_left homega
  have hcombo : (s ^ 2 + t ^ 2) • u = 0 := by
    calc
      (s ^ 2 + t ^ 2) • u =
          s • (s • u + t • v) + t • (t • u - s • v) := by module
      _ = 0 := by rw [hst, hrot]; simp
  have hsq : s ^ 2 + t ^ 2 = 0 :=
    (smul_eq_zero.mp hcombo).resolve_right hu0
  constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]

/-- Both vectors of a real Hopf pair lie in the real quadratic kernel. -/
theorem spectral_realHopfPair_mem_kernel
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (omega : ℝ)
    (u v : Fin n → ℝ)
    (hu : A.mulVec u = (-omega) • v)
    (hv : A.mulVec v = omega • u) :
    u ∈ spectralRealHopfKernel A omega ∧
      v ∈ spectralRealHopfKernel A omega := by
  let AL : Module.End ℝ (Fin n → ℝ) := A.toLin'
  have huA : AL u = (-omega) • v := by
    simpa only [AL, Matrix.toLin'_apply] using hu
  have hvA : AL v = omega • u := by
    simpa only [AL, Matrix.toLin'_apply] using hv
  constructor
  · change aeval AL (X ^ 2 + C (omega ^ 2)) u = 0
    rw [spectral_aeval_hopfQuadratic_apply, huA, map_smul, hvA]
    module
  · change aeval AL (X ^ 2 + C (omega ^ 2)) v = 0
    rw [spectral_aeval_hopfQuadratic_apply, hvA, map_smul, huA]
    module

/-- Any nonzero real Hopf pair spans the whole real quadratic kernel when
the positive-frequency characteristic root is simple. -/
theorem spectralRealHopfKernel_eq_span_of_pair
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (omega : ℝ)
    (homega : omega ≠ 0)
    (hsimple : Polynomial.eval ((omega : ℂ) * Complex.I)
      (derivative ((A.map Complex.ofRealHom).charpoly)) ≠ 0)
    (u v : Fin n → ℝ) (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : A.mulVec u = (-omega) • v)
    (hv : A.mulVec v = omega • u) :
    spectralRealHopfKernel A omega =
      Submodule.span ℝ ({u, v} : Set (Fin n → ℝ)) := by
  have hlin : LinearIndependent ℝ ![u, v] := by
    apply spectral_realHopfPair_linearIndependent
      (A := A.toLin') homega u v hnonzero
    · simpa only [Matrix.toLin'_apply] using hu
    · simpa only [Matrix.toLin'_apply] using hv
  obtain ⟨huKer, hvKer⟩ := spectral_realHopfPair_mem_kernel
    A omega u v hu hv
  have hspanle : Submodule.span ℝ ({u, v} : Set (Fin n → ℝ)) ≤
      spectralRealHopfKernel A omega := by
    apply Submodule.span_le.2
    intro x hx
    rcases hx with (rfl | hx)
    · exact huKer
    · simpa only [Set.mem_singleton_iff] using hx ▸ hvKer
  have hfinspan : Module.finrank ℝ
      (Submodule.span ℝ ({u, v} : Set (Fin n → ℝ))) = 2 := by
    rw [← Matrix.range_cons_cons_empty u v ![]]
    simpa using finrank_span_eq_card hlin
  symm
  apply Submodule.eq_of_le_of_finrank_le hspanle
  rw [hfinspan]
  exact spectralRealHopfKernel_finrank_le_two
    A omega homega hsimple

end

end ProofProject
