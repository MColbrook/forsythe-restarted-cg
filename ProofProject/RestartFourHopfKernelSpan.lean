module

public import ProofProject.RestartFourFullReturnFixedSpace
public import ProofProject.RestartFourHopfSimplicity
public import ProofProject.HopfShootingSpectralCriteria
public import ProofProject.HopfCrossingTransversality
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Eigenspace.Zero

@[expose] public section


/-!
# The certified restart-four Hopf kernel is a real two-plane

The pure real quadratic kernel injects into the positive-frequency complex
eigenspace.  Simplicity of that complex characteristic root therefore bounds
the real kernel by two dimensions.  Any nonzero real Hopf pair spans it, so
the exact fixed-space theorem supplies the span inclusion used by the Hopf
shooting gauges.
-/

namespace ProofProject

noncomputable section

open Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)

/-- The real kernel of the pure Hopf quadratic factor. -/
def restartFourHopfKernel
    (d : RestartFourAlgebraicData) : Submodule ℝ RestartFourState :=
  LinearMap.ker
    (aeval (restartFourScalarJacobian d d.qStar).toLin'
      (restartFourHopfFactor d.omegaStar))

/-- A real vector killed by `A² + omega²` determines a vector in the
`i omega` eigenspace of the complexification.  Its real part is the original
vector, so this map is injective when `omega ≠ 0`. -/
def restartFourHopfKernelToComplexEigenspace
    (d : RestartFourAlgebraicData) (homega : d.omegaStar ≠ 0) :
    restartFourHopfKernel d →ₗ[ℝ]
      Module.End.eigenspace
        (((restartFourScalarJacobian d d.qStar).map Complex.ofRealHom).toLin' :
          Module.End ℂ (Fin 7 → ℂ))
        ((d.omegaStar : ℂ) * Complex.I) := by
  let A : Module.End ℝ (Fin 7 → ℝ) :=
    (restartFourScalarJacobian d d.qStar).toLin'
  let AC : Module.End ℂ (Fin 7 → ℂ) :=
    ((restartFourScalarJacobian d d.qStar).map Complex.ofRealHom).toLin'
  let omega := d.omegaStar
  have homega' : omega ≠ 0 := by simpa only [omega] using homega
  let phi : restartFourHopfKernel d →ₗ[ℝ] (Fin 7 → ℂ) :=
    { toFun := fun x i =>
        ⟨x.1 i, -(omega⁻¹ * A x.1 i)⟩
      map_add' := by
        intro x y
        funext i
        apply Complex.ext
        · simp [A, omega]
        · change -(omega⁻¹ * (A (x.1 + y.1)) i) = _
          rw [map_add]
          simp
          ring
      map_smul' := by
        intro c x
        funext i
        apply Complex.ext
        · simp [A, omega]
        · change -(omega⁻¹ * (A (c • x.1)) i) = _
          rw [map_smul]
          simp
          ring }
  have hAC_re (z : Fin 7 → ℂ) (i : Fin 7) :
      (AC z i).re = A (fun j => (z j).re) i := by
    simp [AC, A, Matrix.mulVec, dotProduct, Complex.mul_re]
  have hAC_im (z : Fin 7 → ℂ) (i : Fin 7) :
      (AC z i).im = A (fun j => (z j).im) i := by
    simp [AC, A, Matrix.mulVec, dotProduct, Complex.mul_im]
  have hphi (x : restartFourHopfKernel d) :
      phi x ∈ Module.End.eigenspace AC ((omega : ℂ) * Complex.I) := by
    rw [Module.End.mem_eigenspace_iff]
    change AC (phi x) = ((omega : ℂ) * Complex.I) • phi x
    have hxquad : A (A x.1) + omega ^ 2 • x.1 = 0 := by
      simpa only [restartFourHopfKernel, restartFourHopfFactor,
        aeval_hopfQuadratic_apply, LinearMap.mem_ker] using x.2
    funext i
    apply Complex.ext
    · rw [hAC_re]
      simp [phi]
      field_simp [homega']
    · have hi := congrFun hxquad i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
      rw [hAC_im]
      have him : (fun j => (phi x j).im) = -(omega⁻¹) • A x.1 := by
        funext j
        simp [phi]
      rw [him, map_smul]
      simp [phi]
      have hAA : A (A x.1) i = -(omega ^ 2 * x.1 i) := by
        linarith
      rw [hAA]
      field_simp [homega']
  exact
    { toFun := fun x => ⟨phi x, hphi x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact phi.map_add x y
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact phi.map_smul c x }

/-- The preceding complex-eigenspace map remembers the real part and hence
is injective. -/
theorem restartFourHopfKernelToComplexEigenspace_injective
    (d : RestartFourAlgebraicData) (homega : d.omegaStar ≠ 0) :
    Function.Injective (restartFourHopfKernelToComplexEigenspace d homega) := by
  intro x y hxy
  apply Subtype.ext
  funext i
  have hi := congrArg
    (fun z :
      Module.End.eigenspace
        (((restartFourScalarJacobian d d.qStar).map Complex.ofRealHom).toLin' :
          Module.End ℂ (Fin 7 → ℂ))
        ((d.omegaStar : ℂ) * Complex.I) => z.1 i |>.re) hxy
  simpa [restartFourHopfKernelToComplexEigenspace] using hi

/-- Simplicity of the positive-frequency characteristic root bounds its
complex eigenspace by one complex dimension. -/
theorem restartFour_hopfComplexEigenspace_finrank_le_one
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    Module.finrank ℂ
      (Module.End.eigenspace
        (((restartFourScalarJacobian d d.qStar).map Complex.ofRealHom).toLin' :
          Module.End ℂ (Fin 7 → ℂ))
        ((d.omegaStar : ℂ) * Complex.I)) ≤ 1 := by
  let AC : Module.End ℂ (Fin 7 → ℂ) :=
    ((restartFourScalarJacobian d d.qStar).map Complex.ofRealHom).toLin'
  let mu : ℂ := (d.omegaStar : ℂ) * Complex.I
  have hrootMultiplicity : AC.charpoly.rootMultiplicity mu ≤ 1 := by
    apply Nat.le_of_not_gt
    intro hgt
    have hcharpoly : AC.charpoly ≠ 0 := AC.charpoly_monic.ne_zero
    have hderivativeRoot : (derivative AC.charpoly).IsRoot mu :=
      ((one_lt_rootMultiplicity_iff_isRoot hcharpoly).mp hgt).2
    have hderivativeRoot' :
        (derivative
          (((restartFourScalarJacobian d d.qStar).map
            Complex.ofRealHom).charpoly)).IsRoot
          ((d.omegaStar : ℂ) * Complex.I) := by
      simpa only [AC, mu, Matrix.charpoly_toLin'] using hderivativeRoot
    exact restartFourScalarJacobian_hopfRoot_derivative_ne_zero hd hderivativeRoot'
  exact (AC.finrank_eigenspace_le mu).trans hrootMultiplicity

/-- The real pure-Hopf quadratic kernel has dimension at most two. -/
theorem restartFourHopfKernel_finrank_le_two
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    Module.finrank ℝ (restartFourHopfKernel d) ≤ 2 := by
  have homega0 : d.omegaStar ≠ 0 := ne_of_gt (restartFourOmegaStar_pos hd)
  have hinj := restartFourHopfKernelToComplexEigenspace_injective d homega0
  have hle :=
    (restartFourHopfKernelToComplexEigenspace d homega0).finrank_le_finrank_of_injective hinj
  rw [finrank_real_of_complex] at hle
  have hcomplex := restartFour_hopfComplexEigenspace_finrank_le_one hd
  omega

/-- Any nonzero real Hopf pair at nonzero frequency is linearly
independent. -/
theorem realHopfPair_linearIndependent
    {A : Module.End ℝ RestartFourState} {omega : ℝ}
    (homega : omega ≠ 0) (u v : RestartFourState)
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
    exact hnonzero.elim (fun h => h huzero) (fun h => h hvzero)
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

/-- The vectors in a real Hopf pair lie in the pure quadratic kernel. -/
theorem realHopfPair_mem_restartFourHopfKernel
    {d : RestartFourAlgebraicData} (u v : RestartFourState)
    (hu : (restartFourScalarJacobian d d.qStar).mulVec u =
      (-d.omegaStar) • v)
    (hv : (restartFourScalarJacobian d d.qStar).mulVec v =
      d.omegaStar • u) :
    u ∈ restartFourHopfKernel d ∧ v ∈ restartFourHopfKernel d := by
  let A : Module.End ℝ RestartFourState :=
    (restartFourScalarJacobian d d.qStar).toLin'
  have huA : A u = (-d.omegaStar) • v := by
    simpa only [A, Matrix.toLin'_apply] using hu
  have hvA : A v = d.omegaStar • u := by
    simpa only [A, Matrix.toLin'_apply] using hv
  constructor
  · change aeval A (restartFourHopfFactor d.omegaStar) u = 0
    rw [restartFourHopfFactor, aeval_hopfQuadratic_apply, huA, map_smul, hvA]
    module
  · change aeval A (restartFourHopfFactor d.omegaStar) v = 0
    rw [restartFourHopfFactor, aeval_hopfQuadratic_apply, hvA, map_smul, huA]
    module

/-- Every nonzero real Hopf pair supplied by the certificate spans the
entire real quadratic Hopf kernel. -/
theorem restartFourHopfKernel_eq_span_of_realHopfPair
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (u v : RestartFourState)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : (restartFourScalarJacobian d d.qStar).mulVec u =
      (-d.omegaStar) • v)
    (hv : (restartFourScalarJacobian d d.qStar).mulVec v =
      d.omegaStar • u) :
    restartFourHopfKernel d = Submodule.span ℝ ({u, v} : Set RestartFourState) := by
  let A : Module.End ℝ RestartFourState :=
    (restartFourScalarJacobian d d.qStar).toLin'
  have hlin : LinearIndependent ℝ ![u, v] := by
    apply realHopfPair_linearIndependent (A := A) (omega := d.omegaStar)
      (ne_of_gt (restartFourOmegaStar_pos hd)) u v hnonzero
    · simpa only [A, Matrix.toLin'_apply] using hu
    · simpa only [A, Matrix.toLin'_apply] using hv
  obtain ⟨huKer, hvKer⟩ := realHopfPair_mem_restartFourHopfKernel u v hu hv
  have hspanle :
      Submodule.span ℝ ({u, v} : Set RestartFourState) ≤
        restartFourHopfKernel d := by
    apply Submodule.span_le.2
    intro x hx
    rcases hx with (rfl | hx)
    · exact huKer
    · simpa only [Set.mem_singleton_iff] using hx ▸ hvKer
  have hfinspan :
      Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set RestartFourState)) = 2 := by
    rw [← Matrix.range_cons_cons_empty u v ![]]
    simpa using finrank_span_eq_card hlin
  symm
  apply Submodule.eq_of_le_of_finrank_le hspanle
  rw [hfinspan]
  exact restartFourHopfKernel_finrank_le_two hd

/-- Fixed vectors of the certified full return lie in the span of any
certified nonzero real Hopf pair.  This is stated in the exact `(R - I)z = 0`
form consumed by the shooting-gauge criterion. -/
theorem restartFourCertifiedFullReturn_fixed_le_span_of_realHopfPair
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (u v : RestartFourState)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : (restartFourScalarJacobian d d.qStar).mulVec u =
      (-d.omegaStar) • v)
    (hv : (restartFourScalarJacobian d d.qStar).mulVec v =
      d.omegaStar • u) :
    ∀ z : RestartFourState,
      (restartFourCertifiedFullReturn d hd - 1) z = 0 →
        z ∈ Submodule.span ℝ ({u, v} : Set RestartFourState) := by
  intro z hz
  have hzfix : restartFourCertifiedFullReturn d hd z = z := by
    change restartFourCertifiedFullReturn d hd z - z = 0 at hz
    exact sub_eq_zero.mp hz
  have hzker : z ∈ restartFourHopfKernel d := by
    exact (restartFourCertifiedFullReturn_fixed_iff_hopfKernel hd z).mp hzfix
  rw [restartFourHopfKernel_eq_span_of_realHopfPair hd u v hnonzero hu hv] at hzker
  exact hzker

/-- Euclidean dot product against a fixed vector, viewed as a continuous
linear functional on the finite product equipped with its standard product
norm.  This avoids changing the ambient norm to a `PiLp 2` norm merely to
obtain inner-product gauges. -/
def finitePiDotSL {n : Type} [Fintype n] (u : n → ℝ) :
    (n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ u)

@[simp]
theorem finitePiDotSL_apply {n : Type} [Fintype n]
    (u z : n → ℝ) :
    finitePiDotSL u z = u ⬝ᵥ z := by
  simp [finitePiDotSL]

/-- Dot-product gauges separate every fixed space contained in a span of
two vectors, with no inner-product-space instance required on the ambient
finite product norm. -/
theorem hopfGaugesSeparateFixedSpace_finitePiDot_of_le_span_pair
    {n : Type} [Fintype n]
    (R : (n → ℝ) →L[ℝ] (n → ℝ)) (u v : n → ℝ)
    (hfixed : ∀ z : n → ℝ, (R - 1) z = 0 →
      z ∈ Submodule.span ℝ ({u, v} : Set (n → ℝ))) :
    HopfGaugesSeparateFixedSpace R (finitePiDotSL u) (finitePiDotSL v) := by
  intro z hz hzu hzv
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hfixed z hz)
  change u ⬝ᵥ z = 0 at hzu
  change v ⬝ᵥ z = 0 at hzv
  apply dotProduct_self_eq_zero.mp
  nth_rewrite 1 [← hab]
  simp [hzu, hzv]

/-- Euclidean dot-product gauges against a certified real Hopf pair
separate the complete fixed space of the certified full return. -/
theorem restartFourCertifiedFullReturn_hopfGaugesSeparate_of_realHopfPair
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (u v : RestartFourState)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : (restartFourScalarJacobian d d.qStar).mulVec u =
      (-d.omegaStar) • v)
    (hv : (restartFourScalarJacobian d d.qStar).mulVec v =
      d.omegaStar • u) :
    HopfGaugesSeparateFixedSpace
      (restartFourCertifiedFullReturn d hd) (finitePiDotSL u) (finitePiDotSL v) := by
  apply hopfGaugesSeparateFixedSpace_finitePiDot_of_le_span_pair
  exact restartFourCertifiedFullReturn_fixed_le_span_of_realHopfPair
    hd u v hnonzero hu hv

/-- A visible certified Hopf pair simultaneously supplies the exact
fixed-space spanning property and separating inner-product gauges. -/
theorem restartFour_exists_visible_hopfPair_spanning_fixedSpace
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∃ u v : RestartFourState,
      (u ≠ 0 ∨ v ≠ 0) ∧
      (u 0 ≠ 0 ∨ v 0 ≠ 0) ∧
      (restartFourScalarJacobian d d.qStar).mulVec u =
        (-d.omegaStar) • v ∧
      (restartFourScalarJacobian d d.qStar).mulVec v =
        d.omegaStar • u ∧
      (∀ z : RestartFourState,
        (restartFourCertifiedFullReturn d hd - 1) z = 0 →
          z ∈ Submodule.span ℝ ({u, v} : Set RestartFourState)) ∧
      HopfGaugesSeparateFixedSpace
        (restartFourCertifiedFullReturn d hd) (finitePiDotSL u) (finitePiDotSL v) := by
  obtain ⟨u, v, hnonzero, hu, hv, hvis⟩ :=
    restartFour_exists_visible_real_hopf_eigenpair hd
  refine ⟨u, v, hnonzero, hvis, hu, hv, ?_, ?_⟩
  · exact restartFourCertifiedFullReturn_fixed_le_span_of_realHopfPair
      hd u v hnonzero hu hv
  · exact restartFourCertifiedFullReturn_hopfGaugesSeparate_of_realHopfPair
      hd u v hnonzero hu hv

/-! ## Semisimplicity of the unit return multiplier -/

/-- Product of the four real spectral factors complementary to the pure
Hopf factor. -/
def restartFourNonHopfFactor (omega : ℝ) : Polynomial ℝ :=
  restartFourMinusOneFactor *
    (restartFourOneFactor *
      (restartFourTwoFactor * restartFourShiftedHopfFactor omega))

/-- The pure Hopf factor is coprime to the product of all four complementary
spectral factors. -/
theorem restartFourHopfFactor_coprime_nonHopfFactor
    (omega : ℝ) (homega : omega ≠ 0) :
    IsCoprime (restartFourHopfFactor omega)
      (restartFourNonHopfFactor omega) := by
  have hHopfDvdAfterMinus :
      restartFourHopfFactor omega ∣ restartFourAfterMinusFactor omega := by
    refine ⟨restartFourOneFactor * restartFourTwoFactor *
      restartFourShiftedHopfFactor omega, ?_⟩
    unfold restartFourAfterMinusFactor
    ring
  have hHopfDvdAfterOne :
      restartFourHopfFactor omega ∣ restartFourAfterOneFactor omega := by
    refine ⟨restartFourTwoFactor * restartFourShiftedHopfFactor omega, ?_⟩
    unfold restartFourAfterOneFactor
    ring
  have hHopfDvdQuadratics :
      restartFourHopfFactor omega ∣ restartFourQuadraticFactors omega := by
    exact dvd_mul_right _ _
  have hMinus :
      IsCoprime (restartFourHopfFactor omega) restartFourMinusOneFactor :=
    ((restartFourMinusOneFactor_coprime_afterMinus omega).mono
      (dvd_refl _) hHopfDvdAfterMinus).symm
  have hOne :
      IsCoprime (restartFourHopfFactor omega) restartFourOneFactor :=
    ((restartFourOneFactor_coprime_afterOne omega homega).mono
      (dvd_refl _) hHopfDvdAfterOne).symm
  have hTwo :
      IsCoprime (restartFourHopfFactor omega) restartFourTwoFactor :=
    ((restartFourTwoFactor_coprime_quadratics omega).mono
      (dvd_refl _) hHopfDvdQuadratics).symm
  unfold restartFourNonHopfFactor
  exact hMinus.mul_right
    (hOne.mul_right
      (hTwo.mul_right
        (restartFourHopfFactor_coprime_shiftedHopfFactor omega)))

/-- Polynomial divisibility transports an annihilation equation. -/
theorem aeval_apply_eq_zero_of_dvd
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) {P Q : Polynomial ℝ}
    (hPQ : P ∣ Q) (x : E) (hx : aeval A P x = 0) :
    aeval A Q x = 0 := by
  obtain ⟨S, rfl⟩ := hPQ
  exact aeval_mul_apply_eq_zero_of_left A P S x hx

/-- The complementary product kills each of its four spectral summands. -/
theorem restartFourNonHopfFactor_kills_each
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) (omega : ℝ)
    (xMinus xOne xTwo xShift : E)
    (hxMinus : aeval A restartFourMinusOneFactor xMinus = 0)
    (hxOne : aeval A restartFourOneFactor xOne = 0)
    (hxTwo : aeval A restartFourTwoFactor xTwo = 0)
    (hxShift : aeval A (restartFourShiftedHopfFactor omega) xShift = 0) :
    aeval A (restartFourNonHopfFactor omega) xMinus = 0 ∧
    aeval A (restartFourNonHopfFactor omega) xOne = 0 ∧
    aeval A (restartFourNonHopfFactor omega) xTwo = 0 ∧
    aeval A (restartFourNonHopfFactor omega) xShift = 0 := by
  have hMinusDvd :
      restartFourMinusOneFactor ∣ restartFourNonHopfFactor omega := by
    refine ⟨restartFourOneFactor *
      (restartFourTwoFactor * restartFourShiftedHopfFactor omega), ?_⟩
    rfl
  have hOneDvd :
      restartFourOneFactor ∣ restartFourNonHopfFactor omega := by
    refine ⟨restartFourMinusOneFactor *
      (restartFourTwoFactor * restartFourShiftedHopfFactor omega), ?_⟩
    unfold restartFourNonHopfFactor
    ring
  have hTwoDvd :
      restartFourTwoFactor ∣ restartFourNonHopfFactor omega := by
    refine ⟨restartFourMinusOneFactor * restartFourOneFactor *
      restartFourShiftedHopfFactor omega, ?_⟩
    unfold restartFourNonHopfFactor
    ring
  have hShiftDvd :
      restartFourShiftedHopfFactor omega ∣ restartFourNonHopfFactor omega := by
    refine ⟨restartFourMinusOneFactor * restartFourOneFactor *
      restartFourTwoFactor, ?_⟩
    unfold restartFourNonHopfFactor
    ring
  exact ⟨aeval_apply_eq_zero_of_dvd A hMinusDvd xMinus hxMinus,
    aeval_apply_eq_zero_of_dvd A hOneDvd xOne hxOne,
    aeval_apply_eq_zero_of_dvd A hTwoDvd xTwo hxTwo,
    aeval_apply_eq_zero_of_dvd A hShiftDvd xShift hxShift⟩

/-- Exact certified-return action on a real eigendirection of the scalar
Jacobian. -/
theorem restartFourCertifiedFullReturn_eigenvector
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (c : ℝ) (x : RestartFourState)
    (hx : (restartFourScalarJacobian d d.qStar).toLin' x = c • x) :
    restartFourCertifiedFullReturn d hd x =
      Real.exp (hopfBasePeriod d.omegaStar * c) • x := by
  unfold restartFourCertifiedFullReturn
  apply fullStepReturnLinearization_eigenvector
  rw [restartFourCertifiedCenteredField_state_fderiv hd]
  exact hx

/-- Exact certified-return action on the shifted Hopf quadratic kernel. -/
theorem restartFourCertifiedFullReturn_shiftedHopfKernel
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourState)
    (hx : aeval (restartFourScalarJacobian d d.qStar).toLin'
      (restartFourShiftedHopfFactor d.omegaStar) x = 0) :
    restartFourCertifiedFullReturn d hd x =
      Real.exp (hopfBasePeriod d.omegaStar) • x := by
  unfold restartFourCertifiedFullReturn
  apply fullStepReturnLinearization_eq_exp_smul_of_shiftedHopfQuadratic
    (omega := d.omegaStar)
    (A := (restartFourScalarJacobian d d.qStar).toLin')
  · exact restartFourOmegaStar_pos hd
  · exact restartFourCertifiedCenteredField_state_fderiv hd
  · simpa only [restartFourShiftedHopfFactor] using hx

/-- A vector lying both in the range of `R - I` and in the pure Hopf
quadratic kernel is zero. -/
theorem restartFourCertifiedFullReturn_range_sub_one_inter_hopfKernel_eq_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {y : RestartFourState}
    (hyRange : y ∈ LinearMap.range
      (restartFourCertifiedFullReturn d hd - 1).toLinearMap)
    (hyHopf : y ∈ restartFourHopfKernel d) :
    y = 0 := by
  let A : Module.End ℝ RestartFourState :=
    (restartFourScalarJacobian d d.qStar).toLin'
  let R := restartFourCertifiedFullReturn d hd
  let T := hopfBasePeriod d.omegaStar
  obtain ⟨x, hxRange⟩ := hyRange
  change R x - x = y at hxRange
  obtain ⟨xMinus, xOne, xTwo, xHopf, xShift, hxDecomp,
      hxMinus, hxOne, hxTwo, hxHopf, hxShift⟩ :=
    restartFour_exists_five_kernel_decomposition hd x
  change aeval A restartFourMinusOneFactor xMinus = 0 at hxMinus
  change aeval A restartFourOneFactor xOne = 0 at hxOne
  change aeval A restartFourTwoFactor xTwo = 0 at hxTwo
  change aeval A (restartFourHopfFactor d.omegaStar) xHopf = 0 at hxHopf
  change aeval A (restartFourShiftedHopfFactor d.omegaStar) xShift = 0 at hxShift
  have hMinusFactor : restartFourMinusOneFactor = X - C (-1 : ℝ) := by
    simp [restartFourMinusOneFactor]
  have hAMinus : A xMinus = (-1 : ℝ) • xMinus := by
    rw [hMinusFactor] at hxMinus
    rw [aeval_X_sub_C_apply] at hxMinus
    exact sub_eq_zero.mp hxMinus
  have hAOne : A xOne = (1 : ℝ) • xOne := by
    unfold restartFourOneFactor at hxOne
    rw [aeval_X_sub_C_apply] at hxOne
    exact sub_eq_zero.mp hxOne
  have hATwo : A xTwo = (2 : ℝ) • xTwo := by
    unfold restartFourTwoFactor at hxTwo
    rw [aeval_X_sub_C_apply] at hxTwo
    exact sub_eq_zero.mp hxTwo
  have hRMinus : R xMinus = Real.exp (T * (-1 : ℝ)) • xMinus := by
    simpa only [R, T, A] using
      restartFourCertifiedFullReturn_eigenvector hd (-1) xMinus hAMinus
  have hROne : R xOne = Real.exp (T * (1 : ℝ)) • xOne := by
    simpa only [R, T, A] using
      restartFourCertifiedFullReturn_eigenvector hd 1 xOne hAOne
  have hRTwo : R xTwo = Real.exp (T * (2 : ℝ)) • xTwo := by
    simpa only [R, T, A] using
      restartFourCertifiedFullReturn_eigenvector hd 2 xTwo hATwo
  have hRHopf : R xHopf = xHopf := by
    apply (restartFourCertifiedFullReturn_fixed_iff_hopfKernel hd xHopf).mpr
    simpa only [R, A] using hxHopf
  have hRShift : R xShift = Real.exp T • xShift := by
    simpa only [R, T, A] using
      restartFourCertifiedFullReturn_shiftedHopfKernel hd xShift hxShift
  have hRsub :
      R x - x =
        (Real.exp (T * (-1 : ℝ)) - 1) • xMinus +
        (Real.exp (T * (1 : ℝ)) - 1) • xOne +
        (Real.exp (T * (2 : ℝ)) - 1) • xTwo +
        (Real.exp T - 1) • xShift := by
    rw [hxDecomp, map_add, map_add, map_add, map_add,
      hRMinus, hROne, hRTwo, hRHopf, hRShift]
    module
  obtain ⟨hxMinusNonHopf, hxOneNonHopf, hxTwoNonHopf, hxShiftNonHopf⟩ :=
    restartFourNonHopfFactor_kills_each A d.omegaStar
      xMinus xOne xTwo xShift hxMinus hxOne hxTwo hxShift
  have hyNonHopf :
      aeval A (restartFourNonHopfFactor d.omegaStar) y = 0 := by
    rw [← hxRange, hRsub]
    simp [hxMinusNonHopf, hxOneNonHopf, hxTwoNonHopf, hxShiftNonHopf]
  have hyHopf' : aeval A (restartFourHopfFactor d.omegaStar) y = 0 := by
    simpa only [restartFourHopfKernel, LinearMap.mem_ker, A] using hyHopf
  exact eq_zero_of_coprime_aeval_eq_zero A
    (restartFourHopfFactor_coprime_nonHopfFactor d.omegaStar
      (ne_of_gt (restartFourOmegaStar_pos hd))) hyHopf' hyNonHopf

/-- The unit multiplier of the certified full return is semisimple: the
range of `R - I` is disjoint from its complete fixed (pure Hopf) space. -/
theorem restartFourCertifiedFullReturn_range_sub_one_disjoint_hopfKernel
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    Disjoint
      (LinearMap.range
        (restartFourCertifiedFullReturn d hd - 1).toLinearMap)
      (restartFourHopfKernel d) := by
  rw [Submodule.disjoint_def]
  intro y hyRange hyHopf
  exact restartFourCertifiedFullReturn_range_sub_one_inter_hopfKernel_eq_zero
    hd hyRange hyHopf

/-- Coefficients in a certified real Hopf pair are separated modulo the
range of `R-I`, in the exact interface consumed by the crossing-based
shooting transversality theorem. -/
theorem restartFourCertifiedFullReturn_hopfPlaneCoefficientsSeparateRange
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (u v : RestartFourState)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : (restartFourScalarJacobian d d.qStar).mulVec u =
      (-d.omegaStar) • v)
    (hv : (restartFourScalarJacobian d d.qStar).mulVec v =
      d.omegaStar • u) :
    HopfPlaneCoefficientsSeparateRange
      (restartFourCertifiedFullReturn d hd) u v := by
  apply hopfPlaneCoefficientsSeparateRange_of_disjoint
  · intro z hzSpan hzRange
    apply restartFourCertifiedFullReturn_range_sub_one_inter_hopfKernel_eq_zero
      hd hzRange
    rw [restartFourHopfKernel_eq_span_of_realHopfPair
      hd u v hnonzero hu hv]
    exact hzSpan
  · exact LinearIndependent.pair_iff.mp
      (realHopfPair_linearIndependent
        (A := (restartFourScalarJacobian d d.qStar).toLin')
        (omega := d.omegaStar)
        (ne_of_gt (restartFourOmegaStar_pos hd)) u v hnonzero
        (by simpa only [Matrix.toLin'_apply] using hu)
        (by simpa only [Matrix.toLin'_apply] using hv))

end

end ProofProject
