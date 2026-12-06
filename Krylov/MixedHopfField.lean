module
public import Krylov.MixedHopfBlock
public import Krylov.MixedForce

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed
open Matrix Quartic Filter
open scoped Topology

abbrev left (i : Fin 3) : Fin 6 := finSumFinEquiv (Sum.inl i : Fin 3 ⊕ Fin 3)
abbrev right (i : Fin 3) : Fin 6 := finSumFinEquiv (Sum.inr i : Fin 3 ⊕ Fin 3)
def posPart {K : Type*} (w : Fin 6 → K) (i : Fin 3) := w (left i)
def velPart {K : Type*} (w : Fin 6 → K) (i : Fin 3) := w (right i)
def combine {K : Type*} (p v : Fin 3 → K) (i : Fin 6) := Sum.elim p v (finSumFinEquiv.symm i)
@[simp] theorem combine_left {K : Type*} (p v : Fin 3 → K) (i : Fin 3) : combine p v (left i)=p i := by simp [combine,left]
@[simp] theorem combine_right {K : Type*} (p v : Fin 3 → K) (i : Fin 3) : combine p v (right i)=v i := by simp [combine,right]

theorem companion_mul {K : Type*} [CommRing K] (J : Matrix (Fin 3) (Fin 3) K) (w : Fin 6 → K) :
    (companion J).mulVec w = combine (velPart w) (J.mulVec (posPart w)+velPart w) := by
  unfold companion reindex
  simp only [Equiv.coe_fn_mk,submatrix_mulVec_equiv,fromBlocks_mulVec,zero_mulVec,one_mulVec,zero_add]
  rfl

theorem companion_visible (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (hf : force.eval ins=0) {ω : ℝ} (hω : 0<ω) (u v : Fin 6 → ℝ) (hn : u≠0 ∨ v≠0)
    (hu : (companion (forceMatrix ins)).mulVec u = (-ω) • v)
    (hv : (companion (forceMatrix ins)).mulVec v = ω • u) : u 0≠0 ∨ v 0≠0 := by
  let J := forceMatrix ins
  have ul (i) : velPart u i = -ω*posPart v i := by
    simpa only [companion_mul,combine_left,Pi.smul_apply,smul_eq_mul,posPart] using congrFun hu (left i)
  have vl (i) : velPart v i = ω*posPart u i := by
    simpa only [companion_mul,combine_left,Pi.smul_apply,smul_eq_mul,posPart] using congrFun hv (left i)
  have ur (i) : J.mulVec (posPart u) i+velPart u i= -ω*velPart v i := by
    simpa only [companion_mul,combine_right,Pi.add_apply,Pi.smul_apply,smul_eq_mul,velPart] using congrFun hu (right i)
  have vr (i) : J.mulVec (posPart v) i+velPart v i= ω*velPart u i := by
    simpa only [companion_mul,combine_right,Pi.add_apply,Pi.smul_apply,smul_eq_mul,velPart] using congrFun hv (right i)
  let z := fun i : Fin 3 => Complex.mk (posPart u i) (posPart v i)
  have nz : z≠0 := by
    intro eq
    have up (i) : posPart u i=0 := congrArg Complex.re (congrFun eq i)
    have vp (i) : posPart v i=0 := congrArg Complex.im (congrFun eq i)
    have uz : u=0 := by
      funext i
      obtain ⟨k,rfl⟩ := (finSumFinEquiv (m:=3) (n:=3)).surjective i
      cases k with
      | inl k => exact up k
      | inr k => exact (ul k).trans (by rw [vp,mul_zero]; rfl)
    have vz : v=0 := by
      funext i
      obtain ⟨k,rfl⟩ := (finSumFinEquiv (m:=3) (n:=3)).surjective i
      cases k with
      | inl k => exact vp k
      | inr k => exact (vl k).trans (by rw [up,mul_zero]; rfl)
    exact hn.elim (· uz) (· vz)
  let θ := Complex.mk (-ω^2) (-ω)
  have ev : (J.map Complex.ofReal).mulVec z=θ • z := by
    funext i
    apply Complex.ext
    · have eq := ur i
      rw [ul,vl] at eq
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,z,θ,Complex.mul_re] at eq ⊢
      linarith only [eq]
    · have eq := vr i
      rw [vl,ul] at eq
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,z,θ,Complex.mul_im] at eq ⊢
      linarith only [eq]
  have hx := eigenvector_first_ne_zero ins hi hf θ (neg_ne_zero.mpr hω.ne') z nz ev
  by_contra! h
  apply hx
  change Complex.mk (u 0) (v 0)=0
  rw [h.1,h.2]; rfl

def secondOrder (f k : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 6 → ℝ) : Fin 6 → ℝ :=
  combine (velPart y) (fun i => velPart y i+f (posPart y) i+k (posPart y) i*(velPart y 0)^2)

theorem secondOrder_fderiv (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (hf : force.eval ins=0) (k : (Fin 3 → ℝ) → Fin 3 → ℝ) (hk : DifferentiableAt ℝ k 0) :
    HasFDerivAt (secondOrder (physicalForce ins) k) (companion (forceMatrix ins)).toLin'.toContinuousLinearMap 0 := by
  let P : (Fin 6 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R:=ℝ) (left i))
  let V : (Fin 6 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R:=ℝ) (right i))
  let J := forceMatrix ins
  have hd := physicalForce_fderiv ins hi hf
  have state : HasFDerivAt (physicalForce ins) J.toLin'.toContinuousLinearMap 0 := by
    convert hd.1.hasFDerivAt using 1
    ext1 w
    exact (hd.2 w).symm
  have state' : HasFDerivAt (physicalForce ins) J.toLin'.toContinuousLinearMap (P 0) := by simpa using state
  have k' : HasFDerivAt k (fderiv ℝ k 0) (P 0) := by simpa using hk.hasFDerivAt
  have hF := state'.comp (0:Fin 6 → ℝ) P.hasFDerivAt
  have hK := k'.comp (0:Fin 6 → ℝ) P.hasFDerivAt
  let proj (i : Fin 3) := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i)
  let L := (companion (forceMatrix ins)).toLin'.toContinuousLinearMap
  have splitting : L = ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 6 => ℝ) i).comp L) := by ext; rfl
  change HasFDerivAt (fun y i => secondOrder (physicalForce ins) k y i) L 0
  rw [splitting]
  apply hasFDerivAt_pi.mpr
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=3) (n:=3)).surjective i
  cases j with
  | inl i =>
    convert (proj i).hasFDerivAt.comp 0 V.hasFDerivAt using 1
    · funext y; exact combine_left _ _ _
    · ext1 y
      exact congrFun (companion_mul J y) (left i) |>.trans (combine_left _ _ _)
  | inr i =>
    have vk := (proj 0).hasFDerivAt.comp 0 V.hasFDerivAt
    have vd := (proj i).hasFDerivAt.comp 0 V.hasFDerivAt
    have fd := (proj i).hasFDerivAt.comp 0 hF
    have kd := (proj i).hasFDerivAt.comp 0 hK
    convert (vd.add fd).add (kd.mul (vk.pow 2)) using 1
    · funext y; exact combine_right _ _ _
    · ext1 y
      change (companion J).mulVec y (right i) = _
      rw [companion_mul,combine_right]
      simp [proj,P,V,velPart,add_comm]
      rfl
end KrylovAnalysis.Mixed
