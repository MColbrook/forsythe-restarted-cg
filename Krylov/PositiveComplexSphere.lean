module
public import Krylov.PositiveComplexRunsContract
public import Krylov.PositiveComplexTransfer

@[expose] public section
noncomputable section
namespace ForsytheKrylov.PositiveComplexSphere
open ClassificationTarget PositiveComplexRunsContract MatrixOperator Matrix Filter
open scoped Topology
variable {n : ℕ}

private theorem length_pos {x : CVec n} (hx : x ≠ 0) : 0 < length x := by
  rw [←norm_embed,norm_pos_iff]
  exact fun h => hx (congrArg WithLp.ofLp h)

private theorem continuous_length : Continuous (@length n) :=
  (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ))).congr
    (fun x => norm_embed x)

private theorem transformed_ne {T : CMat n} (hT : IsUnit T) {x : CVec n} (hx : x≠0) :
    T.mulVec x ≠ 0 := fun h =>
  hx (Matrix.mulVec_injective_of_isUnit hT (h.trans (Matrix.mulVec_zero T).symm))

private theorem sphere_ne (x : Sphere n) : x.val ≠ 0 := by
  intro h
  simpa [h,length] using x.property

private theorem length_direction {x : CVec n} (hx : x≠0) : length (direction x)=1 := by
  rw [←norm_embed]
  change ‖(length x)⁻¹ • embed x‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (length_pos hx)),norm_embed,
    inv_mul_cancel₀ (length_pos hx).ne']

private theorem length_smul (r : ℝ) (x : CVec n) : length (r • x) = |r| * length x := by
  rw [←norm_embed,←norm_embed]
  change ‖r • embed x‖ = _
  rw [norm_smul,Real.norm_eq_abs]

private theorem normalized_action (T : CMat n) {x : CVec n} (hx : x≠0) :
    direction (T.mulVec (direction x)) = direction (T.mulVec x) := by
  simp only [direction,Matrix.mulVec_smul,length_smul,
    abs_of_pos (inv_pos.mpr (length_pos hx)),_root_.mul_inv_rev,inv_inv,smul_smul]
  rw [mul_assoc,mul_inv_cancel₀ (length_pos hx).ne',mul_one]

private theorem continuous_action {T : CMat n} (hT : IsUnit T) {x : CVec n} (hx : x≠0) :
    ContinuousAt (fun v => direction (T.mulVec v)) x := by
  have hc : Continuous T.mulVec := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  exact ((continuous_length.comp hc).continuousAt.inv₀
    (length_pos (transformed_ne hT hx)).ne').smul hc.continuousAt

private def onSphere (T : CMat n) (hT : IsUnit T) (x : Sphere n) : Sphere n :=
  ⟨direction (T.mulVec x.val),length_direction (transformed_ne hT (sphere_ne x))⟩

private theorem cancel_action {T S : CMat n} (hS : IsUnit S) (hTS : T*S=1)
    (x : Sphere n) : direction (T.mulVec (direction (S.mulVec x.val)))=x.val := by
  rw [normalized_action T (transformed_ne hS (sphere_ne x)),Matrix.mulVec_mulVec,hTS,
    Matrix.one_mulVec,direction,x.property,inv_one,one_smul]

private theorem onSphere_continuous (T : CMat n) (hT : IsUnit T) : Continuous (onSphere T hT) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (continuous_action hT (sphere_ne x)).comp continuous_subtype_val.continuousAt

private theorem cluster_unit (r : ℕ → CVec n) (hn : ∀ k,r k≠0) {z : CVec n}
    (h : z ∈ Cluster (fun k => direction (r k))) : length z=1 := by
  obtain ⟨φ,_,hz⟩ := h
  have t := continuous_length.continuousAt.tendsto.comp hz
  exact tendsto_nhds_unique t (by
    simpa only [Function.comp_def,length_direction (hn _)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)))

private theorem map_cluster (T : CMat n) (hT : IsUnit T) (v : ℕ → CVec n)
    (hn : ∀ k,v k ≠ 0) {y : CVec n} (hy : y ∈ Cluster (fun k => direction (v k))) :
    direction (T.mulVec y) ∈ Cluster (fun k => direction (T.mulVec (v k))) := by
  have hj : y ≠ 0 := sphere_ne ⟨y,cluster_unit v hn hy⟩
  obtain ⟨φ,hφ,ht⟩ := hy
  refine ⟨φ,hφ,?_⟩
  simpa only [Function.comp_def,normalized_action T (hn _)] using
    (continuous_action hT hj).tendsto.comp ht

theorem directionCorrespondence : DirectionCorrespondence := by
  intro n A hA S
  have hs := FixedMetric.sqrt_unit A hA
  have ht := (PositiveComplexTransfer.inverse_root A hA).1
  have hd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hs
  have ts := Matrix.nonsing_inv_mul S hd
  have st := Matrix.mul_nonsing_inv S hd
  let f : Sphere n ≃ₜ Sphere n :=
    { toFun := onSphere S hs
      invFun := onSphere S⁻¹ ht
      left_inv := fun x => Subtype.ext (cancel_action hs ts x)
      right_inv := fun x => Subtype.ext (cancel_action ht st x)
      continuous_toFun := onSphere_continuous S hs
      continuous_invFun := onSphere_continuous S⁻¹ ht }
  refine ⟨⟨f,fun _ => rfl,fun _ => rfl⟩,?_⟩
  intro r hn j
  let v := fun k => r (2*k+j)
  have nv (k) : v k ≠ 0 := hn _
  ext z
  constructor
  · intro hz
    have ns (k) := transformed_ne hs (nv k)
    have hu := cluster_unit (fun k => S.mulVec (v k)) ns hz
    have hi := map_cluster S⁻¹ ht (fun k => S.mulVec (v k)) ns hz
    refine ⟨direction (S⁻¹.mulVec z),?_,cancel_action ht st ⟨z,hu⟩⟩
    simpa only [Matrix.mulVec_mulVec,ts,Matrix.one_mulVec] using hi
  · rintro ⟨y,hy,rfl⟩
    exact map_cluster S hs v nv hy

#print axioms directionCorrespondence
end ForsytheKrylov.PositiveComplexSphere
