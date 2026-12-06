module
public import Krylov.SingularRange
public import Krylov.HermitianTwo

/-! Least-squares termination and parity convergence in the presence of a nullspace. -/
@[expose] public section
noncomputable section
open Filter WithLp
open scoped Topology InnerProductSpace
namespace ForsytheKrylov.SingularRange
open MatrixOperator ClassificationTarget

def LeastOrParities {n : ℕ} (A : CMat n) (b : CVec n) (x : ℕ → CVec n) :=
  (∃ k, ∀ z, length (residual A b (x k)) ≤ length (residual A b z)) ∨
  ∀ j : Fin 2, ∃ v, Tendsto (fun k => direction (residual A b (x (2*k+j.val)))) atTop (𝓝 v)

private theorem direction_embed {n} (v : CVec n) :
    direction v = ofLp (NormalProjection.unitVector (embed v)) := by
  unfold direction NormalProjection.unitVector
  rw [norm_embed]
  rfl

theorem complete {n s : ℕ} (A : CMat n) (b : CVec n) (x : ℕ → CVec n)
    (hA : A.IsHermitian) (hs : SignedParity s) (hm : mrRun s A b x) : LeastOrParities A b x := by
  classical
  by_cases hz : ∃ k, residual A b (x k) = 0
  · obtain ⟨k,hk⟩ := hz
    exact Or.inl ⟨k,fun z => by rw [hk,← norm_embed,← norm_embed]; simp [embed]⟩
  let T := op A
  let r := fun k => embed (residual A b (x k))
  let P := T.toLinearMap.range.starProjection
  let c := r 0 - P (r 0)
  let y := fun k => P (r k)
  have hc : c ∈ T.toLinearMap.rangeᗮ := T.toLinearMap.range.sub_starProjection_mem_orthogonal _
  have hy (k) : y k ∈ T.toLinearMap.range := (T.toLinearMap.range.orthogonalProjectionOnto _).property
  obtain ⟨p,hp⟩ := MatrixOperator.run A b x hm (not_exists.mp hz)
  obtain ⟨hdec,hker,hr,hmono⟩ := reduction T (selfAdjoint hA) s r p hp
  change ∀ k, r k = c+y k at hdec
  by_cases hs0 : ∃ k, y k = 0
  · obtain ⟨k,hk⟩ := hs0
    have he : r k = c := by rw [hdec k,hk,add_zero]
    refine Or.inl ⟨k,fun z => ?_⟩
    let v := T (embed (x k-z))
    have hv : v ∈ T.toLinearMap.range := LinearMap.mem_range_self _ _
    have hsum : embed (residual A b z) = r k+v := by
      apply WithLp.ofLp_injective
      change b-A.mulVec z = b-A.mulVec (x k)+A.mulVec (x k-z)
      rw [Matrix.mulVec_sub]; abel
    rw [← norm_embed,← norm_embed]
    change ‖r k‖ ≤ _
    rw [hsum,he]
    have e : ‖c+v‖^2=‖c‖^2+‖v‖^2 := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero c v
        ((T.toLinearMap.range.mem_orthogonal' c).mp hc _ hv)
    nlinarith [norm_nonneg c,norm_nonneg (c+v),sq_nonneg ‖v‖]
  obtain hpar := range_parities T (selfAdjoint hA) s hs y p hr (hy 0) (not_exists.mp hs0)
  refine Or.inr (fun j => ?_)
  obtain ⟨v,hv⟩ := hpar j
  have hemb {w : Space n} (hw : Tendsto (fun k => NormalProjection.unitVector (r (2*k+j.val))) atTop (𝓝 w)) :
      ∃ u, Tendsto (fun k => direction (residual A b (x (2*k+j.val)))) atTop (𝓝 u) := by
    refine ⟨ofLp w,?_⟩
    simpa only [direction_embed,Function.comp_def,r] using (PiLp.continuous_ofLp 2 _).continuousAt.tendsto.comp hw
  by_cases hc0 : c = 0
  · apply hemb
    simpa only [fun k => (hdec k).trans (by rw [hc0,zero_add])] using hv
  let a := ⨅ k, ‖y k‖
  have ha : Tendsto (fun k => ‖y k‖) atTop (𝓝 a) :=
    tendsto_atTop_ciInf hmono ⟨0,fun z ⟨k,hk⟩ => hk ▸ norm_nonneg _⟩
  have hj : Tendsto (fun k : ℕ => 2*k+j.val) atTop atTop :=
    (strictMono_nat_of_lt_succ fun k => by omega).tendsto_atTop
  have hrec (k) : (‖y k‖ : ℂ) • NormalProjection.unitVector (y k) = y k := by
    have hn := norm_ne_zero_iff.mpr (not_exists.mp hs0 k)
    simp [NormalProjection.unitVector,smul_smul,hn]
  have hw : Tendsto (fun k => y (2*k+j.val)) atTop (𝓝 ((a:ℂ) • v)) := by
    simpa only [Function.comp_def,hrec] using (Complex.continuous_ofReal.continuousAt.tendsto.comp (ha.comp hj)).smul hv
  have hmem : (a:ℂ) • v ∈ T.toLinearMap.range :=
    T.toLinearMap.range.closed_of_finiteDimensional.mem_of_tendsto hw (Eventually.of_forall fun _ => hy _)
  have hnon : c+(a:ℂ) • v ≠ 0 := by
    intro h
    have hcr : c ∈ T.toLinearMap.range := by
      have he : c = -((a:ℂ) • v) := eq_neg_of_add_eq_zero_left h
      rw [he]; exact T.toLinearMap.range.neg_mem hmem
    exact hc0 (T.toLinearMap.range.orthogonal_disjoint.le_bot ⟨hcr,hc⟩)
  have hraw : Tendsto (fun k => r (2*k+j.val)) atTop (𝓝 (c+(a:ℂ) • v)) := by
    simpa only [hdec] using hw.const_add c
  apply hemb
  have hunit : ContinuousAt (NormalProjection.unitVector (E := Space n)) (c+(a:ℂ) • v) :=
    (Complex.continuous_ofReal.continuousAt.comp
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hnon))).smul continuousAt_id
  exact hunit.tendsto.comp hraw

end ForsytheKrylov.SingularRange
