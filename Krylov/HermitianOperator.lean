module
public import Krylov.SpectralSigned

/-! Active eigenspaces for the residuals of a self-adjoint operator. -/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped BigOperators Topology InnerProductSpace
namespace ForsytheKrylov.HermitianOperator
open NormalSpectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]
attribute [local instance] NormalSpectral.finiteSpectrum NormalSpectral.finiteActive

theorem sum_active {M : Type*} [AddCommMonoid M] (A : E →L[ℂ] E) (hA : IsStarNormal A)
    (v : E) (f : spectrum ℂ A → M) (hf : ∀ z, projection A hA z v = 0 → f z = 0) :
    ∑ i : Active A hA v, f i.val = ∑ z : spectrum ℂ A, f z := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype (fun z => projection A hA z v ≠ 0) f
  have hz : ∑ i : {z : spectrum ℂ A // ¬ projection A hA z v ≠ 0}, f i.val = 0 :=
    Finset.sum_eq_zero fun i _ => hf i.val (Classical.not_not.mp i.property)
  rw [hz,add_zero] at h
  convert! h using 1

theorem real_node (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (z : spectrum ℂ A) :
    ((z.val.re : ℝ) : ℂ) = z.val := hA.spectrumRestricts.rightInvOn z.property

theorem projected_eigenvector (A : E →L[ℂ] E) (hA : IsStarNormal A)
    (z : spectrum ℂ A) (v : E) :
    A (projection A hA z v) = (z : ℂ) • projection A hA z v := by
  let idS := (ContinuousMap.id ℂ).restrict (spectrum ℂ A)
  have hid : cfcHom hA idS = A := cfcHom_id hA
  have h : idS * atom z = (z : ℂ) • atom z := by
    ext w
    by_cases hw : w=z <;> simp [atom, idS, hw]
  have hh : A * projection A hA z = (z : ℂ) • projection A hA z := by
    simpa only [map_mul, map_smul, hid, projection] using congrArg (cfcHom hA) h
  exact congrArg (fun T : E →L[ℂ] E => T v) hh

theorem active_inner (A : E →L[ℂ] E) (hA : IsStarNormal A) (v : E) (i : Active A hA v) :
    inner ℂ (projection A hA i.val v) v ≠ 0 := by
  classical
  let P := resolution A hA
  change inner ℂ (P.proj i.val v) v ≠ 0
  conv_lhs => rhs; rw [← P.sum_proj v]
  rw [inner_sum, Finset.sum_eq_single i.val (fun j _ hji => P.orthogonal hji.symm v v) (by simp)]
  exact fun h => i.property (inner_self_eq_zero.mp h)

theorem signed_norm (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (s : ℕ)
    (r : ℕ → E) (p : ℕ → ℂ[X]) (hr : NormalProjection.IsRun A.toLinearMap s r p)
    (hne : ∀ k, r k ≠ 0) :
    let I := Active A hA.isStarNormal (r 0)
    let nodes : I → ℝ := fun i => i.val.val.re
    ∃ (y : ℕ → I → ℝ) (q : ℕ → ℝ[X]) (v : I → E),
      Hermitian.SignedRun s nodes y q ∧ (∀ i, ‖v i‖ = 1) ∧
      (∀ k, Hermitian.energy nodes (Hermitian.weights y k) (q k) = (‖r (k+1)‖/‖r k‖)^2) ∧
      (∀ k (i : I), projection A hA.isStarNormal i.val (r k) = ((‖r k‖*y k i:ℝ):ℂ) • v i) ∧
      ∀ k, NormalProjection.unitVector (r k) = ∑ i, ((y k i : ℝ) : ℂ) • v i := by
  classical
  intro I nodes
  let P := resolution A hA.isStarNormal
  let u := fun k (i : I) => P.proj i.val (r k)
  have hz (k) (z : spectrum ℂ A) (h : P.proj z (r 0) = 0) : P.proj z (r k) = 0 := by
    induction k with
    | zero => exact h
    | succ k ih => rw [(hr k).2.2.2, P.proj_polynomial, ih, smul_zero]
  have he (k : ℕ) (g : ℂ[X]) :
      SpectralReal.cmass nodes (fun i => ‖u k i‖^2) g = ‖aeval A.toLinearMap g (r k)‖^2 := by
    have h := sum_active A hA.isStarNormal (r 0) (fun z => ‖P.proj z (aeval A.toLinearMap g (r k))‖^2)
      (fun z h => by rw [P.proj_polynomial, hz k z h]; simp)
    rw [← P.mass _, Normal.mass, ← h]
    unfold SpectralReal.cmass
    apply Finset.sum_congr rfl
    intro i _
    change ‖P.proj i.val (r k)‖^2 * Complex.normSq (g.eval ((i.val.val.re : ℝ) : ℂ)) = _
    rw [real_node A hA, P.proj_polynomial, norm_smul, mul_pow, Complex.sq_norm, mul_comm]
  have hmass (k : ℕ) : ∑ i : I, ‖u k i‖^2 = ‖r k‖^2 := by
    exact (sum_active A hA.isStarNormal (r 0) (fun z => ‖P.proj z (r k)‖^2)
      (fun z h => by rw [hz k z h]; simp)).trans (P.mass _)
  obtain ⟨y,q,v,run,hv,henergy,rec⟩ := SpectralReal.signed_coordinates_norm s nodes u p
    (fun k => ‖r k‖) (fun k => norm_pos_iff.mpr (hne k)) hmass (fun i => i.property)
    (fun k => ⟨(hr k).1,(hr k).2.1, fun g hd hg => by rw [he,he]; exact (hr k).2.2.1 g hd hg⟩)
    (fun k i => by change P.proj i.val (r (k+1)) = (p k).eval ((i.val.val.re : ℝ) : ℂ) • _
                   rw [real_node A hA,(hr k).2.2.2, P.proj_polynomial])
  refine ⟨y,q,v,run,hv,henergy,rec,fun k => ?_⟩
  have hsum : ∑ i : I, u k i = r k :=
    (sum_active A hA.isStarNormal (r 0) (fun z => P.proj z (r k)) (hz k)).trans (P.sum_proj _)
  unfold NormalProjection.unitVector
  conv_lhs => rhs; rw [← hsum]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [rec, smul_smul, ← Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne k)), one_mul]

theorem signed (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (s : ℕ)
    (r : ℕ → E) (p : ℕ → ℂ[X]) (hr : NormalProjection.IsRun A.toLinearMap s r p)
    (hne : ∀ k, r k ≠ 0) :
    let I := Active A hA.isStarNormal (r 0)
    let nodes : I → ℝ := fun i => i.val.val.re
    ∃ (y : ℕ → I → ℝ) (q : ℕ → ℝ[X]) (v : I → E),
      Hermitian.SignedRun s nodes y q ∧ (∀ i, ‖v i‖ = 1) ∧
      ∀ k, NormalProjection.unitVector (r k) = ∑ i, ((y k i : ℝ) : ℂ) • v i := by
  obtain ⟨y,q,v,run,hv,_,_,hs⟩ := signed_norm A hA s r p hr hne
  exact ⟨y,q,v,run,hv,hs⟩

end ForsytheKrylov.HermitianOperator
