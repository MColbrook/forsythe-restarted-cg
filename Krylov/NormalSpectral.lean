module

public import Krylov.NormalProjection

/-! # Spectral projections of a finite-dimensional normal operator

The continuous functional calculus on the finite spectrum sends point indicators
to the orthogonal spectral projections.
-/
@[expose] public section
noncomputable section
open Filter Topology Polynomial
open scoped BigOperators InnerProductSpace

namespace ForsytheKrylov.NormalSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]

noncomputable def finiteSpectrum (A : E →L[ℂ] E) : Fintype (spectrum ℂ A) := by
  apply Set.Finite.fintype
  rw [ContinuousLinearMap.spectrum_eq]
  exact Module.End.finite_spectrum _

attribute [local instance] finiteSpectrum

def atom {A : E →L[ℂ] E} (z : spectrum ℂ A) : C(spectrum ℂ A, ℂ) :=
  ⟨fun w => if w = z then 1 else 0, continuous_of_discreteTopology⟩

def projection (A : E →L[ℂ] E) (hA : IsStarNormal A) (z : spectrum ℂ A) : E →L[ℂ] E :=
  cfcHom hA (atom z)

def resolution (A : E →L[ℂ] E) (hA : IsStarNormal A) :
    NormalProjection.Resolution (A : E →ₗ[ℂ] E) (fun z : spectrum ℂ A => (z : ℂ)) where
  proj := projection A hA
  sum_proj := by
    intro v
    have hs : (∑ z : spectrum ℂ A, atom z) = 1 := by ext w; simp [atom]
    have ho := congrArg (cfcHom hA) hs
    simp only [map_sum, map_one] at ho
    simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply, projection] using
      congrArg (fun T : E →L[ℂ] E => T v) ho
  orthogonal := by
    intro i j hij u v
    have hsa : star (atom i) = atom i := by
      ext w
      by_cases h : w = i <;> simp [atom,h]
    have hp : atom i * atom j = 0 := by
      ext w
      by_cases hi : w=i <;> by_cases hj : w=j <;> simp_all [atom]
    have hP : (projection A hA i).adjoint = projection A hA i := by
      simpa only [projection, map_star, ContinuousLinearMap.star_eq_adjoint] using
        congrArg (cfcHom hA) hsa
    have h0 : projection A hA i * projection A hA j = 0 := by
      simpa only [projection, map_mul, map_zero] using congrArg (cfcHom hA) hp
    rw [← hP, ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.mul_apply, h0]
    simp
  intertwines := by
    intro i v
    let idS := (ContinuousMap.id ℂ).restrict (spectrum ℂ A)
    have hid : cfcHom hA idS = A := cfcHom_id hA
    have ha : atom i * idS = (i : ℂ) • atom i := by
      ext w
      by_cases h : w=i <;> simp [atom, idS, h]
    have hP : projection A hA i * A = (i : ℂ) • projection A hA i := by
      simpa only [projection, map_mul, map_smul, hid] using congrArg (cfcHom hA) ha
    exact congrArg (fun T : E →L[ℂ] E => T v) hP

abbrev Active (A : E →L[ℂ] E) (hA : IsStarNormal A) (v : E) :=
  {z : spectrum ℂ A // projection A hA z v ≠ 0}

noncomputable def finiteActive (A : E →L[ℂ] E) (hA : IsStarNormal A) (v : E) :
    Fintype (Active A hA v) := by
  classical
  exact Subtype.fintype _

attribute [local instance] finiteActive

def eigenvalue (A : E →L[ℂ] E) (hA : IsStarNormal A) (v : E) (i : Active A hA v) : ℂ := i.val.val

private theorem sum_active {M : Type*} [AddCommMonoid M] (A : E →L[ℂ] E)
    (hA : IsStarNormal A) (v : E) (f : spectrum ℂ A → M)
    (hf : ∀ z, projection A hA z v = 0 → f z = 0) :
    ∑ i : Active A hA v, f i.val = ∑ z : spectrum ℂ A, f z := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype (fun z => projection A hA z v ≠ 0) f
  have hz : ∑ i : {z : spectrum ℂ A // ¬ projection A hA z v ≠ 0}, f i.val = 0 :=
    Finset.sum_eq_zero fun i _ => hf i.val (Classical.not_not.mp i.property)
  rw [hz, add_zero] at h
  exact h

theorem active_run (A : E →L[ℂ] E) (hA : IsStarNormal A)
    (s : ℕ) (r : ℕ → E) (p : ℕ → ℂ[X]) (hr : NormalProjection.IsRun A.toLinearMap s r p)
    (hc : Fintype.card (Active A hA (r 0)) = s+1) :
    Normal.IsSpectralRun (eigenvalue A hA (r 0))
      (fun k i => projection A hA i.val (r k)) p := by
  classical
  let P := resolution A hA
  have hdeg (q : ℂ[X]) : q.degree ≤ s ↔ q.degree < Fintype.card (Active A hA (r 0)) := by
    rw [hc]
    by_cases hq : q = 0
    · simp [hq]
    · rw [Polynomial.degree_eq_natDegree hq]; exact_mod_cast (Nat.lt_succ_iff (m:=q.natDegree) (n:=s)).symm
  have hzero (k) (z : spectrum ℂ A) (hz : P.proj z (r 0) = 0) : P.proj z (r k) = 0 := by
    induction k with
    | zero => exact hz
    | succ k ih => rw [(hr k).2.2.2, P.proj_polynomial, ih, smul_zero]
  have he (k : ℕ) (q : ℂ[X]) : Normal.mass (fun i : Active A hA (r 0) =>
      q.eval (eigenvalue A hA (r 0) i) • projection A hA i.val (r k)) = ‖aeval A.toLinearMap q (r k)‖^2 := by
    change (∑ i : Active A hA (r 0), ‖q.eval (i.val : ℂ) • P.proj i.val (r k)‖^2) = _
    have hsum := sum_active A hA (r 0) (fun z => ‖P.proj z (aeval A.toLinearMap q (r k))‖^2)
      (fun z hz => by rw [P.proj_polynomial, hzero k z hz]; simp)
    simpa only [P.proj_polynomial] using hsum.trans (P.mass _)
  intro k
  obtain ⟨hd,h0,hmin,hrec⟩ := hr k
  refine ⟨(hdeg _).mp hd,h0, fun q hqd hq0 => ?_,fun i => ?_⟩
  · rw [he,he]
    exact hmin q ((hdeg _).mpr hqd) hq0
  · change P.proj i.val (r (k+1)) = _
    rw [hrec,P.proj_polynomial]
    rfl

theorem normal_operator_law (A : E →L[ℂ] E) (hA : IsStarNormal A) (hunit : IsUnit A)
    (s : ℕ) (hs : 1 ≤ s) (r : ℕ → E) (p : ℕ → ℂ[X]) (hr : NormalProjection.IsRun A.toLinearMap s r p)
    (hc : Fintype.card (Active A hA (r 0)) = s+1) :
    let L := Normal.cardinal (eigenvalue A hA (r 0))
    let w := fun k (i : Active A hA (r 0)) => ‖projection A hA i.val (r k)‖^2 / ‖r k‖^2
    let Y := fun k (i : Active A hA (r 0)) => projection A hA i.val (NormalProjection.unitVector (r k))
    (∀ k i, w (k+2) i = w k i ∧ Y (k+2) i = Normal.phase (L i) • Y k i) ∧
    (∀ k, ‖r (k+1)‖/‖r k‖ = (Real.sqrt (∑ i, Complex.normSq (L i) / w 0 i))⁻¹) ∧
    ∀ j : ℕ, (∃ z, Tendsto (fun k => NormalProjection.unitVector (r (2*k+j))) atTop (𝓝 z)) ↔
      ∀ i, (L i).im = 0 := by
  classical
  let P := resolution A hA
  let x := eigenvalue A hA (r 0)
  let u := fun k (i : Active A hA (r 0)) => P.proj i.val (r k)
  letI : Nonempty (Active A hA (r 0)) := Fintype.card_pos_iff.mp (by omega)
  have hx : Function.Injective x := Subtype.val_injective.comp Subtype.val_injective
  have h0 (i : Active A hA (r 0)) : x i ≠ 0 := by
    intro h
    exact (spectrum.zero_notMem ℂ hunit) (h ▸ i.val.property)
  have ha (i : Active A hA (r 0)) : u 0 i ≠ 0 := i.property
  have hrun := active_run A hA s r p hr hc
  have hz (k) (z : spectrum ℂ A) (hz0 : P.proj z (r 0) = 0) : P.proj z (r k) = 0 := by
    induction k with
    | zero => exact hz0
    | succ k ih => rw [(hr k).2.2.2,P.proj_polynomial,ih,smul_zero]
  have hm (k) : Normal.mass (u k) = ‖r k‖^2 := by
    exact (sum_active A hA (r 0) (fun z => ‖P.proj z (r k)‖^2)
      (fun z h => by rw [hz k z h]; simp)).trans (P.mass _)
  have hw (k i) : Normal.weight (u k) i = ‖projection A hA i.val (r k)‖^2/‖r k‖^2 := by
    rw [Normal.weight, hm]; rfl
  have hy (k i) : Normal.direction (u k) i = P.proj i.val (NormalProjection.unitVector (r k)) := by
    simp [Normal.direction, hm, NormalProjection.unitVector, u]
  have hsum (k) : ∑ i : Active A hA (r 0), Normal.direction (u k) i =
      NormalProjection.unitVector (r k) := by
    simp_rw [hy]
    exact (sum_active A hA (r 0) (fun z => P.proj z (NormalProjection.unitVector (r k)))
      (fun z h => by simp [NormalProjection.unitVector,hz k z h])).trans (P.sum_proj _)
  refine ⟨fun k i => ⟨?_, ?_⟩, fun k => ?_, fun j => ?_⟩
  · exact (hw _ _).symm.trans ((congrFun (Normal.run_weights_two x hx h0 u p hrun ha k) i).trans (hw _ _))
  · change P.proj i.val _ = Normal.phase (Normal.cardinal x i) • P.proj i.val _
    simpa only [hy] using Normal.run_phases_two x hx h0 u p hrun ha k i
  · simpa only [hm, Real.sqrt_sq (norm_nonneg _), Normal.denominator, hw] using
      Normal.run_ratio x hx h0 u p hrun ha k
  · rw [← Normal.run_parity_convergence x hx h0 u p hrun ha j]
    constructor
    · rintro ⟨z,hz'⟩
      refine ⟨fun i => P.proj i.val z, tendsto_pi_nhds.mpr fun i => ?_⟩
      simpa only [hy, Function.comp_def] using ((P.proj i.val).continuous.tendsto z).comp hz'
    · rintro ⟨z,hz'⟩
      refine ⟨∑ i, z i, ?_⟩
      simpa only [hsum] using tendsto_finsetSum Finset.univ (fun i _ => (tendsto_pi_nhds.mp hz') i)

end ForsytheKrylov.NormalSpectral
