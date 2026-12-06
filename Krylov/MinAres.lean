module
public import Krylov.LeastSquares

/-! Fresh MinAres cycles and minimum residual cycles for the transformed residual. -/
@[expose] public section
noncomputable section
open Polynomial
open scoped InnerProductSpace
namespace KrylovAnalysis.MinAres
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : E →ₗ[ℝ] E)

theorem commute (p : ℝ[X]) (r : E) : A (aeval A p r) = aeval A p (A r) := by
  have h : Commute A (aeval A p) := by
    simpa only [aeval_X] using (Commute.all (X : ℝ[X]) p).map (aeval A)
  exact congrArg (fun f : Module.End ℝ E => f r) h.eq

def step (s : ℕ) (r u : E) (p : ℝ[X]) (ares : Bool) : Prop :=
  p.degree ≤ s ∧ p.eval 0=1 ∧ u=aeval A p r ∧
    ∀ q : ℝ[X], q.degree ≤ s → q.eval 0=1 →
      (if ares then ‖A u‖ else ‖u‖) ≤
        (if ares then ‖A (aeval A q r)‖ else ‖aeval A q r‖)

theorem equivalence (s : ℕ) (r u : E) (p : ℝ[X]) :
    step A s r u p true ↔ u = aeval A p r ∧ step A s (A r) (A u) p false := by
  constructor
  · rintro ⟨hd,h0,hu,hm⟩
    refine ⟨hu,hd,h0,hu ▸ commute A p r,fun q hq hz => ?_⟩
    simpa only [ite_true,ite_false,Bool.false_eq_true,commute] using hm q hq hz
  · rintro ⟨hu,hd,h0,he,hm⟩
    refine ⟨hd,h0,hu,fun q hq hz => ?_⟩
    simpa only [ite_true,ite_false,Bool.false_eq_true,commute] using hm q hq hz

variable [FiniteDimensional ℝ E]

theorem recover (hA : A.adjoint=A) (r : E) :
    ∃! u : E, u ∈ A.range ∧ A u=A r := by
  let P := A.range.starProjection
  have perp := A.range.sub_starProjection_mem_orthogonal r
  have ker : A (r-P r)=0 := by
    rw [LinearMap.orthogonal_range,hA] at perp
    exact perp
  have hP : A (P r)=A r := by rw [map_sub,sub_eq_zero] at ker; exact ker.symm
  refine ⟨P r,⟨(A.range.orthogonalProjectionOnto _).property,hP⟩,?_⟩
  rintro u ⟨hu,he⟩
  apply sub_eq_zero.mp
  have hperp : u-P r ∈ A.rangeᗮ := by
    rw [LinearMap.orthogonal_range,hA]
    change A (u-P r)=0
    rw [map_sub,he,hP,sub_self]
  exact (A.range.orthogonal_disjoint).le_bot
    ⟨A.range.sub_mem hu (A.range.orthogonalProjectionOnto _).property,hperp⟩

theorem fixed (b x : E) : b-A x-A.range.starProjection (b-A x) = b-A.range.starProjection b :=
  LeastSquares.fixed_component A b x

end KrylovAnalysis.MinAres
