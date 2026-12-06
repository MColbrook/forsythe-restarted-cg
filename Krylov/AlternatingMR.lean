module
public import Krylov.NormalSpectral

/-! Minimum residual cycles on a normal operator and its adjoint. -/
@[expose] public section
noncomputable section
open Polynomial
open scoped BigOperators ComplexConjugate
namespace ForsytheKrylov.AlternatingMR
open NormalProjection NormalSpectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]
attribute [local instance] NormalSpectral.finiteSpectrum

def conjugate (p : ℂ[X]) := p.map (starRingEnd ℂ)

theorem eval_conjugate (p : ℂ[X]) (t : ℂ) : (conjugate p).eval (conj t) = conj (p.eval t) := by
  rw [conjugate,Polynomial.eval_map]; exact Polynomial.eval₂_at_apply _ _

theorem involution (p : ℂ[X]) : conjugate (conjugate p) = p := by
  ext n; simp [conjugate]

def adjResolution (A : E →L[ℂ] E) (hA : IsStarNormal A) :
    Resolution A.adjoint.toLinearMap (fun z : spectrum ℂ A => conj (z:ℂ)) where
  proj := projection A hA
  sum_proj := (resolution A hA).sum_proj
  orthogonal := (resolution A hA).orthogonal
  intertwines := by
    intro i v
    let idS := (ContinuousMap.id ℂ).restrict (spectrum ℂ A)
    have hid : cfcHom hA (star idS) = A.adjoint := by rw [map_star,cfcHom_id]; rfl
    have ha : atom i * star idS = conj (i:ℂ) • atom i := by
      ext w; by_cases h : w=i <;> simp [atom,idS,h]
    have hP : projection A hA i * A.adjoint = conj (i:ℂ) • projection A hA i := by
      simpa only [projection,map_mul,map_smul,hid] using congrArg (cfcHom hA) ha
    exact congrArg (fun T : E →L[ℂ] E => T v) hP

theorem equal_norm (A : E →L[ℂ] E) (hA : IsStarNormal A) (p : ℂ[X]) (r : E) :
    ‖aeval A.adjoint.toLinearMap (conjugate p) r‖^2 = ‖aeval A.toLinearMap p r‖^2 := by
  rw [← (adjResolution A hA).mass, ← (resolution A hA).mass]
  unfold Normal.mass
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [(adjResolution A hA).proj_polynomial,(resolution A hA).proj_polynomial,eval_conjugate,
    norm_smul,norm_smul,Complex.norm_conj]
  rfl

def minimum (A : E →L[ℂ] E) (s : ℕ) (r : E) (p : ℂ[X]) :=
  p.degree ≤ s ∧ p.eval 0=1 ∧ ∀ q : ℂ[X], q.degree ≤ s → q.eval 0=1 →
    ‖aeval A.toLinearMap p r‖^2 ≤ ‖aeval A.toLinearMap q r‖^2

theorem conjugate_min (A : E →L[ℂ] E) (hA : IsStarNormal A) (s : ℕ) (r : E)
    (p : ℂ[X]) (hp : minimum A s r p) : minimum A.adjoint s r (conjugate p) := by
  have hd (q : ℂ[X]) : (conjugate q).degree ≤ q.degree := Polynomial.degree_map_le
  have h0 (q : ℂ[X]) (hq : q.eval 0=1) : (conjugate q).eval 0=1 := by
    simpa only [map_zero,hq,map_one] using eval_conjugate q 0
  refine ⟨(hd p).trans hp.1,h0 p hp.2.1,fun q hq hz => ?_⟩
  rw [equal_norm A hA p,← involution q,equal_norm A hA (conjugate q)]
  exact hp.2.2 _ ((hd q).trans hq) (h0 q hz)

theorem two_cycles (A : E →L[ℂ] E) (hA : IsStarNormal A) (r : E) (s : ℕ) (p q : ℂ[X])
    (hq : minimum A s (aeval A.toLinearMap p r) q) :
    let u := aeval A.toLinearMap p r
    minimum A.adjoint s u (conjugate q) ∧
    ∀ i : spectrum ℂ A,
      projection A hA i (aeval A.adjoint.toLinearMap (conjugate q) u) =
        (p.eval (i:ℂ)*conj (q.eval (i:ℂ))) • projection A hA i r ∧
      projection A hA i (aeval A.toLinearMap q u) =
        (p.eval (i:ℂ)*q.eval (i:ℂ)) • projection A hA i r := by
  intro u
  refine ⟨conjugate_min A hA s u q hq,fun i => ⟨?_,?_⟩⟩
  · change (adjResolution A hA).proj i _ = _
    rw [(adjResolution A hA).proj_polynomial,eval_conjugate]
    change _ • (resolution A hA).proj i (aeval A.toLinearMap p r) = _
    rw [(resolution A hA).proj_polynomial,smul_smul,mul_comm]; rfl
  · change (resolution A hA).proj i _ = _
    rw [(resolution A hA).proj_polynomial]
    change _ • (resolution A hA).proj i (aeval A.toLinearMap p r) = _
    rw [(resolution A hA).proj_polynomial,smul_smul,mul_comm]; rfl

end ForsytheKrylov.AlternatingMR
