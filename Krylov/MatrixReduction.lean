module
public import Krylov.MatrixOperator
public import Krylov.HermitianOperator
public import Krylov.HermitianOneLimit

/-! The signed spectral iteration for an actual Hermitian matrix residual. -/
@[expose] public section
noncomputable section
open Polynomial Filter WithLp
open scoped BigOperators Topology
namespace ForsytheKrylov.MatrixReduction
open ClassificationTarget MatrixOperator NormalSpectral
attribute [local instance] NormalSpectral.finiteSpectrum NormalSpectral.finiteActive

theorem reduce {n s : ℕ} (A : CMat n) (b : CVec n) (x : ℕ → CVec n)
    (hA : A.IsHermitian) (hunit : IsUnit A.det) (hm : mrRun s A b x)
    (hne : ∀ k, residual A b (x k) ≠ 0) :
    ∃ (I : Type) (_ : Fintype I) (t : I → ℝ) (y : ℕ → I → ℝ) (q : ℕ → ℝ[X])
      (F : (I → ℝ) → CVec n),
      Function.Injective t ∧ (∀ i, t i ≠ 0) ∧
      (∀ i, active A (residual A b (x 0)) (t i : ℂ)) ∧
      Hermitian.SignedRun s t y q ∧ Continuous F ∧
      ∀ k, direction (residual A b (x k)) = F (y k) := by
  classical
  let T := op A
  let R := fun k => embed (residual A b (x k))
  have hT : IsSelfAdjoint T := selfAdjoint hA
  obtain ⟨p,hp⟩ := MatrixOperator.run A b x hm hne
  have hR (k : ℕ) : R k ≠ 0 := fun h => hne k (congrArg ofLp h)
  let I := Active T hT.isStarNormal (R 0)
  let t := fun i : I => i.val.val.re
  obtain ⟨y,q,v,hy,_,hrec⟩ := HermitianOperator.signed T hT s R p hp hR
  let F := fun a : I → ℝ => ofLp (∑ i, (a i : ℂ) • v i)
  have ht (i : I) : (t i : ℂ) = i.val.val := HermitianOperator.real_node T hT i.val
  refine ⟨I,inferInstance,t,y,q,F,?_,?_,?_,hy,?_,?_⟩
  · intro i j hij
    exact Subtype.ext (Subtype.ext ((ht i).symm.trans ((congrArg Complex.ofReal hij).trans (ht j))))
  · intro i hi
    have hh : i.val.val = 0 := by rw [← ht i,hi]; rfl
    exact (spectrum.zero_notMem ℂ (invertible hunit)) (hh ▸ i.val.property)
  · intro i
    let w := projection T hT.isStarNormal i.val (R 0)
    have eig := HermitianOperator.projected_eigenvector T hT.isStarNormal i.val (R 0)
    have inner := HermitianOperator.active_inner T hT.isStarNormal (R 0) i
    refine ⟨ofLp w,?_,?_⟩
    · rw [ht]
      exact congrArg ofLp eig
    · rw [← inner_embed]
      exact inner
  · apply (PiLp.continuous_ofLp 2 _).comp
    exact continuous_finsetSum _ fun i _ => (Complex.continuous_ofReal.comp (continuous_apply i)).smul continuous_const
  · intro k
    change _ = ofLp _
    rw [← hrec k]
    funext i
    change (length (residual A b (x k)))⁻¹ • (residual A b (x k)) i =
      ((‖embed (residual A b (x k))‖⁻¹ : ℝ) : ℂ) * (residual A b (x k)) i
    rw [norm_embed]
    rfl

theorem card_of_grade {I : Type*} [Fintype I] {n m : ℕ} {A : CMat n} {r : CVec n}
    {t : I → ℝ} (ht : Function.Injective t) (ha : ∀ i, active A r (t i : ℂ))
    (hg : gradeLE A r m) : Fintype.card I ≤ m := by
  classical
  obtain ⟨S, hcard,hS⟩ := hg
  let f : I → S := fun i => ⟨(t i : ℂ),hS _ (ha i)⟩
  have hf : Function.Injective f := fun i j h => ht (Complex.ofReal_injective (congrArg Subtype.val h))
  exact (Fintype.card_le_of_injective f hf).trans (by simpa using hcard)

theorem oneStep {n : ℕ} (A : CMat n) (b : CVec n) (x : ℕ → CVec n)
    (hA : A.IsHermitian) (hunit : IsUnit A.det) (hm : mrRun 1 A b x) :
    good (fun k => residual A b (x k)) := by
  classical
  by_cases hz : ∃ k, residual A b (x k) = 0
  · exact Or.inl hz
  obtain ⟨I,fi,t,y,q,F,ht,ht0,_,r,hF,hrec⟩ := reduce A b x hA hunit hm (not_exists.mp hz)
  obtain ⟨ye,yo,he,ho,_⟩ := Hermitian.one_parity_and_pair ht ht0 r
  refine Or.inr (fun j => ?_)
  fin_cases j
  · refine ⟨F ye,?_⟩
    simpa only [Fin.val_zero,Nat.add_zero,hrec,Function.comp_def] using hF.continuousAt.tendsto.comp he
  · refine ⟨F yo,?_⟩
    simpa only [Fin.val_one,hrec,Function.comp_def] using hF.continuousAt.tendsto.comp ho

end ForsytheKrylov.MatrixReduction
