module

public import Krylov.MixedMeasures
public import ProofProject.RestartFourFixedSheetReturn

@[expose] public section

namespace KrylovAnalysis.Signed
open Polynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- A monic signed orthogonal polynomial and mass/node ratios of one
strict sign imply nondegeneracy of the Gram form in all lower degrees. -/
theorem gram_nondegenerate {t μ : ι → ℝ} (hs : SameSign t μ) (ht : ∀ i, t i ≠ 0)
    (hinj : Function.Injective t) (P : ℝ[X]) (hm : P.Monic) (hd : P.natDegree < Fintype.card ι)
    (ho : ∀ v : ℝ[X], v.natDegree < P.natDegree → (∑ i, μ i*P.eval (t i)*v.eval (t i))=0)
    (R : ℝ[X]) (hR : R.natDegree<P.natDegree)
    (null : ∀ v : ℝ[X], v.natDegree < P.natDegree → (∑ i, μ i*R.eval (t i)*v.eval (t i))=0) : R=0 := by
  have hp0 := orthogonal_ne_zero_at_zero hs ht hinj P hm hd ho
  let c := R.eval 0/P.eval 0
  let S := R - C c * P
  have ds : S.natDegree ≤ P.natDegree :=
    (natDegree_sub_le _ _).trans (max_le hR.le (natDegree_C_mul_le _ _))
  have vanish : S.eval 0 = 0 := by
    simp only [S,eval_sub,eval_mul,eval_C,c]
    field_simp [hp0] <;> ring
  have ort (v : ℝ[X]) (hv : v.natDegree<S.natDegree) :
      (∑ i, μ i*S.eval (t i)*v.eval (t i))=0 := by
    have vd := hv.trans_le ds
    calc
      _ = (∑ i, μ i*R.eval (t i)*v.eval (t i)) - c*(∑ i, μ i*P.eval (t i)*v.eval (t i)) := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [S,eval_sub,eval_mul,eval_C]
        ring
      _ = 0 := by rw [null _ vd,ho _ vd]; ring
  have zs : S=0 := by
    by_contra hz
    exact orthogonal_ne_zero_at_zero_of_ne_zero hs ht hinj S hz (ds.trans_lt hd) ort vanish
  have rp : R=C c*P := sub_eq_zero.mp zs
  have cz : c=0 := by
    by_contra hn
    have de := natDegree_C_mul_of_mul_ne_zero (p:=P) (a:=c) (mul_ne_zero hn (by rw [hm.leadingCoeff]; norm_num))
    rw [rp,de] at hR
    exact (lt_irrefl _ hR)
  simp [rp,cz]

/-- Signed phase with the factor B, corresponding to monic orthogonal
polynomial A when A(ξ)B(ξ)=C₀. -/
noncomputable def phaseMass {s : Nat} (ξ : Fin (s+1+1) → ℝ) (a : ℝ) (B : ℝ[X]) (i : Fin (s+1+1)) : ℝ :=
  (ξ i-a)*B.eval (ξ i)/(Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i)

theorem phaseMass_sum {s : Nat} (ξ : Fin (s+1+1) → ℝ) (hξ : Function.Injective ξ)
    (a : ℝ) (B : ℝ[X]) (bm : B.Monic) (bd : B.natDegree=s) :
    ∑ i, phaseMass ξ a B i=1 := by
  let F : ℝ[X] := (X-C a)*B
  have mono : F.Monic := (monic_X_sub_C a).mul bm
  have degree : F.natDegree=s+1 := by
    rw [show F=(X-C a)*B from rfl,natDegree_mul (monic_X_sub_C a).ne_zero bm.ne_zero,natDegree_X_sub_C,bd]
    omega
  simpa [F,phaseMass] using ProofProject.sum_eval_div_nodal_derivative_eq_one ξ hξ mono degree

theorem phaseMass_orthogonal {s : Nat} (ξ : Fin (s+1+1) → ℝ) (hξ : Function.Injective ξ)
    (a C₀ : ℝ) (A B : ℝ[X]) (levels : ∀ i, A.eval (ξ i)*B.eval (ξ i)=C₀)
    (v : ℝ[X]) (vd : v.natDegree<s) : (∑ i, phaseMass ξ a B i*A.eval (ξ i)*v.eval (ξ i))=0 := by
  let F : ℝ[X] := (X-C a)*v
  have dg : F.natDegree<s+1 := by
    have le : ((X-C a)*v).natDegree ≤ (X-C a).natDegree+v.natDegree := natDegree_mul_le
    rw [natDegree_X_sub_C] at le
    change ((X-C a)*v).natDegree<s+1
    omega
  have la := ProofProject.sum_eval_div_nodal_derivative_eq_zero ξ hξ dg
  calc
    _ = C₀ * ∑ i, F.eval (ξ i)/(Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← levels i]
      simp [F,phaseMass]
      ring
    _ = 0 := by rw [la,mul_zero]

theorem phaseMass_cycle {s : Nat} (ξ : Fin (s+1+1) → ℝ) (hξ : Function.Injective ξ)
    (a C₀ : ℝ) (hc : C₀ ≠ 0) (A B : ℝ[X]) (am : A.Monic) (ad : A.natDegree=s)
    (levels : ∀ i, A.eval (ξ i)*B.eval (ξ i)=C₀) :
    (∑ i, phaseMass ξ a B i*(A.eval (ξ i))^2)=C₀ ∧
    update (phaseMass ξ a B) (fun i => A.eval (ξ i))=phaseMass ξ a A := by
  have point (i) : phaseMass ξ a B i*(A.eval (ξ i))^2=C₀*phaseMass ξ a A i := by
    rw [← levels i]
    simp only [phaseMass]
    ring
  have mass : (∑ i, phaseMass ξ a B i*(A.eval (ξ i))^2)=C₀ := by
    simp only [point,← Finset.mul_sum,phaseMass_sum ξ hξ a A am ad,mul_one]
  refine ⟨mass,?_⟩
  funext i
  rw [update,mass,point]
  field_simp [hc]

#print axioms gram_nondegenerate
#print axioms phaseMass_sum
#print axioms phaseMass_orthogonal
#print axioms phaseMass_cycle

end KrylovAnalysis.Signed
