module
public import Krylov.MixedRealization
public import Krylov.MixedBoundaryWeights
public import ProofProject.CanonicalTranslation
public import ProofProject.GeneralSquaredWeightFirstJet

/-! Recovery of GMRES weights from a signed monic orbit. The Gram polynomial and its orthogonality
are those of Colbrook, Stepaniants and Townsend in `ProofProject.CanonicalTranslation`. -/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedRecovery
open KrylovAnalysis ProofProject
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
private theorem update_scale (w f : ι → ℝ) {c : ℝ} (hc : c≠0) :
    Signed.update w (fun i ↦ c*f i) = Signed.update w f := by
  funext i
  unfold Signed.update
  have h (j : ι) : w j*(c*f j)^2=c^2*(w j*f j^2) := by ring
  simp only [h,←Finset.mul_sum]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- For every signed input on the physical sheet, a single monic restart
maps to the Euclidean GMRES minimiser with the same nodal multipliers
after normalisation at the origin. -/
theorem one_step {s : ℕ} (hs : 0<s) (hc : s<Fintype.card ι) {x μ : ι → ℝ}
    (hx : Function.Injective x) (hz : ∀ i, x i≠0) (hμ : Signed.SameSign x μ)
    (hdet : (finiteMomentGram s x μ).det≠0) (hE : canonicalMonicEnergy s x μ≠0) :
    let p := canonicalResidualPolynomial s x μ
    let w := Signed.weight x μ
    Hermitian.minimizes s x w p ∧ 0<Hermitian.energy x w p ∧
      ∀ i, Signed.weight x (generalMonicSquaredWeightMap s x μ) i =
        w i*(p.eval (x i))^2/Hermitian.energy x w p := by
  let P := canonicalMonicPolynomial s x μ
  let w := Signed.weight x μ
  let p := Signed.normalized P
  have hm : P.IsMonicOfDegree s := generalMonicPolynomial_isMonicOfDegree hs _
  have orth (q : ℝ[X]) (hq : q.natDegree<P.natDegree) :
      ∑ i, μ i*P.eval (x i)*q.eval (x i)=0 :=
    canonicalMonicPolynomial_orthogonal_polynomial hdet (hq.trans_le hm.natDegree_eq.le)
  have hd : P.natDegree<Fintype.card ι := hm.natDegree_eq ▸ hc
  have h0 := Signed.orthogonal_ne_zero_at_zero hμ hz hx P hm.monic hd orth
  have hp (i : ι) : 0 < w i := Signed.weight_pos hμ i
  have ha : Hermitian.admissible s p :=
    ⟨canonicalResidualPolynomial_eval_zero h0,canonicalResidualPolynomial_natDegree_le s x μ⟩
  have hmin : Hermitian.minimizes s x w p := by
    refine ⟨ha,fun q hq ↦ ?_⟩
    have hh := (Signed.minimum_residual hμ hz hx P hm.monic hd orth q
      (hq.2.trans hm.natDegree_eq.ge) hq.1).2
    change Hermitian.energy x w q=Hermitian.energy x w p+Hermitian.energy x w (q-p) at hh
    rw [hh]
    exact le_add_of_nonneg_right (Hermitian.energy_nonneg (fun i ↦ (hp i).le) _)
  have exists_nonzero : ∃ i, p.eval (x i)≠0 := by
    by_contra! z
    have he := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hx z (ha.2.trans_lt hc)
    simpa [he] using ha.1
  obtain ⟨j,hj⟩ := exists_nonzero
  refine ⟨hmin,Finset.sum_pos' (fun i _ ↦ mul_nonneg (hp i).le (sq_nonneg _))
    ⟨j,Finset.mem_univ _,mul_pos (hp j) (sq_pos_of_ne_zero hj)⟩,?_⟩
  intro i
  let f := fun i ↦ P.eval (x i)
  have hf : generalMonicSquaredWeightMap s x μ=Signed.update μ f := rfl
  rw [hf,Signed.update_commutes hμ hE]
  change Signed.update w f i=Signed.update w (fun i ↦ p.eval (x i)) i
  simp only [p,Signed.normalized,eval_mul,eval_C]
  exact congrFun (update_scale w f (inv_ne_zero h0)).symm i

end ForsytheKrylov.SignedRecovery
