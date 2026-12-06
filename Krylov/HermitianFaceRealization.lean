module
public import Krylov.HermitianRegular
public import ProofProject.CanonicalTranslation

/-! # Realisation of positive residual weights by signed coordinates -/
@[expose] public section
noncomputable section
open Filter Polynomial ProofProject
open scoped BigOperators Topology
namespace ForsytheKrylov.Hermitian.Map
variable {ι : Type*} [Fintype ι]

def residualPolynomial (s : ℕ) (x w : ι → ℝ) := reflect s
  (canonicalMonicPolynomial s (fun i => (x i)⁻¹) (tilt s x w))

theorem canonical_minimizes {s : ℕ} {x w : ι → ℝ} (hs : 0 < s) (hx0 : ∀ i, x i≠0)
    (hw : ∀ i, 0 ≤ w i) (hd : regular s x w) :
    minimizes s x w (residualPolynomial s x w) ∧ ∀ i, (residualPolynomial s x w).eval (x i)=P s x w i := by
  let z : ι → ℝ := fun i => (x i)⁻¹
  let v := tilt s x w
  let F := canonicalMonicPolynomial s z v
  have hF : F.IsMonicOfDegree s := generalMonicPolynomial_isMonicOfDegree hs _
  have hp : admissible s (residualPolynomial s x w) := by
    refine ⟨?_,natDegree_reflect_le.trans (max_le le_rfl hF.natDegree_eq.le)⟩
    change (reflect s F).eval 0=1
    rw [←coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero,←hF.natDegree_eq,hF.monic.coeff_natDegree]
  have he i : (residualPolynomial s x w).eval (x i)=P s x w i := by
    have h := reflected_eval hF.natDegree_eq.le (inv_ne_zero (hx0 i))
    rw [inv_inv,inv_pow] at h
    rw [eval_monic hx0]
    change (reflect s F).eval (x i)=x i^s * F.eval ((x i)⁻¹)
    rw [←h]
    field_simp [pow_ne_zero s (hx0 i)]
  refine ⟨⟨hp,fun q hq => ?_⟩,he⟩
  have hq' : (reflect s q).IsMonicOfDegree s := ⟨(reflected_monic hq).2,(reflected_monic hq).1⟩
  let d := fun j : Fin s => (reflect s q).coeff j
  have he' i : q.eval (x i)=x i^s * generalMonicEval s d (z i) := by
    rw [← reflected_eval hq.2 (hx0 i),eval_eq_generalMonicEval_of_isMonicOfDegree hs hq']
    ring
  refine le_trans (le_of_eq ?_) ((generalMonicEnergy_minimal s z v d hd (fun i => mul_nonneg (sq_nonneg _) (hw i))).trans_eq ?_)
  · apply Finset.sum_congr rfl
    intro i _
    rw [he,eval_monic hx0,canonicalMonicPolynomial_eval]
    dsimp [v,z,tilt]; ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [he']
    dsimp [v,tilt]; ring

/-- A two-step trajectory of positive unit weights, together with the
positive intermediate residual weights, gives an actual signed MR orbit. -/
theorem realize_even {s : ℕ} {x : ι → ℝ} (hs : 0 < s) (hx : Function.Injective x)
    (hx0 : ∀ i, x i≠0) (hcard : s ≤ Fintype.card ι)
    (v : ℕ → ι → ℝ) (hv : ∀ n, v (n+1)=T s x (T s x (v n)))
    (hp : ∀ n, (∑ i,v n i)=1 ∧ (∑ i, T s x (v n) i)=1 ∧ 0 < H s x (v n) ∧ 0 < H s x (T s x (v n)) ∧
      ∀ i, 0 < v n i ∧ 0 < T s x (v n) i) :
    ∃ (y : ℕ → ι → ℝ) (p : ℕ → ℝ[X]), SignedRun s x y p ∧ ∀ n,weights y (2*n)=v n := by
  let w := fun n => if n%2=0 then v (n/2) else T s x (v (n/2))
  have he n : w (2*n)=v n := by simp [w,Nat.mul_comm]
  have ho n : w (2*n+1)=T s x (v n) := by
    dsimp [w]; rw [if_neg (by omega),show (2*n+1)/2=n by omega]
  have hu k : (∑ i,w k i)=1 ∧ 0 < H s x (w k) ∧ ∀ i, 0 < w k i := by
    rcases Nat.even_or_odd' k with ⟨n,rfl|rfl⟩
    · rw [he]; exact ⟨(hp n).1,(hp n).2.2.1,fun i => ((hp n).2.2.2.2 i).1⟩
    · rw [ho]; exact ⟨(hp n).2.1,(hp n).2.2.2.1,fun i => ((hp n).2.2.2.2 i).2⟩
  have hstep k : w (k+1)=T s x (w k) := by
    rcases Nat.even_or_odd' k with ⟨n,rfl|rfl⟩
    · rw [he,ho]
    · rw [show 2*n+1+1=2*(n+1) by omega,he,ho,hv]
  obtain ⟨f⟩ : Nonempty (Fin s ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  let p := fun k => residualPolynomial s x (w k)
  have hmin k := canonical_minimizes hs hx0 (fun i => ((hu k).2.2 i).le)
    (regular_of_subsystem hx hx0 (fun i => ((hu k).2.2 i).le) f (fun j => (hu k).2.2 (f j)))
  let y : ℕ → ι → ℝ := Nat.rec (fun i => Real.sqrt (w 0 i))
    (fun k a i => P s x (w k) i * a i / Real.sqrt (H s x (w k)))
  have hsq k : weights y k=w k := by
    induction k with
    | zero =>
      funext i
      exact Real.sq_sqrt ((hu 0).2.2 i).le
    | succ k ih =>
      funext i
      change (P s x (w k) i * y k i / Real.sqrt (H s x (w k)))^2=w (k+1) i
      rw [div_pow,mul_pow,Real.sq_sqrt (hu k).2.1.le,show y k i^2=w k i from congrFun ih i,hstep]
      dsimp [T]; ring
  have henergy k : energy x (weights y k) (p k)=H s x (w k) := by
    rw [hsq]; unfold energy H
    simp only [p,(hmin k).2]
  refine ⟨y,p,⟨?_,?_,?_,?_⟩,fun n => (hsq _).trans (he n)⟩
  · intro k; change ∑ i,weights y k i=1; rw [hsq]; exact (hu k).1
  · intro k; rw [hsq]; exact (hmin k).1
  · intro k; rw [henergy]; exact (hu k).2.1
  · intro k i; rw [henergy,show (p k).eval (x i)=_ from (hmin k).2 i]

end ForsytheKrylov.Hermitian.Map
