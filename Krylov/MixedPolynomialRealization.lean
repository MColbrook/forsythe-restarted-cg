module

public import Krylov.MixedElevatedColumns
public import ProofProject.SixNodeAnalyticRecoveredCoordinates

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic Polynomial Signed Filter
open scoped BigOperators Topology

def joinEquiv {l r n : Nat} (hn : n=l+r) : Fin l ⊕ Fin r ≃ Fin n :=
  finSumFinEquiv.trans (finCongr hn.symm)

noncomputable def joinNodes {l r n : Nat} (hn : n=l+r) (x : Fin l → ℝ) (y : Fin r → ℝ) : Fin n → ℝ :=
  Sum.elim x y ∘ (joinEquiv hn).symm

theorem joined_at {l r n : Nat} (hn : n=l+r) (x : Fin l → ℝ) (y : Fin r → ℝ) (i : Fin l ⊕ Fin r) :
    joinNodes hn x y (joinEquiv hn i) = Sum.elim x y i := by simp [joinNodes]

theorem joined_injective {l r n : Nat} (hn : n=l+r) (x : Fin l → ℝ) (y : Fin r → ℝ)
    (ix : Function.Injective x) (iy : Function.Injective y) (disj : ∀ i j,x i≠y j) :
    Function.Injective (joinNodes hn x y) := by
  apply Function.Injective.comp _ (joinEquiv hn).symm.injective
  intro i j eq
  cases i with
  | inl i => cases j with
    | inl j => exact congrArg Sum.inl (ix eq)
    | inr j => exact (disj i j eq).elim
  | inr i => cases j with
    | inl j => exact (disj j i eq.symm).elim
    | inr j => exact congrArg Sum.inr (iy eq)

noncomputable def nodal {n} (x : Fin n → ℝ) := Lagrange.nodal Finset.univ x

theorem joined_nodal {l r n : Nat} (hn : n=l+r) (x : Fin l → ℝ) (y : Fin r → ℝ) :
    nodal (joinNodes hn x y)=nodal x*nodal y := by
  unfold nodal Lagrange.nodal
  rw [←Equiv.prod_comp (joinEquiv hn) (fun i => Polynomial.X-C (joinNodes hn x y i))]
  simp only [joined_at,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem nodal_monic {n} (x : Fin n → ℝ) : (nodal x).IsMonicOfDegree n := by
  exact ⟨by simp [nodal,Lagrange.natDegree_nodal], Lagrange.nodal_monic⟩

theorem nodal_at {n} (x : Fin n → ℝ) (i : Fin n) : (nodal x).eval (x i)=0 :=
  Lagrange.eval_nodal_at_node (Finset.mem_univ i)

theorem nodal_value {n} (x : Fin n → ℝ) (t : ℝ) : (nodal x).eval t=∏ j,(t-x j) := by
  simp [nodal,Lagrange.eval_nodal]

/-- A monic polynomial product which has the same level at all 2s
distinct labelled nodes factors as the core nodal polynomial times
the complementary nodal polynomial, plus that level. -/
theorem factorAtLevel {s : Nat} (hs : 4 ≤ s) (P Q : ℝ[X]) (hp : P.IsMonicOfDegree s)
    (hq : Q.IsMonicOfDegree s) (c : ℝ) (x : Fin (s+2) → ℝ) (u : Fin (s-2) → ℝ)
    (xi : Function.Injective x) (ui : Function.Injective u) (disj : ∀ i j,x i≠u j)
    (nx : ∀ i,P.eval (x i)*Q.eval (x i)=c) (nu : ∀ i,P.eval (u i)*Q.eval (u i)=c) :
    P*Q=C c+nodal x*nodal u := by
  let n := s+s
  have hn : n=(s+2)+(s-2) := by dsimp [n]; omega
  let v := joinNodes hn x u
  have M : (P*Q-C c).IsMonicOfDegree n := by
    apply (isMonicOfDegree_iff _ _).mpr
    refine ⟨(natDegree_sub_le _ _).trans (max_le (hp.mul hq).natDegree_eq.le (by simp)),?_⟩
    rw [coeff_sub,((isMonicOfDegree_iff _ _).mp (hp.mul hq)).2,coeff_C_of_ne_zero (by dsimp [n]; omega),sub_zero]
  have eq : P*Q-C c=nodal v := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (joined_injective hn x u xi ui disj)
    · intro i
      change ((P*Q-C c)-nodal v).eval (v i)=0
      have ze := nodal_at v i
      simp only [eval_sub,eval_mul,eval_C,ze,sub_zero,sub_eq_zero]
      obtain ⟨j,rfl⟩ := (joinEquiv hn).surjective i
      cases j with
      | inl j => simpa [v,joined_at] using nx j
      | inr j => simpa [v,joined_at] using nu j
    · simpa using M.natDegree_sub_lt (by dsimp [n]; omega) (nodal_monic v)
  rw [joined_nodal] at eq
  linear_combination eq

theorem coprime_nodal {n m} (x : Fin n → ℝ) (y : Fin m → ℝ)
    (disj : ∀ i j,x i≠y j) : IsCoprime (nodal x) (nodal y) := by
  unfold nodal Lagrange.nodal
  apply IsCoprime.prod_left
  intro i _
  apply IsCoprime.prod_right
  intro j _
  exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (disj i j)))

noncomputable def phaseList {m} (b : Fin m → ℝ) (e q : ℝ) (first : Bool) : Fin (4+m) → ℝ :=
  joinNodes rfl (fun j => -phaseNodes first q j) (fun j => b j/e)

noncomputable def physicalPhase {m} (b : Fin m → ℝ) (e q : ℝ) (first : Bool) :=
  nodal (phaseList b e q first)

noncomputable def scaleC {m} (p r : Fin m → ℝ) (e : ℝ) : ℝ :=
  (∏ j,-p j/e)*(∏ j,-r j/e)

theorem positive_scaleC {m} (p r : Fin m → ℝ) (e : ℝ) (ep : 0<e) (pp : ∀ i,0<p i)
    (rp : ∀ i,0<r i) : 0<scaleC p r e := by
  unfold scaleC
  rw [←Finset.prod_mul_distrib]
  exact Finset.prod_pos fun i _ => mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr (pp i)) ep)
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (rp i)) ep)

theorem physicalPhase_value {m} (b : Fin m → ℝ) (e q t : ℝ) (first : Bool) :
    (physicalPhase b e q first).eval t=reflectedPhase first q t*∏ j,(t-b j/e) := by
  simp [physicalPhase,phaseList,joined_nodal,eval_mul,nodal_value,reflectedPhase]

theorem physicalProduct {m} (p r : Fin m → ℝ) (e q t : ℝ) (en : e≠0)
    (pn : ∀ j,p j≠0) (rn : ∀ j,r j≠0) :
    (physicalPhase p e q true).eval t*(physicalPhase r e q false).eval t=
       scaleC p r e*boundedSheet p r e q t := by
  have phase : reflectedPhase true q t*reflectedPhase false q t=Mixed.phaseProduct (-t) q := by
    rw [reflectedPhase_eval true 0 q,reflectedPhase_eval false 0 q]
    exact phase_product _ _
  have multiply (b : Fin m → ℝ) (nz : ∀ i,b i≠0) :
      (∏ j,(t-b j/e))=(∏ j,-b j/e)*∏ j,(1-e*t/b j) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    field_simp [en,nz j]
    ring
  rw [physicalPhase_value,physicalPhase_value,multiply p pn,multiply r rn]
  unfold boundedSheet pairProduct scaleC
  rw [Finset.prod_mul_distrib,←phase]
  ring

def splitCore {m} (B : BoundedNodes) (Z : ScaledNodes m) (v : ℝ×ℝ) : Fin ((4+m)+2) → ℝ :=
  joinNodes (by omega : (4+m)+2=6+m) (fun i => B true (chosen i) v) (fun i => Z i v/v.1)

def missing : Fin 2 → Fin 8 := ![1,6]
def splitRemaining {m} (B : BoundedNodes) (L : ScaledNodes m) (v : ℝ×ℝ) : Fin ((4+m)-2) → ℝ :=
  joinNodes (by omega : (4+m)-2=2+m) (fun i => B true (missing i) v) (fun i => L i v/v.1)
def physicalExternal (B : BoundedNodes) (v : ℝ×ℝ) : Fin 2 → ℝ :=
  fun i => B false (![2,5] i) v

theorem joined_derivative_left {l r n : Nat} (hn : n=l+r) (x : Fin l → ℝ) (y : Fin r → ℝ) (i : Fin l) :
    (nodal (joinNodes hn x y)).derivative.eval (x i)=nodalDerivative x i*∏ j,(x i-y j) := by
  rw [joined_nodal,derivative_mul,eval_add,eval_mul,eval_mul,nodal_at,zero_mul,add_zero,nodal_value]
  exact congrArg (fun v => v*_) (nodalDerivative_eval x i)

theorem joined_derivative_right {l r n : Nat} (hn : n=l+r) (x : Fin l → ℝ) (y : Fin r → ℝ) (i : Fin r) :
    (nodal (joinNodes hn x y)).derivative.eval (y i)=(∏ j,(y i-x j))*nodalDerivative y i := by
  rw [joined_nodal,derivative_mul,eval_add,eval_mul,eval_mul,nodal_at,mul_zero,zero_add,nodal_value]
  exact congrArg (fun v => _*v) (nodalDerivative_eval y i)

theorem compatible_signed_phases {m} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (v : ℝ×ℝ) (a : ℝ) (hyp : Compatible p r B Z v a) (first : Bool) :
    let b := if first then p else r
    let x := splitCore B Z v
    ∀ i,0<x i*phaseMass (s:=4+m) x (-a) (physicalPhase b v.1 v.2 first) i := by
  intro b x i
  let h : (4+m)+2=6+m := by omega
  let old := fun j => B true (chosen j) v
  let far := fun j => Z j v/v.1
  obtain ⟨j,rfl⟩ := (joinEquiv h).surjective i
  have eq (j : Fin 6 ⊕ Fin m) : x (joinEquiv h j)=Sum.elim old far j := joined_at h old far j
  unfold phaseMass
  rw [eq]
  obtain ⟨left,right⟩ := hyp first
  cases j with
  | inl i =>
    change 0<old i*((old i- -a)*(physicalPhase b v.1 v.2 first).eval (old i)/(nodal (joinNodes h old far)).derivative.eval (old i))
    rw [joined_derivative_left,physicalPhase_value]
    cases first <;> exact left i
  | inr i =>
    change 0<far i*((far i- -a)*(physicalPhase b v.1 v.2 first).eval (far i)/(nodal (joinNodes h old far)).derivative.eval (far i))
    rw [joined_derivative_right,physicalPhase_value]
    cases first <;> exact right i

#print axioms physicalProduct
#print axioms compatible_signed_phases

#print axioms factorAtLevel
#print axioms coprime_nodal
end KrylovAnalysis.Mixed.Elevation
end
