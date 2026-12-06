module
public import Krylov.FixedGapContract
public import RestartedCG.DualTransport
public import RestartedCG.FiniteDualInterpolation
public import RestartedCG.DualExtremeLimitOnTail

@[expose] public section
noncomputable section
namespace ForsytheKrylov.FixedGap
open FixedGapContract Filter Polynomial
open scoped Topology

private theorem productLimit (H : ℕ → ℝ) (P : ℕ → ℝ[X]) (b : ℝ) (hb : positiveLevel H P b) :
    Tendsto (fun n ↦ (P n).eval b*(P (n+1)).eval b/H (n+1)) atTop (𝓝 1) := by
  obtain ⟨h, Pe, Po, hh, hH, he, ho, heq⟩ := hb
  rw [eval_mul] at heq
  let f := fun n ↦ (P n).eval b * (P (n+1)).eval b
  have hEven : Tendsto (fun k ↦ f (2*k)) atTop (𝓝 h) := by
    simpa only [f, heq] using (he b).mul (ho b)
  have hOdd : Tendsto (fun k ↦ f (2*k+1)) atTop (𝓝 h) := by
    have ht := (ho b).mul ((he b).comp (tendsto_add_atTop_nat 1))
    simpa only [f,Function.comp_def,Nat.mul_add,Nat.mul_one,
      show ∀ k : ℕ, 2*k+1+1=2*k+2 by omega,mul_comm (Po.eval b),heq] using ht
  have hAll : Tendsto f atTop (𝓝 h) := by
    apply tendsto_def.mpr
    intro S hS
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hEven.eventually hS)
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hOdd.eventually hS)
    apply eventually_atTop.mpr
    refine ⟨2*(N+M),?_⟩
    intro k hk
    change S (f k)
    by_cases hp : k%2 = 0
    · have heqk : k = 2*(k/2) := by omega
      simpa only [← heqk] using hN (k/2) (by omega)
    · have heqk : k = 2*(k/2)+1 := by omega
      simpa only [← heqk] using hM (k/2) (by omega)
  have hdiv := hAll.div (hH.comp (tendsto_add_atTop_nat 1)) hh.ne'
  change Tendsto (fun n ↦ f n / H (n+1)) atTop (𝓝 (h/h)) at hdiv
  rw [div_self hh.ne'] at hdiv
  exact hdiv

theorem fixedGap : FixedGapContract.FixedGap := by
  classical
  intro X s w P hs hX hw hunit hP horth hstep K l r right a hl hr hgap hTail hE
  let d := X.card - s - 1
  let H := fun k ↦ energy X (w k) (P k)
  let D := Lagrange.nodal X id
  let ν := fun k x ↦ ((D.derivative.eval x)^2*w k x)⁻¹
  have hd : d < X.card := by dsimp [d]; omega
  have hH k : 0 < H k := by
    have hn : 0 ≤ H k := Finset.sum_nonneg (fun i hi ↦ mul_nonneg (hw k i hi).le (sq_nonneg _))
    refine lt_of_le_of_ne hn ?_
    intro hz
    have hzero (x) (hx : x ∈ X) : w (k+1) x = 0 := by
      rw [hstep k x hx]
      change _ / H k = 0
      rw [←hz, div_zero]
    have hsum := Finset.sum_eq_zero hzero
    linarith only [hsum,hunit (k+1)]
  have hD {x} (hx : x ∈ X) : D.derivative.eval x ≠ 0 := by
    have hw := Lagrange.nodalWeight_ne_zero (v:=id) Function.injective_id.injOn hx
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hx] at hw
    intro hz
    exact hw (by rw [show (Lagrange.nodal X id).derivative.eval (id x) = 0 from hz,inv_zero])
  have hx (n) : (K n).Monic ∧ (K n).natDegree=d ∧
      (∀ x ∈ X, w n x*(P n).eval x = H n*(K n).eval x / D.derivative.eval x) ∧
      (∀ F : ℝ[X], F.degree < d → ∑ x ∈ X, ν n x*(K n).eval x*F.eval x = 0) := by
    obtain ⟨Q,hm,hdQ,hrel,ho⟩ := RestartedCG.finiteOrthogonalDuality X id (w n) s (P n) (H n)
      Function.injective_id.injOn hX (hw n) (hP n).1 (hP n).2 (hH n) rfl (horth n)
    have hdeg : Q.degree < (X.card : WithBot ℕ) := by
      rw [degree_eq_natDegree hm.ne_zero,hdQ]
      exact_mod_cast hd
    have hrec : Q=K n := RestartedCG.finiteDualInterpolationRecovery X id (w n) _ _ Q
      Function.injective_id.injOn (hH n).ne' hdeg hrel
    exact hrec ▸ ⟨hm,hdQ,hrel,ho⟩
  have hPne k x (hx : x ∈ X) : (P k).eval x ≠ 0 := by
    intro hp
    have h := hstep k x hx
    simp [hp] at h
    exact (hw (k+1) x hx).ne' h
  have hKne k x (hmem : x ∈ X) : (K k).eval x ≠ 0 := by
    intro hk
    have h := (hx k).2.2.1 x hmem
    rw [hk,mul_zero,zero_div] at h
    exact mul_ne_zero (hw k x hmem).ne' (hPne k x hmem) h
  have htr k x (hmem : x ∈ X) :=
    RestartedCG.dualWeightTransport (D.derivative.eval x) (w k x) (w (k+1) x) (w (k+2) x)
      ((P k).eval x) ((P (k+1)).eval x) ((K k).eval x) ((K (k+1)).eval x) (H k) (H (k+1))
      (hD hmem) (hw k x hmem) (hw (k+2) x hmem) (hH k) (hH (k+1))
      (hstep k x hmem) (hstep (k+1) x hmem) ((hx k).2.2.1 x hmem) ((hx (k+1)).2.2.1 x hmem)
  apply RestartedCG.dualExtremeMonotoneOnTail X K ν (fun k ↦ H k/H (k+1)) a d l r right hd hl hr hgap
  · intro n
    exact ⟨(hx n).2.1,(hx n).1⟩
  · intro n x hmem
    exact inv_pos.mpr (mul_pos (sq_pos_of_ne_zero (hD hmem)) (hw n x hmem))
  · exact hKne
  · intro n q hdeg
    simpa only [ForsytheCG.finiteMoment,eval_mul,mul_assoc] using
      (hx n).2.2.2 q ((degree_le_natDegree).trans_lt (by exact_mod_cast hdeg))
  · intro n
    exact div_pos (hH n) (hH (n+1))
  · intro n x hmem
    have h := (htr n x hmem).2
    change ν (n+2) x = H n/H (n+1)*ν n x*((K n).eval x/(K (n+1)).eval x)^2 at h
    rw [h]
    field_simp [hKne (n+1) x hmem]
  · exact hTail
  · let b := if right then r else l
    have hb : b ∈ X := by cases right <;> assumption
    apply (productLimit H P b hE).congr'
    filter_upwards with n
    have h := (htr n b hb).1
    change (P n).eval b * (P (n+1)).eval b / H (n+1) = (K (n+1)).eval b / (K n).eval b
    field_simp [(hH (n+1)).ne',hKne n b hb]
    linear_combination h

#print axioms fixedGap
end ForsytheKrylov.FixedGap
