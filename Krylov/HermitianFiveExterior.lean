module
public import Krylov.HermitianInterpolator
public import RestartedCG.LogCancellation

/-! # The external reciprocal nodes of a charged five-node face

The finite interpolation argument is due to Colbrook, Stepaniants and Townsend
(`RestartedCG.interpolationCancellation_witness`). Reversal of a residual variation contributes
the positive factor `(1/x)^6`.
-/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem five_no_opposite_nodal_signs {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i≠0) (r : SignedRun 3 x y p)
    (hp : ∀ k i, 0<weights y k i) {Q : ℝ[X]} {h : ℝ} (hh1 : h<1)
    (hH : Tendsto (fun k ↦ energy x (weights y k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j, Tendsto (fun k ↦ (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j)))
    (J : Finset ι) (hj5 : J.card=5) (hj : ∀ i∈J, Q.eval (x i)=h)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {b : ℕ} {W : ι → ℝ}
    (hW : Tendsto (fun k ↦ weights y (2*φ k+b)) atTop (𝓝 W))
    (hc : ∀ i∈J, 0<W i) :
    let z := fun i ↦ (x i)⁻¹
    let D := Lagrange.nodal J z
    ∀ g₁ g₂, g₁∉J → g₂∉J → Q.eval (x g₁) = -h → Q.eval (x g₂) = -h →
      D.eval (z g₁)<0 → 0<D.eval (z g₂) → False := by
  intro z D g₁ g₂ h₁ h₂ q₁ q₂ d₁ d₂
  have hne : g₁ ≠ g₂ := fun e ↦ (lt_asymm d₁ (e ▸ d₂))
  let V := ({g₁,g₂} : Finset ι)
  have hJV : Disjoint J V := by simp [V,Finset.disjoint_insert_right,h₁,h₂]
  let m := D.eval (z g₂)-D.eval (z g₁)
  have hm : 0 < m := sub_pos.mpr (d₁.trans d₂)
  let c := fun i : ι ↦ if i=g₁ then D.eval (z g₂)/m else -D.eval (z g₁)/m
  have hpV i (_hi : i∈V) : 0≤c i := by
    dsimp only [c]; split_ifs
    · exact (div_pos d₂ hm).le
    · exact (div_pos (neg_pos.mpr d₁) hm).le
  have hcV : ∑ i∈V, c i=1 := by
    simp [V,c,hne,Ne.symm hne,←add_div,m,sub_eq_add_neg]; linarith
  have hcan (R : ℝ[X]) (hR : R.degree < (6-J.card : ℕ)) :
      ∑ i∈V, c i*D.eval (z i)*R.eval (z i)=0 := by
    have hdeg : R.degree<1 := by simpa [hj5] using hR
    have hd : R.natDegree=0 := by
      by_cases hz : R=0
      · simp [hz]
      · rw [degree_eq_natDegree hz] at hdeg
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hdeg))
    have hconst := eq_C_of_natDegree_eq_zero hd
    have hval (t : ℝ) : R.eval t=R.coeff 0 := by conv_lhs => rw [hconst,eval_C]
    simp [V,c,hne,Ne.symm hne,hval]; ring
  obtain ⟨a,ha,hSum,hrep⟩ := interpolationCancellation_witness J V J z c 6
    (inv_injective.comp hx).injOn (Finset.Subset.refl _) hJV (by omega) hpV hcV hcan
  let a' := fun i ↦ a i * (z i)^6
  have hzp i : 0 < (z i)^6 := by
    rw [show 6=3*2 by decide,pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero _ (inv_ne_zero (hx0 i)))
  have haV i (hi : i∈V) : 0 ≤ a i :=
    ha i (Finset.mem_union_right _ hi) (fun j ↦ Finset.disjoint_left.mp hJV j hi)
  have hap i (hi : i∈V) : 0≤a' i := mul_nonneg (haV i hi) (hzp i).le
  have some_pos : ∃ i∈V, 0<a i := by
    by_contra! hbad
    have hs := Finset.sum_nonpos hbad
    linarith
  obtain ⟨i,hi,hi'⟩ := some_pos
  have hB : 0 < ∑ i∈V, a' i :=
    (mul_pos hi' (hzp i)).trans_le (Finset.single_le_sum hap hi)
  have hneg i (hi : i∈V) : Q.eval (x i) = -h := by
    rcases (show i=g₁ ∨ i=g₂ by simpa [V] using hi) with rfl|rfl <;> assumption
  have hcancel (F : ℝ[X]) (h0 : F.eval 0=0) (hd : F.natDegree ≤ 2*3) :
      (∑ i∈J, a' i*F.eval (x i))=∑ i∈V, a' i*F.eval (x i) := by
    have hr := hrep (reflect 6 F) (reflect_variation (by decide) F h0 hd)
    have hev i : a i*(reflect 6 F).eval (z i)=a' i*F.eval (x i) := by
      rw [reverse_eval hd (inv_ne_zero (hx0 i))]
      simp only [z,inv_inv,a']; ring
    simpa only [hev] using hr
  obtain ⟨j,hj',_,hzero⟩ := interpolation_log_obstruction hx hx0 r hh1 hH hQ J V a'
    hJV hj hneg (fun k i _ ↦ hp k i) hap hB hcancel hφ hW
  exact (hc _ hj').ne' hzero

end ForsytheKrylov.Hermitian
