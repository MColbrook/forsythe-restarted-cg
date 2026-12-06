module

public import Mathlib

@[expose] public section

/-! The signed-mass and positive residual-weight coordinates. -/

open Polynomial
open scoped BigOperators

namespace KrylovAnalysis.Signed

variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def total (t μ : ι → ℝ) : ℝ := ∑ i, μ i / t i

noncomputable def weight (t μ : ι → ℝ) (i : ι) : ℝ := (μ i / t i) / total t μ

def SameSign (t μ : ι → ℝ) : Prop :=
  (∀ i, 0 < μ i / t i) ∨ (∀ i, μ i / t i < 0)

theorem total_ne_zero {t μ : ι → ℝ} (hs : SameSign t μ) : total t μ ≠ 0 := by
  rcases hs with h | h
  · exact ne_of_gt (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty)
  · exact ne_of_lt (Finset.sum_neg (fun i _ => h i) Finset.univ_nonempty)

theorem weight_pos {t μ : ι → ℝ} (hs : SameSign t μ) (i : ι) : 0 < weight t μ i := by
  rcases hs with h | h
  · exact div_pos (h i) (Finset.sum_pos (fun j _ => h j) Finset.univ_nonempty)
  · exact div_pos_of_neg_of_neg (h i) (Finset.sum_neg (fun j _ => h j) Finset.univ_nonempty)

theorem sum_weight {t μ : ι → ℝ} (hs : SameSign t μ) : (∑ i, weight t μ i) = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self (total_ne_zero hs)

omit [Nonempty ι] in
private theorem node_mul_weight {t μ : ι → ℝ} (ht : ∀ i, t i ≠ 0) (i : ι) :
    t i * weight t μ i = μ i / total t μ := by
  simp [weight,mul_div_assoc',ht i]

theorem recover_mass {t μ : ι → ℝ} (hs : SameSign t μ) (ht : ∀ i, t i ≠ 0)
    (hm : (∑ i, μ i) = 1) (i : ι) :
    t i * weight t μ i / (∑ j, t j * weight t μ j) = μ i := by
  simp only [node_mul_weight ht, ← Finset.sum_div,hm]
  field_simp [total_ne_zero hs]

noncomputable def update (μ f : ι → ℝ) (i : ι) : ℝ :=
  μ i * (f i)^2 / (∑ j, μ j * (f j)^2)

/-- After either representation multiplies each mass by the square of the
same scalar multiplier and normalises, the coordinate change still agrees. -/
theorem update_commutes {t μ f : ι → ℝ} (hs : SameSign t μ)
    (hF : (∑ j, μ j*(f j)^2) ≠ 0) (i : ι) :
    weight t (update μ f) i = update (weight t μ) f i := by
  let T := total t μ
  let B := ∑ j, μ j*(f j)^2
  let S := ∑ j, (μ j/t j)*(f j)^2
  have T0 : T ≠ 0 := total_ne_zero hs
  have B0 : B ≠ 0 := hF
  have total' : total t (update μ f) = S/B := by
    unfold total update S B
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have wt : (∑ j, weight t μ j * (f j)^2) = S/T := by
    unfold weight S T
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (μ i*(f i)^2/B/t i)/total t (update μ f) =
    ((μ i/t i)/T)*(f i)^2/(∑ j, weight t μ j*(f j)^2)
  rw [total',wt]
  by_cases s0 : S = 0
  · simp [s0]
  · field_simp [T0,B0,s0]

omit [Nonempty ι] in
/-- The orthogonality equations for a signed measure force a monic
polynomial to be nonzero at zero when strictly more than its degree
many distinct active nonzero nodes have masses of common relative sign. -/
theorem orthogonal_ne_zero_at_zero_of_ne_zero {t μ : ι → ℝ} (hs : SameSign t μ)
    (ht : ∀ i, t i ≠ 0) (hinj : Function.Injective t) (P : ℝ[X]) (hm : P ≠ 0)
    (hd : P.natDegree < Fintype.card ι)
    (orth : ∀ v : ℝ[X], v.natDegree < P.natDegree →
      (∑ i, μ i * P.eval (t i) * v.eval (t i)) = 0) :
    P.eval 0 ≠ 0 := by
  intro hz
  obtain ⟨v,hPv⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero P).trans hz)
  have vn : v ≠ 0 := fun h => hm (by simp [hPv,h])
  have vd : v.natDegree < P.natDegree := by rw [hPv,natDegree_X_mul vn]; omega
  have hsum := orth v vd
  have ve (i : ι) : v.eval (t i) = P.eval (t i) / t i := by
    rw [hPv,eval_mul,eval_X]
    field_simp [ht i]
  have z : (∑ i, (μ i / t i)*(P.eval (t i))^2) = 0 := by
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [ve i]
    ring
  have evals : ∀ i, P.eval (t i) = 0 := by
    rcases hs with h | h
    · have he := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ Finset.univ) => mul_nonneg (h i).le (sq_nonneg (P.eval (t i))))).1 z
      intro i
      simpa only [sq_eq_zero_iff] using (mul_eq_zero.mp (he i (Finset.mem_univ i)) |>.resolve_left (h i).ne')
    · have he := (Finset.sum_eq_zero_iff_of_nonpos
        (fun i (_ : i ∈ Finset.univ) => mul_nonpos_of_nonpos_of_nonneg (h i).le (sq_nonneg (P.eval (t i))))).1 z
      intro i
      simpa only [sq_eq_zero_iff] using (mul_eq_zero.mp (he i (Finset.mem_univ i)) |>.resolve_left (h i).ne)
  exact hm (eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj evals hd)

omit [Nonempty ι] in
theorem orthogonal_ne_zero_at_zero {t μ : ι → ℝ} (hs : SameSign t μ)
    (ht : ∀ i, t i ≠ 0) (hinj : Function.Injective t) (P : ℝ[X]) (hm : P.Monic)
    (hd : P.natDegree < Fintype.card ι)
    (orth : ∀ v : ℝ[X], v.natDegree < P.natDegree →
      (∑ i, μ i * P.eval (t i) * v.eval (t i)) = 0) : P.eval 0 ≠ 0 :=
  orthogonal_ne_zero_at_zero_of_ne_zero hs ht hinj P hm.ne_zero hd orth

noncomputable def normalized (P : ℝ[X]) : ℝ[X] := C ((P.eval 0)⁻¹) * P

noncomputable def energy (t w : ι → ℝ) (p : ℝ[X]) : ℝ :=
  ∑ i, w i * (p.eval (t i))^2

omit [Nonempty ι] in
/-- Orthogonality of the degree-s monic polynomial for the signed masses
implies the GMRES minimum for every polynomial of admissible degree and value
one at zero. The squared-norm difference is the weighted squared distance. -/
theorem minimum_residual {t μ : ι → ℝ} (hs : SameSign t μ)
    (ht : ∀ i, t i ≠ 0) (hinj : Function.Injective t) (P : ℝ[X]) (hm : P.Monic)
    (hd : P.natDegree < Fintype.card ι)
    (orth : ∀ v : ℝ[X], v.natDegree < P.natDegree →
      (∑ i, μ i * P.eval (t i) * v.eval (t i)) = 0)
    (q : ℝ[X]) (hdeg : q.natDegree ≤ P.natDegree) (hq : q.eval 0 = 1) :
    (normalized P).eval 0 = 1 ∧
    energy t (weight t μ) q =
      energy t (weight t μ) (normalized P) + energy t (weight t μ) (q - normalized P) := by
  have p0 := orthogonal_ne_zero_at_zero hs ht hinj P hm hd orth
  have h1 : (normalized P).eval 0 = 1 := by simp [normalized,p0]
  refine ⟨h1,?_⟩
  let D := q-normalized P
  have ddeg : D.natDegree ≤ P.natDegree := by
    apply (natDegree_sub_le _ _).trans (max_le hdeg ?_)
    exact (natDegree_C_mul_le _ _)
  obtain ⟨v,dv⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero D).trans (by simp [D,hq,h1]))
  by_cases vn : v = 0
  · have dz : q-normalized P = 0 := by simpa [D,vn] using dv
    simp [sub_eq_zero.mp dz,energy]
  have vd : v.natDegree < P.natDegree := by
    rw [dv,natDegree_X_mul vn] at ddeg
    omega
  have ev (i : ι) : D.eval (t i) = t i * v.eval (t i) := by simp [dv]
  let w := weight t μ
  have vanish : (∑ i, w i*(normalized P).eval (t i)*D.eval (t i)) = 0 := by
    calc
      _ = ∑ i, (((P.eval 0)⁻¹ / total t μ) * (μ i * P.eval (t i) * v.eval (t i))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ev,normalized,eval_mul,eval_C]
        have hw := node_mul_weight (μ:=μ) ht i
        calc
          _ = ((t i)*w i) * ((P.eval 0)⁻¹ * P.eval (t i) * v.eval (t i)) := by ring
          _ = _ := by rw [show (t i)*w i = μ i / total t μ from hw]; ring
      _ = 0 := by rw [← Finset.mul_sum,orth v vd,mul_zero]
  change (∑ i, w i*(q.eval (t i))^2) = (∑ i, w i*((normalized P).eval (t i))^2) +
    ∑ i, w i*(D.eval (t i))^2
  calc
    _ = ∑ i, ((w i*((normalized P).eval (t i))^2 + w i*(D.eval (t i))^2) +
      2 * (w i*(normalized P).eval (t i)*D.eval (t i))) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [D,eval_sub]
        ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,vanish]; ring

#print axioms recover_mass
#print axioms update_commutes
#print axioms orthogonal_ne_zero_at_zero
#print axioms minimum_residual

end KrylovAnalysis.Signed
