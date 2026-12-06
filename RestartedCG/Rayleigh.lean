module

public import RestartedCG.ExtremeRoots
public import RestartedCG.RayleighStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace ForsytheCG

/-- Gaussian quadrature through degree 2d-1, where S consists of d distinct
real roots of the monic orthogonal polynomial K. -/
theorem gaussianQuadrature_ofOrthogonality
    (X : Finset ℝ) (ν : ℝ → ℝ) (S : Finset ℝ) (K : ℝ[X])
    (hS : S.Nonempty) (hK : K.Monic) (hdeg : K.natDegree = S.card)
    (hζ : ∀ ξ ∈ S, K.eval ξ = 0)
    (hortho : ∀ q : ℝ[X], q.natDegree < S.card → finiteMoment X ν (K * q) = 0)
    (p : ℝ[X]) (hp : p.natDegree < 2 * S.card) :
    finiteMoment X ν p = ∑ ξ ∈ S, gaussWeight X ν S ξ * p.eval ξ := by
  let r := p %ₘ K
  let q := p /ₘ K
  have hcard : 0 < S.card := hS.card_pos
  have hKne : K ≠ 1 := by
    intro heq
    subst K
    simp at hdeg
    omega
  have hq : q.natDegree < S.card := by
    dsimp [q]
    rw [Polynomial.natDegree_divByMonic p hK, hdeg]
    omega
  have hr : r.natDegree < S.card := by
    simpa [r, hdeg] using Polynomial.natDegree_modByMonic_lt p hK hKne
  have hpqr : r + K * q = p := Polynomial.modByMonic_add_div p K
  have hEval : ∀ ξ ∈ S, r.eval ξ = p.eval ξ := by
    intro ξ hξ
    have h := congrArg (Polynomial.eval ξ) hpqr
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, hζ ξ hξ, zero_mul,
      add_zero] using h
  have hrdeg : r.degree < (S.card : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hr)
  have hinterp :
      r = Lagrange.interpolate S id (fun x ↦ p.eval x) :=
    Lagrange.eq_interpolate_of_eval_eq _ (fun _ _ _ _ h ↦ h) hrdeg hEval
  have hadd : finiteMoment X ν (r + K * q) =
      finiteMoment X ν r + finiteMoment X ν (K * q) := by
    simp only [finiteMoment, Polynomial.eval_add, mul_add, Finset.sum_add_distrib]
  calc
    finiteMoment X ν p = finiteMoment X ν r := by
      calc
        _ = finiteMoment X ν (r + K * q) := congrArg _ hpqr.symm
        _ = _ := by rw [hadd, hortho q hq, add_zero]
    _ = _ := by
      rw [hinterp, Lagrange.interpolate_apply]
      simp only [finiteMoment, gaussWeight, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ξ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring

/-- Nonnegative masses on the original nodes give nonnegative Gaussian
weights. The proof applies exactness to the square of a cardinal polynomial. -/
theorem gaussWeight_nonneg_ofOrthogonality
    (X : Finset ℝ) (ν : ℝ → ℝ) (S : Finset ℝ) (K : ℝ[X])
    (hν : ∀ x ∈ X, 0 ≤ ν x)
    (hS : S.Nonempty) (hK : K.Monic) (hdeg : K.natDegree = S.card)
    (hζ : ∀ ξ ∈ S, K.eval ξ = 0)
    (hortho : ∀ q : ℝ[X], q.natDegree < S.card → finiteMoment X ν (K * q) = 0)
    (ξ : ℝ) (hξ : ξ ∈ S) :
    0 ≤ gaussWeight X ν S ξ := by
  have hInj : Set.InjOn (id : ℝ → ℝ) S := fun _ _ _ _ h ↦ h
  have hp : ((Lagrange.basis S id ξ) ^ 2).natDegree < 2 * S.card := by
    have hcard : 0 < S.card := hS.card_pos
    have hd := Lagrange.natDegree_basis hInj hξ
    exact Polynomial.natDegree_pow_le.trans_lt (by omega)
  have hMoment := gaussianQuadrature_ofOrthogonality X ν S K hS hK hdeg hζ hortho _ hp
  have hsum :
      (∑ η ∈ S, gaussWeight X ν S η * ((Lagrange.basis S id ξ) ^ 2).eval η) =
        gaussWeight X ν S ξ := by
    rw [Finset.sum_eq_single ξ]
    · have hEval : (Lagrange.basis S id ξ).eval ξ = 1 := Lagrange.eval_basis_self hInj hξ
      simp only [Polynomial.eval_pow, hEval, one_pow, mul_one]
    · intro η hη hne
      have hEval : (Lagrange.basis S id ξ).eval η = 0 :=
        Lagrange.eval_basis_of_ne (v := id) hne.symm hη
      simp only [Polynomial.eval_pow, hEval, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
    · exact fun h ↦ (h hξ).elim
  rw [hsum] at hMoment
  rw [← hMoment]
  apply Finset.sum_nonneg
  intro x hx
  rw [Polynomial.eval_pow]
  exact mul_nonneg (hν x hx) (sq_nonneg _)

/-- Every Rayleigh quotient of multiplication by x on polynomials of degree
less than d is bounded above by any upper bound on the d roots of K. The
inequality is expressed before division, so it includes the zero test. -/
theorem polynomialRayleighUpper_ofOrthogonality
    (X : Finset ℝ) (ν : ℝ → ℝ) (S : Finset ℝ) (K : ℝ[X])
    (hν : ∀ x ∈ X, 0 ≤ ν x)
    (hS : S.Nonempty) (hK : K.Monic) (hdeg : K.natDegree = S.card)
    (hζ : ∀ ξ ∈ S, K.eval ξ = 0)
    (hortho : ∀ q : ℝ[X], q.natDegree < S.card → finiteMoment X ν (K * q) = 0)
    (p : ℝ[X]) (hp : p.natDegree < S.card)
    (c : ℝ) (hc : ∀ ξ ∈ S, ξ ≤ c) :
    (∑ x ∈ X, ν x * x * (p.eval x) ^ 2) ≤
      c * (∑ x ∈ X, ν x * (p.eval x) ^ 2) := by
  have hp2 := Polynomial.natDegree_pow_le (p := p) (n := 2)
  have hp2' : (p ^ 2).natDegree < 2 * S.card := hp2.trans_lt (by omega)
  have hpX : (Polynomial.X * p ^ 2).natDegree < 2 * S.card := by
    apply Polynomial.natDegree_mul_le.trans_lt
    rw [Polynomial.natDegree_X]
    omega
  have hnum := gaussianQuadrature_ofOrthogonality X ν S K hS hK hdeg hζ hortho _ hpX
  have hden := gaussianQuadrature_ofOrthogonality X ν S K hS hK hdeg hζ hortho _ hp2'
  simp only [finiteMoment, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_mul, ← mul_assoc] at hnum hden
  rw [hnum, hden, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ξ hξ
  have hW := gaussWeight_nonneg_ofOrthogonality X ν S K hν hS hK hdeg hζ hortho ξ hξ
  nlinarith [mul_nonneg (mul_nonneg hW (sq_nonneg (p.eval ξ))) (sub_nonneg.mpr (hc ξ hξ))]


/-- Dividing K by X-a gives a test polynomial of degree d-1. Testing the orthogonality of K
against it gives the zero first centered moment. The root a must lie outside the given
support, as it does for a root in an open spectral gap. -/
theorem quotientRitzMoment
    (X : Finset ℝ) (ν : ℝ → ℝ) (K : ℝ[X]) (a : ℝ)
    (hdeg : 0 < K.natDegree) (ha : K.eval a = 0) (hgap : a ∉ X)
    (hortho : ∀ q : ℝ[X], q.natDegree < K.natDegree →
      finiteMoment X ν (K * q) = 0) :
    (∑ x ∈ X, ν x * (K.eval x / (x - a)) ^ 2 * (x - a)) = 0 := by
  let q := K /ₘ (Polynomial.X - C a)
  have hq : q.natDegree < K.natDegree := by
    dsimp [q]
    rw [Polynomial.natDegree_divByMonic K (monic_X_sub_C a), natDegree_X_sub_C]
    omega
  have hfactor : (Polynomial.X - C a) * q = K :=
    mul_divByMonic_eq_iff_isRoot.mpr ha
  have heval (x : ℝ) (hx : x ∈ X) : q.eval x = K.eval x / (x - a) := by
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr (fun h ↦ hgap (h ▸ hx))
    have hProduct := congrArg (Polynomial.eval x) hfactor
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hProduct
    apply (eq_div_iff hxa).mpr
    calc
      _ = (x - a) * q.eval x := mul_comm _ _
      _ = K.eval x := hProduct
  calc
    _ = finiteMoment X ν (K * q) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← heval x hx, Polynomial.eval_mul]
      have h := congrArg (Polynomial.eval x) hfactor
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at h
      rw [← h]
      ring
    _ = 0 := hortho q hq

/-- The shifted Rayleigh bound used at the second step of the fixed-gap
argument. The denominator is explicitly assumed to be positive. -/
theorem polynomialRayleighShifted_ofOrthogonality
    (X : Finset ℝ) (ν : ℝ → ℝ) (S : Finset ℝ) (K : ℝ[X])
    (hν : ∀ x ∈ X, 0 ≤ ν x)
    (hS : S.Nonempty) (hK : K.Monic) (hdeg : K.natDegree = S.card)
    (hζ : ∀ ξ ∈ S, K.eval ξ = 0)
    (hortho : ∀ q : ℝ[X], q.natDegree < S.card → finiteMoment X ν (K * q) = 0)
    (p : ℝ[X]) (hp : p.natDegree < S.card)
    (a c : ℝ) (hc : ∀ ξ ∈ S, ξ ≤ c)
    (hden : 0 < ∑ x ∈ X, ν x * (p.eval x) ^ 2) :
    (∑ x ∈ X, ν x * (x - a) * (p.eval x) ^ 2) /
      (∑ x ∈ X, ν x * (p.eval x) ^ 2) ≤ c - a := by
  have hupper :=
    polynomialRayleighUpper_ofOrthogonality X ν S K hν hS hK hdeg hζ hortho p hp c hc
  have hshift :
      (∑ x ∈ X, ν x * (x - a) * (p.eval x) ^ 2) =
        (∑ x ∈ X, ν x * x * (p.eval x) ^ 2) -
        a * (∑ x ∈ X, ν x * (p.eval x) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [div_le_iff₀ hden, hshift, sub_mul]
  exact sub_le_sub_right hupper _


/-- The extreme-root ratio estimate from dual transport and the largest-root Rayleigh bound. The
transport constant is positive and independent of the node. The two early roots a,b are in the
same open gap, with right endpoint alpha. The latest extreme root c bounds every root of K₂
from above. -/
theorem transportedPolynomialGapRatio
    (X S : Finset ℝ) (ν₀ ν₂ : ℝ → ℝ) (K₀ K₁ K₂ : ℝ[X]) (a b c left α C : ℝ)
    (hgap : ∀ x ∈ X, x ≤ left ∨ α ≤ x)
    (ha : left < a ∧ a < α) (hb : left < b ∧ b < α)
    (hν₀ : ∀ x ∈ X, 0 < ν₀ x) (hν₂ : ∀ x ∈ X, 0 ≤ ν₂ x)
    (hK₀ : 0 < K₀.natDegree) (hdeg₁ : K₁.natDegree = S.card)
    (hroot₀ : K₀.eval a = 0) (hroot₁ : K₁.eval b = 0)
    (hS : S.Nonempty) (hK₂ : K₂.Monic) (hdeg₂ : K₂.natDegree = S.card)
    (hroot₂ : ∀ ξ ∈ S, K₂.eval ξ = 0) (hc : ∀ ξ ∈ S, ξ ≤ c)
    (hortho₀ : ∀ q : ℝ[X], q.natDegree < K₀.natDegree → finiteMoment X ν₀ (K₀ * q) = 0)
    (hortho₂ : ∀ q : ℝ[X], q.natDegree < S.card → finiteMoment X ν₂ (K₂ * q) = 0)
    (hC : 0 < C)
    (htransport : ∀ x ∈ X, ν₂ x * (K₁.eval x) ^ 2 = C * (ν₀ x * (K₀.eval x) ^ 2))
    (hactive : ∃ x ∈ X, K₀.eval x ≠ 0) :
    (α - c) / (α - b) ≤ (α - b) / (α - a) := by
  let q := K₁ /ₘ (Polynomial.X - Polynomial.C b)
  let μ : ℝ → ℝ := fun x ↦ ν₀ x * (K₀.eval x / (x - a)) ^ 2
  let r : ℝ → ℝ := fun x ↦ (x - a) / (x - b)
  have hcard : 0 < S.card := hS.card_pos
  have hq : q.natDegree < S.card := by
    dsimp [q]
    rw [Polynomial.natDegree_divByMonic K₁ (monic_X_sub_C b), natDegree_X_sub_C, hdeg₁]
    omega
  have hfactor : (Polynomial.X - Polynomial.C b) * q = K₁ :=
    mul_divByMonic_eq_iff_isRoot.mpr hroot₁
  have hxa (x : ℝ) (hx : x ∈ X) : x ≠ a := by
    rcases hgap x hx with h | h
    · exact ne_of_lt (h.trans_lt ha.1)
    · exact ne_of_gt (ha.2.trans_le h)
  have hxb (x : ℝ) (hx : x ∈ X) : x ≠ b := by
    rcases hgap x hx with h | h
    · exact ne_of_lt (h.trans_lt hb.1)
    · exact ne_of_gt (hb.2.trans_le h)
  have heval (x : ℝ) (hx : x ∈ X) : q.eval x = K₁.eval x / (x - b) := by
    have hProduct := congrArg (Polynomial.eval x) hfactor
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hProduct
    apply (eq_div_iff (sub_ne_zero.mpr (hxb x hx))).mpr
    calc
      _ = (x - b) * q.eval x := mul_comm _ _
      _ = K₁.eval x := hProduct
  have hm : ∀ x ∈ X, 0 ≤ μ x := fun x hx ↦ mul_nonneg (hν₀ x hx).le (sq_nonneg _)
  have hw (x : ℝ) (hx : x ∈ X) : ν₂ x * (q.eval x) ^ 2 = C * (μ x * r x ^ 2) := by
    calc
      _ = (ν₂ x * (K₁.eval x) ^ 2) / (x - b) ^ 2 := by
        rw [heval x hx, div_pow, mul_div_assoc]
      _ = (C * (ν₀ x * (K₀.eval x) ^ 2)) / (x - b) ^ 2 := by rw [htransport x hx]
      _ = _ := by
        dsimp [μ, r]
        field_simp [sub_ne_zero.mpr (hxa x hx), sub_ne_zero.mpr (hxb x hx)]
  have hden : 0 < ∑ x ∈ X, μ x * r x ^ 2 := by
    refine Finset.sum_pos' (fun x hx ↦ mul_nonneg (hm x hx) (sq_nonneg _)) ?_
    obtain ⟨x, hx, hvalue⟩ := hactive
    exact ⟨x, hx, mul_pos
      (mul_pos (hν₀ x hx) (sq_pos_of_ne_zero (div_ne_zero hvalue (sub_ne_zero.mpr (hxa x hx)))))
      (sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr (hxa x hx)) (sub_ne_zero.mpr (hxb x hx))))⟩
  have hscaleDen : (∑ x ∈ X, ν₂ x * (q.eval x) ^ 2) =
      C * (∑ x ∈ X, μ x * r x ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hw
  have hscaleNum : (∑ x ∈ X, ν₂ x * (x - b) * (q.eval x) ^ 2) =
      C * (∑ x ∈ X, μ x * ((x - a) ^ 2 / (x - b))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    calc
      _ = (ν₂ x * (q.eval x) ^ 2) * (x - b) := by ring
      _ = (C * (μ x * r x ^ 2)) * (x - b) := by rw [hw x hx]
      _ = _ := by
        dsimp [r]
        field_simp [sub_ne_zero.mpr (hxb x hx)]
  have hden₂ : 0 < ∑ x ∈ X, ν₂ x * (q.eval x) ^ 2 := by
    rw [hscaleDen]
    exact mul_pos hC hden
  have hquot :=
    polynomialRayleighShifted_ofOrthogonality X ν₂ S K₂ hν₂ hS hK₂ hdeg₂ hroot₂ hortho₂ q hq b c hc hden₂
  rw [hscaleNum, hscaleDen, mul_div_mul_left _ _ hC.ne'] at hquot
  refine extremeRootRayleighStep X μ a b c α ha.2 hb.2
    (fun x hx ↦ (hxb x hx).symm) hm ?_ ?_ ?_ hden hquot
  · intro x hx
    rcases hgap x hx with h | h
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (h.trans ha.1.le))
        (sub_nonpos.mpr (h.trans hb.1.le))
    · exact div_nonneg (sub_nonneg.mpr (ha.2.le.trans h)) (sub_nonneg.mpr (hb.2.le.trans h))
  · intro x hx
    rcases hgap x hx with h | h
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (h.trans (ha.1.trans ha.2).le))
        (sub_nonpos.mpr (h.trans hb.1.le))
    · exact div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hb.2.le.trans h))
  · have hNot : a ∉ X := fun haX ↦ hxa a haX rfl
    exact quotientRitzMoment X ν₀ K₀ a hK₀ hroot₀ hNot hortho₀

end ForsytheCG
