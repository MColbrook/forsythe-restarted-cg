module

public import RestartedCG.Rayleigh
public import RestartedCG.FiveNodeVariationalStatement

@[expose] public section


open Polynomial Filter
open scoped BigOperators Topology

namespace ForsytheCG

private theorem normalizedDualAt_eval (K : ℝ[X]) (z x : ℝ) :
    (normalizedDualAt K z).eval x = K.eval x / K.eval z := by
  simp [normalizedDualAt, div_eq_mul_inv, mul_comm]

private theorem normalizedDualAt_eval_self (K : ℝ[X]) (z : ℝ) (hz : K.eval z ≠ 0) :
    (normalizedDualAt K z).eval z = 1 := by
  rw [normalizedDualAt_eval, div_self hz]

private theorem normalizedDualAt_natDegree_le (K : ℝ[X]) (z : ℝ) :
    (normalizedDualAt K z).natDegree ≤ K.natDegree :=
  natDegree_C_mul_le _ _

private theorem normalizedDualAt_orthogonal
    (X : Finset ℝ) (ν : ℝ → ℝ) (K p : ℝ[X]) (z : ℝ)
    (hp : finiteMoment X ν (K * p) = 0) :
    (∑ x ∈ X, ν x * (normalizedDualAt K z).eval x * p.eval x) = 0 := by
  have hsum : (∑ x ∈ X, ν x * (normalizedDualAt K z).eval x * p.eval x) =
      (K.eval z)⁻¹ * finiteMoment X ν (K * p) := by
    simp only [normalizedDualAt_eval, finiteMoment, eval_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [div_eq_mul_inv]
    ring
  rw [hsum, hp, mul_zero]

private theorem sub_of_equal_eval
    (f u : ℝ[X]) (z : ℝ) (n : ℕ) (hn : 0 < n)
    (hf : f.natDegree ≤ n) (hu : u.natDegree ≤ n) (he : f.eval z = u.eval z) :
    ∃ p : ℝ[X], p.natDegree < n ∧ (Polynomial.X - C z) * p = f - u := by
  refine ⟨(f - u) /ₘ (Polynomial.X - C z), ?_, ?_⟩
  · have hfu := natDegree_sub_le f u
    rw [natDegree_divByMonic _ (monic_X_sub_C z), natDegree_X_sub_C]
    omega
  · apply mul_divByMonic_eq_iff_isRoot.mpr
    simp [IsRoot, he]

/-- The normalized dual polynomial minimizes the quadratic form on the
degree-constrained polynomials with value one at the trial point. -/
theorem fiveNodeEnergyMinimum
    (X S : Finset ℝ) (ν : ℝ → ℝ) (K : ℝ[X]) (z : ℝ)
    (hν : ∀ x ∈ X, 0 ≤ ν x) (hS : S.Nonempty) (hK : K.Monic)
    (hdeg : K.natDegree = S.card) (hroot : ∀ ξ ∈ S, K.eval ξ = 0)
    (hortho : ∀ p : ℝ[X], p.natDegree < S.card → finiteMoment X ν (K * p) = 0)
    (hzX : z ∉ X) (hzK : K.eval z ≠ 0) (hz : ∀ ξ ∈ S, ξ ≤ z) :
    (normalizedDualAt K z).natDegree ≤ S.card ∧
    (normalizedDualAt K z).eval z = 1 ∧
    (∀ f : ℝ[X], f.natDegree ≤ S.card → f.eval z = 1 →
      fiveNodeEnergy X ν z (normalizedDualAt K z) ≤ fiveNodeEnergy X ν z f) := by
  have hnd := (normalizedDualAt_natDegree_le K z).trans_eq hdeg
  have hun := normalizedDualAt_eval_self K z hzK
  refine ⟨hnd, hun, ?_⟩
  intro f hf hfz
  obtain ⟨p, hp, hprod⟩ :=
    sub_of_equal_eval f (normalizedDualAt K z) z S.card hS.card_pos hf hnd (hfz.trans hun.symm)
  have hOrtho := normalizedDualAt_orthogonal X ν K p z (hortho p hp)
  have hR := polynomialRayleighUpper_ofOrthogonality X ν S K hν hS hK hdeg hroot
    hortho p hp z hz
  have hPos : 0 ≤ ∑ x ∈ X, ν x * (z - x) * (p.eval x) ^ 2 := by
    have hsum : (∑ x ∈ X, ν x * (z - x) * (p.eval x) ^ 2) =
        z * (∑ x ∈ X, ν x * (p.eval x) ^ 2) - ∑ x ∈ X, ν x * x * (p.eval x) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (by intros; ring)
    rw [hsum]
    exact sub_nonneg.mpr hR
  have hsum : fiveNodeEnergy X ν z f =
      fiveNodeEnergy X ν z (normalizedDualAt K z) -
        2 * (∑ x ∈ X, ν x * (normalizedDualAt K z).eval x * p.eval x) +
        ∑ x ∈ X, ν x * (z - x) * (p.eval x) ^ 2 := by
    rw [fiveNodeEnergy, fiveNodeEnergy, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hz' : z - x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hzX (h.symm ▸ hx))
    have he := congrArg (Polynomial.eval x) hprod
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at he
    have hfe : f.eval x = (normalizedDualAt K z).eval x + (x - z) * p.eval x := by
      linarith only [he]
    rw [hfe]
    field_simp [hz']; ring
  rw [hsum, hOrtho, mul_zero, sub_zero]
  exact le_add_of_nonneg_right hPos

/-- Orthogonality reduces the quadratic form at its minimizer to a Cauchy sum. -/
theorem fiveNodeEnergyCauchy
    (X : Finset ℝ) (ν : ℝ → ℝ) (K : ℝ[X]) (z : ℝ)
    (hdeg : 0 < K.natDegree)
    (hortho : ∀ p : ℝ[X], p.natDegree < K.natDegree → finiteMoment X ν (K * p) = 0)
    (hzX : z ∉ X) (hzK : K.eval z ≠ 0) :
    fiveNodeEnergy X ν z (normalizedDualAt K z) =
      ∑ x ∈ X, ν x * (normalizedDualAt K z).eval x / (z - x) := by
  obtain ⟨p, hp, hprod⟩ := sub_of_equal_eval (normalizedDualAt K z) 1 z K.natDegree
    hdeg (normalizedDualAt_natDegree_le K z) (by simp)
    (by simpa using normalizedDualAt_eval_self K z hzK)
  have hOrtho := normalizedDualAt_orthogonal X ν K p z (hortho p hp)
  have hsum : fiveNodeEnergy X ν z (normalizedDualAt K z) =
      (∑ x ∈ X, ν x * (normalizedDualAt K z).eval x / (z - x)) -
        ∑ x ∈ X, ν x * (normalizedDualAt K z).eval x * p.eval x := by
    rw [fiveNodeEnergy, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hz' : z - x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hzX (h.symm ▸ hx))
    have he := congrArg (Polynomial.eval x) hprod
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one] at he
    field_simp [hz']
    linear_combination ν x * (normalizedDualAt K z).eval x * (-he)
  rw [hsum, hOrtho, sub_zero]

/-- The minimum expressed by the first barycentric interpolation formula for the primal
polynomial. -/
theorem fiveNodeEnergyNodal
    (X : Finset ℝ) (ν : ℝ → ℝ) (K P : ℝ[X]) (z H : ℝ)
    (hdeg : 0 < K.natDegree) (hP : P.degree < X.card)
    (hortho : ∀ p : ℝ[X], p.natDegree < K.natDegree → finiteMoment X ν (K * p) = 0)
    (hzX : z ∉ X) (hzK : K.eval z ≠ 0) (hH : H ≠ 0)
    (hdual : ∀ x ∈ X, ν x * K.eval x =
      P.eval x / (H * (Lagrange.nodal X id).derivative.eval x)) :
    fiveNodeEnergy X ν z (normalizedDualAt K z) =
      P.eval z / (H * (Lagrange.nodal X id).eval z * K.eval z) := by
  let D := Lagrange.nodal X (id : ℝ → ℝ)
  change (∀ x ∈ X, ν x * K.eval x = P.eval x / (H * D.derivative.eval x)) at hdual
  have hinj : Set.InjOn (id : ℝ → ℝ) X := fun _ _ _ _ h ↦ h
  have hdiff : ∀ x ∈ X, z ≠ x := fun x hx he ↦ hzX (he.symm ▸ hx)
  have hD : D.eval z ≠ 0 := by
    dsimp only [D]
    rw [Lagrange.eval_nodal]
    exact Finset.prod_ne_zero_iff.mpr fun x hx ↦ sub_ne_zero.mpr (hdiff x hx)
  have hDer (x : ℝ) (hx : x ∈ X) : D.derivative.eval x ≠ 0 := by
    have hw := Lagrange.nodalWeight_ne_zero hinj hx
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hx] at hw
    change (D.derivative.eval x)⁻¹ ≠ 0 at hw
    exact fun he ↦ hw (by rw [he, inv_zero])
  have hBary := Lagrange.eval_interpolate_not_at_node (fun x ↦ P.eval x) hdiff
  have hinterp := (Lagrange.eq_interpolate hinj hP).symm
  change Lagrange.interpolate X (fun i : ℝ ↦ i) (fun i ↦ P.eval i) = P at hinterp
  rw [hinterp] at hBary
  have hBary' : P.eval z = D.eval z *
      ∑ x ∈ X, (D.derivative.eval x)⁻¹ * (z - x)⁻¹ * P.eval x := by
    rw [hBary]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hx]
    rfl
  calc
    _ = ∑ x ∈ X, ν x * (normalizedDualAt K z).eval x / (z - x) :=
      fiveNodeEnergyCauchy X ν K z hdeg hortho hzX hzK
    _ = (H * K.eval z)⁻¹ *
        ∑ x ∈ X, (D.derivative.eval x)⁻¹ * (z - x)⁻¹ * P.eval x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [normalizedDualAt_eval, div_eq_mul_inv (K.eval x), ← mul_assoc, hdual x hx]
      field_simp [hH, hzK, hDer x hx, sub_ne_zero.mpr (hdiff x hx)]
    _ = _ := by
      change _ = P.eval z / (H * D.eval z * K.eval z)
      rw [hBary']
      field_simp [hH, hzK, hD]

/-- The two-step dual transport evaluates the intermediate trial polynomial. -/
theorem fiveNodeEnergyTransport
    (X : Finset ℝ) (ν₀ ν₂ : ℝ → ℝ) (K₀ K₁ : ℝ[X]) (z H₀ H₁ : ℝ)
    (hK₀ : K₀.eval z ≠ 0) (hK₁ : K₁.eval z ≠ 0) (hH₁ : H₁ ≠ 0)
    (htransport : ∀ x ∈ X,
      ν₂ x * (K₁.eval x) ^ 2 = (H₀ / H₁) * (ν₀ x * (K₀.eval x) ^ 2)) :
    fiveNodeEnergy X ν₂ z (normalizedDualAt K₁ z) =
      (H₀ * (K₀.eval z) ^ 2 / (H₁ * (K₁.eval z) ^ 2)) *
        fiveNodeEnergy X ν₀ z (normalizedDualAt K₀ z) := by
  simp only [fiveNodeEnergy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [normalizedDualAt_eval, div_pow, ← mul_div_assoc]
  rw [htransport x hx]
  field_simp [hH₁, hK₀, hK₁]

/-- The normalized minimum ratios agree with the adjacent ratios of the
products of two consecutive primal evaluations. -/
theorem fiveNodeRatioIdentity
    (P₀ P₁ P₂ K₀ K₁ K₂ H₀ H₁ H₂ D : ℝ)
    (hP₀ : P₀ ≠ 0) (hP₁ : P₁ ≠ 0)
    (hK₀ : K₀ ≠ 0) (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0)
    (hH₀ : H₀ ≠ 0) (hH₁ : H₁ ≠ 0) (hH₂ : H₂ ≠ 0) (hD : D ≠ 0) :
    (P₁ * P₂ * K₁ / (H₂ * K₂)) / (P₀ * P₁ * K₀ / (H₁ * K₁)) =
      (P₂ / (H₂ * D * K₂)) /
        ((H₀ * K₀ ^ 2 / (H₁ * K₁ ^ 2)) * (P₀ / (H₀ * D * K₀))) := by
  field_simp [hP₀, hP₁, hK₀, hK₁, hK₂, hH₀, hH₁, hH₂, hD]

/-- The sign of the first of two successive minima determines the direction of the variational
inequality. -/
theorem fiveNodeRatioMonotone
    (R₀ R₁ m₀ m₂ C : ℝ) (hR₀ : 0 < R₀) (hC : 0 < C)
    (hmin : m₂ ≤ C * m₀) (hr : R₁ / R₀ = m₂ / (C * m₀)) :
    (m₀ < 0 → R₀ ≤ R₁) ∧ (0 < m₀ → R₁ ≤ R₀) := by
  constructor
  · intro hm₀
    have h : 1 ≤ m₂ / (C * m₀) :=
      (le_div_iff_of_neg (mul_neg_of_pos_of_neg hC hm₀)).mpr (by simpa using hmin)
    rw [← hr] at h
    simpa using (le_div_iff₀ hR₀).mp h
  · intro hm₀
    have h : m₂ / (C * m₀) ≤ 1 :=
      (div_le_iff₀ (mul_pos hC hm₀)).mpr (by simpa using hmin)
    rw [← hr] at h
    simpa using (div_le_iff₀ hR₀).mp h

/-- The limiting value and eventual monotonicity of the positive ratios give the logarithmic sign
inequality. -/
theorem fiveNodeLogLimit
    (R : ℕ → ℝ) (h Q D : ℝ) (hh : 0 < h) (hQ : 0 < Q) (hD : D ≠ 0)
    (hR : ∀ᶠ k in atTop, 0 < R k)
    (hmon : ∀ᶠ k in atTop, (0 < D → R k ≤ R (k + 1)) ∧ (D < 0 → R (k + 1) ≤ R k))
    (hlim : Tendsto R atTop (𝓝 (Q / h))) :
    ∀ᶠ k in atTop, Real.log (h * R k / Q) / D ≤ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmon
  filter_upwards [eventually_ge_atTop N, hR] with k hk hkR
  have hlogarg : 0 ≤ h * R k / Q := (div_pos (mul_pos hh hkR) hQ).le
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · have htail (m : ℕ) (hm : k ≤ m) : R m ≤ R k := by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih => exact ((hN m (hk.trans hm)).2 hneg).trans ih
    have hbound : Q / h ≤ R k := le_of_tendsto hlim (eventually_atTop.mpr ⟨k, htail⟩)
    have hunit : 1 ≤ h * R k / Q := by
      have hprod := (div_le_iff₀ hh).mp hbound
      apply (le_div_iff₀ hQ).mpr
      simpa [mul_comm] using hprod
    exact div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hunit) hneg.le
  · have htail (m : ℕ) (hm : k ≤ m) : R k ≤ R m := by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih => exact ih.trans ((hN m (hk.trans hm)).1 hpos)
    have hbound : R k ≤ Q / h := ge_of_tendsto hlim (eventually_atTop.mpr ⟨k, htail⟩)
    have hunit : h * R k / Q ≤ 1 := by
      have hprod := (le_div_iff₀ hh).mp hbound
      apply (div_le_iff₀ hQ).mpr
      simpa [mul_comm] using hprod
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hlogarg hunit) hpos.le

end ForsytheCG
