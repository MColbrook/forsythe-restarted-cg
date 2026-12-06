module

public import ProofProject.FourNodeGeometry

@[expose] public section


/-!
# Exact restart-two identities on a four-node face
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The nodal quartic of a four-node spectral face. -/
def fourNodeNodal (lam : ι → ℝ) (S : Finset ι) : Polynomial ℝ :=
  Lagrange.nodal S lam

/-- The product of the two consecutive monic restart-two factors. -/
def fourNodeBlockPolynomial (lam y z : ι → ℝ) : Polynomial ℝ :=
  twoMonicPolynomial lam (spectralWeight y) *
    twoMonicPolynomial lam (spectralWeight z)

/-- The cubic defect coefficient. -/
def fourNodeDefectCoeff (lam : ι → ℝ) (S : Finset ι)
    (y z : ι → ℝ) : ℝ :=
  (fourNodeBlockPolynomial lam y z - fourNodeNodal lam S).coeff 3

/-- The divided difference `K_α = (R-R(α))/(X-α)`. -/
def fourNodeSecant (lam : ι → ℝ) (S : Finset ι) (a : ℝ) : Polynomial ℝ :=
  (fourNodeNodal lam S - Polynomial.C ((fourNodeNodal lam S).eval a)) /ₘ
    (Polynomial.X - Polynomial.C a)

theorem fourNodeSecant_mul (lam : ι → ℝ) (S : Finset ι) (a : ℝ) :
    (Polynomial.X - Polynomial.C a) * fourNodeSecant lam S a =
      fourNodeNodal lam S - Polynomial.C ((fourNodeNodal lam S).eval a) := by
  unfold fourNodeSecant
  apply Polynomial.mul_divByMonic_eq_iff_isRoot.mpr
  simp [Polynomial.IsRoot]

theorem fourNodeSecant_natDegree (lam : ι → ℝ) {S : Finset ι}
    (hS : S.card = 4) (a : ℝ) :
    (fourNodeSecant lam S a).natDegree = 3 := by
  let R := fourNodeNodal lam S
  have hR : Polynomial.IsMonicOfDegree R 4 := by
    refine ⟨?_, ?_⟩
    · dsimp [R, fourNodeNodal]
      simpa [hS] using Lagrange.natDegree_nodal (s := S) (v := lam)
    · exact Lagrange.nodal_monic
  have hnum : Polynomial.IsMonicOfDegree
      (R - Polynomial.C (R.eval a)) 4 := by
    apply hR.sub
    simp
  unfold fourNodeSecant
  rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C a),
    hnum.natDegree_eq]
  simp

theorem fourNodeSecant_coeff_three (lam : ι → ℝ) {S : Finset ι}
    (hS : S.card = 4) (a : ℝ) :
    (fourNodeSecant lam S a).coeff 3 = 1 := by
  let K := fourNodeSecant lam S a
  let R := fourNodeNodal lam S
  have hKdeg : K.natDegree = 3 := fourNodeSecant_natDegree lam hS a
  have hK4 : K.coeff 4 = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [hKdeg]
    omega
  have hR4 : R.coeff 4 = 1 := by
    have hR : Polynomial.IsMonicOfDegree R 4 := by
      refine ⟨?_, ?_⟩
      · dsimp [R, fourNodeNodal]
        simpa [hS] using Lagrange.natDegree_nodal (s := S) (v := lam)
      · exact Lagrange.nodal_monic
    exact (Polynomial.isMonicOfDegree_iff R 4).mp hR |>.2
  have hs := congrArg (fun p : Polynomial ℝ ↦ p.coeff 4)
    (fourNodeSecant_mul lam S a)
  change ((Polynomial.X - Polynomial.C a) * K).coeff 4 =
    (R - Polynomial.C (R.eval a)).coeff 4 at hs
  rw [show 4 = 3 + 1 by omega, Polynomial.coeff_X_sub_C_mul] at hs
  simp only [Polynomial.coeff_sub] at hs
  rw [hK4, hR4] at hs
  norm_num at hs
  exact hs

theorem fourNodeSecant_coeff_two (lam : ι → ℝ) {S : Finset ι}
    (hS : S.card = 4) (a : ℝ) :
    (fourNodeSecant lam S a).coeff 2 =
      (fourNodeNodal lam S).coeff 3 + a := by
  let K := fourNodeSecant lam S a
  let R := fourNodeNodal lam S
  have hs := congrArg (fun p : Polynomial ℝ ↦ p.coeff 3)
    (fourNodeSecant_mul lam S a)
  change ((Polynomial.X - Polynomial.C a) * K).coeff 3 =
    (R - Polynomial.C (R.eval a)).coeff 3 at hs
  rw [show 3 = 2 + 1 by omega, Polynomial.coeff_X_sub_C_mul] at hs
  simp only [Polynomial.coeff_sub] at hs
  have hK3 : K.coeff 3 = 1 := fourNodeSecant_coeff_three lam hS a
  rw [hK3] at hs
  norm_num at hs
  dsimp [K, R] at hs ⊢
  linarith

theorem fourNodeSecant_coeff_one (lam : ι → ℝ) {S : Finset ι}
    (hS : S.card = 4) (a : ℝ) :
    (fourNodeSecant lam S a).coeff 1 =
      (fourNodeNodal lam S).coeff 2 +
        (fourNodeNodal lam S).coeff 3 * a + a ^ 2 := by
  let K := fourNodeSecant lam S a
  let R := fourNodeNodal lam S
  have hs := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2)
    (fourNodeSecant_mul lam S a)
  change ((Polynomial.X - Polynomial.C a) * K).coeff 2 =
    (R - Polynomial.C (R.eval a)).coeff 2 at hs
  rw [show 2 = 1 + 1 by omega, Polynomial.coeff_X_sub_C_mul] at hs
  simp only [Polynomial.coeff_sub] at hs
  have hK2 : K.coeff 2 = R.coeff 3 + a := by
    simpa [K, R] using fourNodeSecant_coeff_two lam hS a
  rw [hK2] at hs
  norm_num at hs
  dsimp [K, R] at hs ⊢
  nlinarith

@[simp]
theorem twoMonicPolynomial_coeff_zero (lam w : ι → ℝ) :
    (twoMonicPolynomial lam w).coeff 0 = twoMonicConstantCoeff lam w := by
  simp [twoMonicPolynomial]

@[simp]
theorem twoMonicPolynomial_coeff_one (lam w : ι → ℝ) :
    (twoMonicPolynomial lam w).coeff 1 = twoMonicLinearCoeff lam w := by
  simp [twoMonicPolynomial]

@[simp]
theorem twoMonicPolynomial_coeff_two (lam w : ι → ℝ) :
    (twoMonicPolynomial lam w).coeff 2 = 1 := by
  simp [twoMonicPolynomial]

theorem twoMonicPolynomial_mul_expansion (lam w v : ι → ℝ) :
    twoMonicPolynomial lam w * twoMonicPolynomial lam v =
      Polynomial.X ^ 4 +
        Polynomial.C (twoMonicLinearCoeff lam w + twoMonicLinearCoeff lam v) *
          Polynomial.X ^ 3 +
        Polynomial.C (twoMonicConstantCoeff lam w + twoMonicConstantCoeff lam v +
          twoMonicLinearCoeff lam w * twoMonicLinearCoeff lam v) * Polynomial.X ^ 2 +
        Polynomial.C (twoMonicLinearCoeff lam w * twoMonicConstantCoeff lam v +
          twoMonicConstantCoeff lam w * twoMonicLinearCoeff lam v) * Polynomial.X +
        Polynomial.C (twoMonicConstantCoeff lam w * twoMonicConstantCoeff lam v) := by
  simp [twoMonicPolynomial]
  ring

theorem twoMonicPolynomial_mul_coeff_one (lam w v : ι → ℝ) :
    (twoMonicPolynomial lam w * twoMonicPolynomial lam v).coeff 1 =
      twoMonicLinearCoeff lam w * twoMonicConstantCoeff lam v +
        twoMonicConstantCoeff lam w * twoMonicLinearCoeff lam v := by
  rw [twoMonicPolynomial_mul_expansion]
  simp [Polynomial.coeff_mul_X_pow']

theorem twoMonicPolynomial_mul_coeff_two (lam w v : ι → ℝ) :
    (twoMonicPolynomial lam w * twoMonicPolynomial lam v).coeff 2 =
      twoMonicConstantCoeff lam w + twoMonicConstantCoeff lam v +
        twoMonicLinearCoeff lam w * twoMonicLinearCoeff lam v := by
  rw [twoMonicPolynomial_mul_expansion]
  simp [Polynomial.coeff_mul_X_pow']

theorem twoMonicPolynomial_mul_coeff_three (lam w v : ι → ℝ) :
    (twoMonicPolynomial lam w * twoMonicPolynomial lam v).coeff 3 =
      twoMonicLinearCoeff lam w + twoMonicLinearCoeff lam v := by
  rw [twoMonicPolynomial_mul_expansion]
  simp [Polynomial.coeff_mul_X_pow']

theorem twoMonicPolynomial_mul_affine_expansion
    (lam w : ι → ℝ) (da db : ℝ) :
    twoMonicPolynomial lam w * (Polynomial.C db + Polynomial.C da * Polynomial.X) =
      Polynomial.C da * Polynomial.X ^ 3 +
        Polynomial.C (db + twoMonicLinearCoeff lam w * da) * Polynomial.X ^ 2 +
        Polynomial.C (twoMonicLinearCoeff lam w * db +
          twoMonicConstantCoeff lam w * da) * Polynomial.X +
        Polynomial.C (twoMonicConstantCoeff lam w * db) := by
  simp [twoMonicPolynomial]
  ring

/-- The coefficient form of the secant slope modulo a monic quadratic. -/
def fourNodeTransportFactor (lam : ι → ℝ) (S : Finset ι)
    (a : ℝ) (w : ι → ℝ) : ℝ :=
  let p₁ := twoMonicLinearCoeff lam w
  let p₀ := twoMonicConstantCoeff lam w
  let r₃ := (fourNodeNodal lam S).coeff 3
  let r₂ := (fourNodeNodal lam S).coeff 2
  p₁ ^ 2 - p₀ - (r₃ + a) * p₁ + r₂ + r₃ * a + a ^ 2

/-- The transport factor is quadratic in the face parameter, so its divided
difference is affine.  This exact identity is the short route from the scalar
drift formula to `m(w) → 1`; no quotient-limit argument is hidden here. -/
theorem fourNodeTransportFactor_sub
    (lam : ι → ℝ) (S : Finset ι) (a b : ℝ) (w : ι → ℝ) :
    fourNodeTransportFactor lam S a w -
        fourNodeTransportFactor lam S b w =
      (a - b) *
        ((fourNodeNodal lam S).coeff 3 -
          twoMonicLinearCoeff lam w + a + b) := by
  simp only [fourNodeTransportFactor]
  ring

/-- On a limiting factorization `P Q = R + h`, the transport factor
`L(a,P)` is exactly `Q(a)`, which is the four-node identities. -/
theorem fourNodeTransportFactor_eq_other_eval
    (lam w v : ι → ℝ) (S : Finset ι) (a h : ℝ)
    (hprod : twoMonicPolynomial lam w * twoMonicPolynomial lam v =
      fourNodeNodal lam S + Polynomial.C h) :
    fourNodeTransportFactor lam S a w = twoMonicEval lam v a := by
  have h3 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 3) hprod
  have h2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hprod
  rw [twoMonicPolynomial_mul_coeff_three] at h3
  rw [twoMonicPolynomial_mul_coeff_two] at h2
  simp only [Polynomial.coeff_add, Polynomial.coeff_C] at h3 h2
  norm_num at h3 h2
  dsimp [fourNodeTransportFactor, twoMonicEval]
  rw [← h3, ← h2]
  ring

@[simp]
theorem fourNodeBlockPolynomial_eval (lam y z : ι → ℝ) (t : ℝ) :
    (fourNodeBlockPolynomial lam y z).eval t =
      twoBlockProduct lam (spectralWeight y) (spectralWeight z) t := by
  simp [fourNodeBlockPolynomial, twoBlockProduct, twoMonicPolynomial_eval]

/-- The pointwise identity preceding the polynomial drift identity. -/
theorem fourNode_block_node_relation
    {lam y z u : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    (hyout : ∀ i ∉ S, spectralWeight y i = 0)
    (hzout : ∀ i ∉ S, spectralWeight z i = 0)
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u)
    (i : ι) (hi : i ∈ S) :
    (lam i - fourNodeAlpha lam S (spectralWeight y)) *
        twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) =
      twoMonicEnergy lam (spectralWeight z) *
        (lam i - fourNodeAlpha lam S (spectralWeight z)) := by
  let wy := spectralWeight y
  let wz := spectralWeight z
  let Py := twoMonicEval lam wy (lam i)
  let Pz := twoMonicEval lam wz (lam i)
  let Hy := twoMonicEnergy lam wy
  let Hz := twoMonicEnergy lam wz
  let ay := fourNodeAlpha lam S wy
  let az := fourNodeAlpha lam S wz
  let L := Lagrange.nodalWeight S lam i
  have hyz' := hyz
  have hzu' := hzu
  dsimp [IsTwoStepSpectralBlock] at hyz'
  dsimp [IsTwoStepSpectralBlock] at hzu'
  have hdetY : twoMomentDet lam wy ≠ 0 := hyz'.2.1
  have hHy : Hy ≠ 0 := ne_of_gt hyz'.2.2.2.1
  have hdetZ : twoMomentDet lam wz ≠ 0 := hzu'.2.1
  have hHz : Hz ≠ 0 := ne_of_gt hzu'.2.2.2.1
  have hL : L ≠ 0 := Lagrange.nodalWeight_ne_zero hlam.injOn hi
  have hyFormula : wy i * Py = Hy * (lam i - ay) * L := by
    simpa [wy, Py, Hy, ay, L] using
      fourNode_weight_times_orthogonal_eval hlam hS hyout hdetY hHy i hi
  have hzFormula : wz i * Pz = Hz * (lam i - az) * L := by
    simpa [wz, Pz, Hz, az, L] using
      fourNode_weight_times_orthogonal_eval hlam hS hzout hdetZ hHz i hi
  have hupdate : wz i * Hy = wy i * Py ^ 2 := by
    have hu := isTwoStepSpectralBlock_weight_update hyz i
    dsimp [wy, wz, Py, Hy] at hu ⊢
    rw [hu]
    exact div_mul_cancel₀ _ hHy
  have hcalc :
      (Hy * L) * ((lam i - ay) * (Py * Pz)) =
        (Hy * L) * (Hz * (lam i - az)) := by
    calc
      (Hy * L) * ((lam i - ay) * (Py * Pz)) =
          (wy i * Py) * (Py * Pz) := by rw [hyFormula]; ring
      _ = (wz i * Hy) * Pz := by rw [hupdate]; ring
      _ = Hy * (wz i * Pz) := by ring
      _ = Hy * (Hz * (lam i - az) * L) := by rw [hzFormula]
      _ = (Hy * L) * (Hz * (lam i - az)) := by ring
  have := mul_left_cancel₀ (mul_ne_zero hHy hL) hcalc
  simpa [wy, wz, Py, Pz, Hy, Hz, ay, az, twoBlockProduct] using this

/-- The exact polynomial identity. -/
theorem fourNode_key_polynomial_identity
    {lam y z u : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    (hyout : ∀ i ∉ S, spectralWeight y i = 0)
    (hzout : ∀ i ∉ S, spectralWeight z i = 0)
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u) :
    (Polynomial.X - Polynomial.C (fourNodeAlpha lam S (spectralWeight y))) *
        (fourNodeBlockPolynomial lam y z - fourNodeNodal lam S) =
      Polynomial.C (fourNodeDefectCoeff lam S y z) * fourNodeNodal lam S +
        Polynomial.C (twoMonicEnergy lam (spectralWeight z)) *
          (Polynomial.X - Polynomial.C
            (fourNodeAlpha lam S (spectralWeight z))) := by
  let q := fourNodeBlockPolynomial lam y z
  let R := fourNodeNodal lam S
  let ay := fourNodeAlpha lam S (spectralWeight y)
  let az := fourNodeAlpha lam S (spectralWeight z)
  let H := twoMonicEnergy lam (spectralWeight z)
  let c := fourNodeDefectCoeff lam S y z
  let p := (Polynomial.X - Polynomial.C ay) * (q - R) -
    (Polynomial.C c * R + Polynomial.C H * (Polynomial.X - Polynomial.C az))
  have hqMonic : Polynomial.IsMonicOfDegree q 4 := by
    dsimp [q, fourNodeBlockPolynomial]
    simpa using
      (twoMonicPolynomial_isMonicOfDegree lam (spectralWeight y)).mul
        (twoMonicPolynomial_isMonicOfDegree lam (spectralWeight z))
  have hRMonic : Polynomial.IsMonicOfDegree R 4 := by
    refine ⟨?_, ?_⟩
    · dsimp [R, fourNodeNodal]
      simpa [hS] using Lagrange.natDegree_nodal (s := S) (v := lam)
    · exact Lagrange.nodal_monic
  have hdiff : (q - R).natDegree < 4 :=
    hqMonic.natDegree_sub_lt (by omega) hRMonic
  have hleft :
      ((Polynomial.X - Polynomial.C ay) * (q - R)).natDegree ≤ 4 := by
    calc
      _ ≤ (Polynomial.X - Polynomial.C ay).natDegree + (q - R).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 4 := by
        have hx : (Polynomial.X - Polynomial.C ay).natDegree = 1 := by simp
        rw [hx]
        omega
  have hcR : (Polynomial.C c * R).natDegree ≤ 4 := by
    calc
      _ ≤ (Polynomial.C c).natDegree + R.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 4 := by simp [hRMonic.natDegree_eq]
  have hHlinOne :
      (Polynomial.C H * (Polynomial.X - Polynomial.C az)).natDegree ≤ 1 := by
    calc
      _ ≤ (Polynomial.C H).natDegree +
          (Polynomial.X - Polynomial.C az).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 := by simp
  have hHlin :
      (Polynomial.C H * (Polynomial.X - Polynomial.C az)).natDegree ≤ 4 :=
    hHlinOne.trans (by omega)
  have hright :
      (Polynomial.C c * R +
        Polynomial.C H * (Polynomial.X - Polynomial.C az)).natDegree ≤ 4 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hcR hHlin)
  have hpNat : p.natDegree ≤ 4 := by
    dsimp [p]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hleft hright)
  have hdiff4 : (q - R).coeff 4 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt hdiff
  have hR4 : R.coeff 4 = 1 :=
    (Polynomial.isMonicOfDegree_iff R 4).mp hRMonic |>.2
  have hp4 : p.coeff 4 = 0 := by
    dsimp [p]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add]
    have hmul :
        ((Polynomial.X - Polynomial.C ay) * (q - R)).coeff 4 = c := by
      rw [show 4 = 3 + 1 by omega, Polynomial.coeff_X_sub_C_mul]
      rw [hdiff4, mul_zero, sub_zero]
      rfl
    rw [hmul]
    have hcR4 : (Polynomial.C c * R).coeff 4 = c := by
      simp [Polynomial.coeff_C_mul, hR4]
    have hHlin4 :
        (Polynomial.C H * (Polynomial.X - Polynomial.C az)).coeff 4 = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hHlinOne.trans_lt (by omega))
    rw [hcR4, hHlin4]
    ring
  have hpdeg : p.degree < (4 : WithBot ℕ) := by
    apply (Polynomial.degree_lt_iff_coeff_zero p 4).2
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hm
    · exact hp4
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hpNat.trans_lt hm)
  have hpeval : ∀ i ∈ S, p.eval (lam i) = 0 := by
    intro i hi
    have hnode := fourNode_block_node_relation hlam hS hyout hzout hyz hzu i hi
    have hRzero : (fourNodeNodal lam S).eval (lam i) = 0 := by
      simp [fourNodeNodal, Lagrange.eval_nodal_at_node hi]
    dsimp [p, q, R, ay, az, H, c]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C,
      fourNodeBlockPolynomial_eval]
    rw [hRzero]
    simp only [sub_zero, mul_zero, zero_add]
    exact sub_eq_zero.mpr hnode
  have hpdegS : p.degree < (S.card : WithBot ℕ) := by
    simpa [hS] using hpdeg
  have hpzero := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
    S hlam.injOn hpdegS hpeval
  apply sub_eq_zero.mp
  simpa [p, q, R, ay, az, H, c] using hpzero

/-- The scalar drift identity in the four-node identities. -/
theorem fourNode_alpha_drift
    {lam y z u : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    (hyout : ∀ i ∉ S, spectralWeight y i = 0)
    (hzout : ∀ i ∉ S, spectralWeight z i = 0)
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u) :
    fourNodeAlpha lam S (spectralWeight z) -
        fourNodeAlpha lam S (spectralWeight y) =
      fourNodeDefectCoeff lam S y z *
          (fourNodeNodal lam S).eval
            (fourNodeAlpha lam S (spectralWeight y)) /
        twoMonicEnergy lam (spectralWeight z) := by
  let ay := fourNodeAlpha lam S (spectralWeight y)
  let az := fourNodeAlpha lam S (spectralWeight z)
  let H := twoMonicEnergy lam (spectralWeight z)
  let c := fourNodeDefectCoeff lam S y z
  let R := fourNodeNodal lam S
  have hH : H ≠ 0 := by
    have hzu' := hzu
    dsimp [IsTwoStepSpectralBlock] at hzu'
    exact ne_of_gt hzu'.2.2.2.1
  have hkey := congrArg (fun p : Polynomial ℝ ↦ p.eval ay)
    (fourNode_key_polynomial_identity hlam hS hyout hzout hyz hzu)
  dsimp [ay, az, H, c, R] at hkey ⊢
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at hkey
  apply (eq_div_iff hH).2
  calc
    (fourNodeAlpha lam S (spectralWeight z) -
          fourNodeAlpha lam S (spectralWeight y)) *
        twoMonicEnergy lam (spectralWeight z) =
        -(twoMonicEnergy lam (spectralWeight z) *
          (fourNodeAlpha lam S (spectralWeight y) -
            fourNodeAlpha lam S (spectralWeight z))) := by ring
    _ = fourNodeDefectCoeff lam S y z *
        (fourNodeNodal lam S).eval
          (fourNodeAlpha lam S (spectralWeight y)) := by linarith

/-- The defect decomposition `q = R + H + c K_α` in the four-node identities. -/
theorem fourNode_block_polynomial_decomposition
    {lam y z u : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    (hyout : ∀ i ∉ S, spectralWeight y i = 0)
    (hzout : ∀ i ∉ S, spectralWeight z i = 0)
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u) :
    fourNodeBlockPolynomial lam y z =
      fourNodeNodal lam S +
        Polynomial.C (twoMonicEnergy lam (spectralWeight z)) +
        Polynomial.C (fourNodeDefectCoeff lam S y z) *
          fourNodeSecant lam S
            (fourNodeAlpha lam S (spectralWeight y)) := by
  let q := fourNodeBlockPolynomial lam y z
  let R := fourNodeNodal lam S
  let ay := fourNodeAlpha lam S (spectralWeight y)
  let az := fourNodeAlpha lam S (spectralWeight z)
  let H := twoMonicEnergy lam (spectralWeight z)
  let c := fourNodeDefectCoeff lam S y z
  let K := fourNodeSecant lam S ay
  have hkey := fourNode_key_polynomial_identity hlam hS hyout hzout hyz hzu
  have hdrift := fourNode_alpha_drift hlam hS hyout hzout hyz hzu
  have hH : H ≠ 0 := by
    have hzu' := hzu
    dsimp [IsTwoStepSpectralBlock] at hzu'
    exact ne_of_gt hzu'.2.2.2.1
  have hcross : H * (az - ay) = c * R.eval ay := by
    have hmul := (eq_div_iff hH).mp hdrift
    simpa [H, az, ay, c, R, mul_comm] using hmul
  have hsec : (Polynomial.X - Polynomial.C ay) * K =
      R - Polynomial.C (R.eval ay) := by
    simpa [K, R] using fourNodeSecant_mul lam S ay
  have hprod :
      (Polynomial.X - Polynomial.C ay) * (q - R) =
        (Polynomial.X - Polynomial.C ay) *
          (Polynomial.C H + Polynomial.C c * K) := by
    calc
      (Polynomial.X - Polynomial.C ay) * (q - R) =
          Polynomial.C c * R +
            Polynomial.C H * (Polynomial.X - Polynomial.C az) := by
        simpa [q, R, ay, az, H, c] using hkey
      _ = (Polynomial.X - Polynomial.C ay) *
          (Polynomial.C H + Polynomial.C c * K) := by
        rw [mul_add]
        rw [show (Polynomial.X - Polynomial.C ay) * (Polynomial.C c * K) =
            Polynomial.C c * ((Polynomial.X - Polynomial.C ay) * K) by ring]
        rw [hsec]
        have hcrossC := congrArg Polynomial.C hcross
        simp only [map_mul, map_sub] at hcrossC
        have haz : Polynomial.C H * Polynomial.C az =
            Polynomial.C H * Polynomial.C ay +
              Polynomial.C c * Polynomial.C (R.eval ay) := by
          calc
            Polynomial.C H * Polynomial.C az =
                Polynomial.C H * (Polynomial.C az - Polynomial.C ay) +
                  Polynomial.C H * Polynomial.C ay := by ring
            _ = Polynomial.C c * Polynomial.C (R.eval ay) +
                  Polynomial.C H * Polynomial.C ay := by rw [hcrossC]
            _ = _ := by ring
        rw [show Polynomial.C H * (Polynomial.X - Polynomial.C az) =
            Polynomial.C H * Polynomial.X - Polynomial.C H * Polynomial.C az by ring,
          haz]
        ring
  have hfactor : q - R = Polynomial.C H + Polynomial.C c * K :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero ay) hprod
  dsimp [q, R, ay, H, c, K] at hfactor ⊢
  linear_combination hfactor

/-- The exact energy-defect identity. -/
theorem fourNode_energy_defect
    {lam y z u : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    (hyout : ∀ i ∉ S, spectralWeight y i = 0)
    (hzout : ∀ i ∉ S, spectralWeight z i = 0)
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u) :
    twoMonicEnergy lam (spectralWeight z) -
        twoMonicEnergy lam (spectralWeight y) =
      fourNodeDefectCoeff lam S y z ^ 2 /
          twoMonicEnergy lam (spectralWeight z) *
        ∑ i, spectralWeight y i *
          (fourNodeSecant lam S
            (fourNodeAlpha lam S (spectralWeight y))).eval (lam i) ^ 2 := by
  let H := twoMonicEnergy lam (spectralWeight z)
  let c := fourNodeDefectCoeff lam S y z
  let K := fourNodeSecant lam S (fourNodeAlpha lam S (spectralWeight y))
  have hdec := fourNode_block_polynomial_decomposition
    hlam hS hyout hzout hyz hzu
  have hterm (i : ι) :
      spectralWeight y i *
          (twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) - H) ^ 2 =
        c ^ 2 * (spectralWeight y i * (K.eval (lam i)) ^ 2) := by
    by_cases hi : i ∈ S
    · have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval (lam i)) hdec
      have hRzero : (fourNodeNodal lam S).eval (lam i) = 0 := by
        simp [fourNodeNodal, Lagrange.eval_nodal_at_node hi]
      dsimp [H, c, K] at heval ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        fourNodeBlockPolynomial_eval] at heval
      rw [hRzero] at heval
      ring_nf at heval ⊢
      rw [heval]
      ring
    · rw [hyout i hi]
      ring
  have hsum :
      (∑ i, spectralWeight y i *
          (twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) - H) ^ 2) =
        c ^ 2 * ∑ i, spectralWeight y i * (K.eval (lam i)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact hterm i
  rw [twoStep_energy_variance hyz hzu]
  rw [hsum]
  dsimp [H, c, K]
  ring

/-- Exact sign transport, proved coefficientwise and hence valid even
when the middle monic quadratic has a double root. -/
theorem fourNode_sign_transport
    {lam y z u v : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    (hyout : ∀ i ∉ S, spectralWeight y i = 0)
    (hzout : ∀ i ∉ S, spectralWeight z i = 0)
    (huout : ∀ i ∉ S, spectralWeight u i = 0)
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u)
    (huv : IsTwoStepSpectralBlock lam u v) :
    fourNodeDefectCoeff lam S z u *
        fourNodeTransportFactor lam S
          (fourNodeAlpha lam S (spectralWeight z)) (spectralWeight z) =
      fourNodeDefectCoeff lam S y z *
        fourNodeTransportFactor lam S
          (fourNodeAlpha lam S (spectralWeight y)) (spectralWeight z) := by
  let PyPoly := twoMonicPolynomial lam (spectralWeight y)
  let PzPoly := twoMonicPolynomial lam (spectralWeight z)
  let PuPoly := twoMonicPolynomial lam (spectralWeight u)
  let R := fourNodeNodal lam S
  let alpha0 := fourNodeAlpha lam S (spectralWeight y)
  let alpha1 := fourNodeAlpha lam S (spectralWeight z)
  let energy1 := twoMonicEnergy lam (spectralWeight z)
  let energy2 := twoMonicEnergy lam (spectralWeight u)
  let defect0 := fourNodeDefectCoeff lam S y z
  let defect1 := fourNodeDefectCoeff lam S z u
  let secant0 := fourNodeSecant lam S alpha0
  let secant1 := fourNodeSecant lam S alpha1
  let linear1 := twoMonicLinearCoeff lam (spectralWeight z)
  let constant1 := twoMonicConstantCoeff lam (spectralWeight z)
  let da := twoMonicLinearCoeff lam (spectralWeight u) -
    twoMonicLinearCoeff lam (spectralWeight y)
  let db := twoMonicConstantCoeff lam (spectralWeight u) -
    twoMonicConstantCoeff lam (spectralWeight y)
  have hdec0 := fourNode_block_polynomial_decomposition
    hlam hS hyout hzout hyz hzu
  have hdec1 := fourNode_block_polynomial_decomposition
    hlam hS hzout huout hzu huv
  have hPdiff : PuPoly - PyPoly = Polynomial.C db + Polynomial.C da * Polynomial.X := by
    dsimp [PuPoly, PyPoly, da, db]
    simp [twoMonicPolynomial]
    ring
  have hpoly :
      Polynomial.C defect1 * secant1 - Polynomial.C defect0 * secant0 +
          Polynomial.C (energy2 - energy1) =
        PzPoly * (PuPoly - PyPoly) := by
    have hq0 : PyPoly * PzPoly =
        R + Polynomial.C energy1 + Polynomial.C defect0 * secant0 := by
      simpa [PyPoly, PzPoly, R, energy1, defect0, secant0, alpha0,
        fourNodeBlockPolynomial] using hdec0
    have hq1 : PzPoly * PuPoly =
        R + Polynomial.C energy2 + Polynomial.C defect1 * secant1 := by
      simpa [PzPoly, PuPoly, R, energy2, defect1, secant1, alpha1,
        fourNodeBlockPolynomial] using hdec1
    calc
      Polynomial.C defect1 * secant1 - Polynomial.C defect0 * secant0 +
          Polynomial.C (energy2 - energy1) =
          (R + Polynomial.C energy2 + Polynomial.C defect1 * secant1) -
            (R + Polynomial.C energy1 + Polynomial.C defect0 * secant0) := by
        simp only [map_sub]
        ring
      _ = PzPoly * PuPoly - PyPoly * PzPoly := by rw [← hq1, ← hq0]
      _ = PzPoly * (PuPoly - PyPoly) := by ring
  have haff : PzPoly * (PuPoly - PyPoly) =
      Polynomial.C da * Polynomial.X ^ 3 +
        Polynomial.C (db + linear1 * da) * Polynomial.X ^ 2 +
        Polynomial.C (linear1 * db + constant1 * da) * Polynomial.X +
        Polynomial.C (constant1 * db) := by
    rw [hPdiff]
    simpa [PzPoly, linear1, constant1] using
      twoMonicPolynomial_mul_affine_expansion
        lam (spectralWeight z) da db
  rw [haff] at hpoly
  have hK03 : secant0.coeff 3 = 1 := by
    simpa [secant0, alpha0] using fourNodeSecant_coeff_three lam hS alpha0
  have hK13 : secant1.coeff 3 = 1 := by
    simpa [secant1, alpha1] using fourNodeSecant_coeff_three lam hS alpha1
  have hK02 : secant0.coeff 2 = R.coeff 3 + alpha0 := by
    simpa [secant0, R, alpha0] using fourNodeSecant_coeff_two lam hS alpha0
  have hK12 : secant1.coeff 2 = R.coeff 3 + alpha1 := by
    simpa [secant1, R, alpha1] using fourNodeSecant_coeff_two lam hS alpha1
  have hK01 : secant0.coeff 1 = R.coeff 2 + R.coeff 3 * alpha0 + alpha0 ^ 2 := by
    simpa [secant0, R, alpha0] using fourNodeSecant_coeff_one lam hS alpha0
  have hK11 : secant1.coeff 1 = R.coeff 2 + R.coeff 3 * alpha1 + alpha1 ^ 2 := by
    simpa [secant1, R, alpha1] using fourNodeSecant_coeff_one lam hS alpha1
  have h3 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 3) hpoly
  have h2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hpoly
  have h1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) hpoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, Polynomial.coeff_X] at h3 h2 h1
  norm_num at h3 h2 h1
  rw [hK03, hK13] at h3
  rw [hK02, hK12] at h2
  rw [hK01, hK11] at h1
  dsimp [fourNodeTransportFactor, defect0, defect1, alpha0, alpha1,
    constant1, linear1, R] at ⊢
  dsimp [defect0, defect1, alpha0, alpha1, constant1, linear1, R, da, db]
    at h3 h2 h1
  linear_combination h1 -
      (twoMonicLinearCoeff lam (spectralWeight z)) * h2 +
      ((twoMonicLinearCoeff lam (spectralWeight z)) ^ 2 -
        twoMonicConstantCoeff lam (spectralWeight z)) * h3

end

end ProofProject
