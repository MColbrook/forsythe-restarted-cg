module

public import RestartedCG.QuarticExampleActualScalarHopfNormStatement
public import RestartedCG.QuarticExampleActualTangentBounds
public import RestartedCG.QuarticExampleActualScalarRateBounds
public import RestartedCG.QuarticExampleCoreLiftBoxes
public import RestartedCG.QuarticExampleHopfTwoMassResolvent
public import RestartedCG.QuarticExampleScalarHopfEigenEquations

@[expose] public section


open Polynomial

namespace ForsytheCG

open ProofProject

private theorem norm_product_bound {x y : ℂ} {a b : ℝ}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (ha : 0 ≤ a) : ‖x * y‖ ≤ a * b := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ha

private theorem norm_add_bound {x y : ℂ} {a b : ℝ}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x + y‖ ≤ a + b :=
  (norm_add_le _ _).trans (add_le_add hx hy)

set_option maxHeartbeats 1100000 in
theorem prescribedActualScalarHopfNorm : PrescribedActualScalarHopfNorm := by
  intro hb
  dsimp only
  intro hd v hv hEig
  let d := restartFourBranchSelectedData hb
  let q := d.qStar
  let a := d.alpha q
  let ω := d.omegaStar
  let lam : ℂ := (ω : ℂ) * Complex.I
  let X := restartFourExternalRoot d q
  let Δ := restartFourDelta d q
  let A := prescribedHopfMassMatrix d q
  let B (j : Fin 3) := v.ofLp (Fin.castAdd 2 (Fin.natAdd 2 j))
  let φ (g : Fin 2) := v.ofLp (Fin.natAdd 5 g)
  let u := v.ofLp 1
  let C₀ := restartFourC
  let cD : ℂ := ((-2 / C₀ : ℝ) : ℂ)
  let T := (-(ω : ℂ) ^ 2 - (ω : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      A.map Complex.ofRealHom
  let D (h : Fin 2) := ((Δ.eval (X h) : ℝ) : ℂ)
  let Q (j : Fin 3) := (prescribedHopfQLinear d q j : ℂ)
  let E (h : Fin 2) := (restartFourEll d q a h : ℂ)
  let C_v (j : Fin 3) (g : Fin 2) : ℂ := ((d.amplitude q g * d.tangent q a g j : ℝ) : ℂ)
  let y (h : Fin 2) : ℂ :=
    (lam - 1) * E h * u + cD * (D h * (Q 2 * (X h : ℂ) + Q 1) + 2 * Q 0)
  have hCertified := hd
  obtain ⟨_, _, _, _, _, hAll, hq, _, _, _, _, _, hωL, hωU, _⟩ := hCertified
  have hω₁ : 1 < ω := by change 1 < d.omegaStar; linarith only [hωL]
  have hω₄ : ω ≤ 4 := by change d.omegaStar ≤ 4; linarith only [hωU]
  have hC : (1 : ℝ) / 4 ≤ C₀ := by norm_num [C₀, restartFourC]
  have hC₁ : C₀ ≤ 1 := by norm_num [C₀, restartFourC]
  have hCpos : 0 < C₀ := by linarith only [hC]
  obtain ⟨_, _, _, ha, hCrit, _, _, hCore, _⟩ := hAll q hq
  obtain ⟨hbox₀, hbox₁⟩ := prescribedActualExternalRootBoxes hb q hq
  change -3 < X 0 ∧ X 0 < -2 at hbox₀
  change 2 < X 1 ∧ X 1 < 3 at hbox₁
  have hx (h : Fin 2) : |X h| ≤ 5 := by
    fin_cases h
    · change |X 0| ≤ 5
      exact abs_le.mpr ⟨by linarith only [hbox₀.1], by linarith only [hbox₀.2]⟩
    · change |X 1| ≤ 5
      exact abs_le.mpr ⟨by linarith only [hbox₁.1], by linarith only [hbox₁.2]⟩
  have hαL := ha.1
  have hαU := ha.2
  change (2952193 : ℝ) / 10000000 ≤ a at hαL
  change a ≤ (29521955 : ℝ) / 100000000 at hαU
  have hExtGap (h : Fin 2) : 1 ≤ |X h - a| := by
    fin_cases h
    · change 1 ≤ |X 0 - a|
      exact (show (1 : ℝ) ≤ -(X 0 - a) by linarith only [hbox₀.2, hαL]).trans (neg_le_abs _)
    · change 1 ≤ |X 1 - a|
      exact (show (1 : ℝ) ≤ X 1 - a by linarith only [hbox₁.1, hαU]).trans (le_abs_self _)
  have hDa := prescribedCoreLiftBoxes (restartFourCriticalAlpha hb)
    (restartFourCriticalAmplitudeBranch hb) restartFourDirectTangentVector q ω q hq a ha
  have hDelta (h : Fin 2) : |Δ.eval (X h)| ≤ (2 : ℝ) ^ 20 := by
    change |(restartFourDelta d q).eval (X h)| ≤ _
    rw [restartFourDelta, eval_prod, Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦
      (abs_sub _ _).trans (by
        have hj : |restartFourCoreRoot d q j| ≤ 5 :=
          abs_le.mpr ⟨by linarith only [(hCore j).2.2.1], (hCore j).2.2.2.le⟩
        linarith only [hx h, hj] : _ ≤ (10 : ℝ)))).trans (by norm_num)
  have hD (h : Fin 2) : ‖D h‖ ≤ (2 : ℝ) ^ 20 := by
    simpa only [D, Complex.norm_real, Real.norm_eq_abs] using hDelta h
  have hX (h : Fin 2) : ‖(X h : ℂ)‖ ≤ 5 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hx h
  have hK : (1 : ℝ) / 2 ^ 17 ≤ |restartFourKappa d q a| := by
    have hDeltaA : (1 : ℝ) / 2 ^ 18 ≤ |Δ.eval a| := by
      change (1 : ℝ) / 2 ^ 18 ≤ |(restartFourDelta d q).eval a|
      rw [restartFourDelta, eval_prod, Finset.abs_prod]
      simp only [eval_sub, eval_X, eval_C]
      exact (by norm_num : (1 : ℝ) / 2 ^ 18 ≤ ∏ _j : Fin 6, (1 : ℝ) / 8).trans
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ by
          rw [abs_sub_comm]
          exact hDa.2.1 j))
    change (1 : ℝ) / 2 ^ 17 ≤ |2 * Δ.eval a / C₀|
    rw [abs_div, abs_of_pos hCpos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (le_div_iff₀ hCpos).2
    have hh := mul_le_mul_of_nonneg_left hC₁ (show 0 ≤ (1 : ℝ) / 2 ^ 17 by positivity)
    linarith only [hDeltaA, hh]
  obtain ⟨hU, hB, _, hEq⟩ := prescribedScalarHopfEigenEquations d q lam v hv hEig
  have hLam : ‖lam‖ ≤ 4 := by
    change ‖(ω : ℂ) * Complex.I‖ ≤ 4
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos (by linarith only [hω₁])]
    exact hω₄
  have hlam₁ : ‖lam - 1‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith only [hLam]
  have hlamlower : 1 ≤ ‖lam - 1‖ := by
    have h := Complex.abs_re_le_norm (lam - 1)
    simpa [lam, Complex.mul_re] using h
  have hu : ‖u‖ ≤ (2 : ℝ) ^ 19 := by
    have hEqNorm := congrArg norm hU
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hEqNorm
    change |restartFourKappa d q a| * ‖u‖ = ‖lam‖ at hEqNorm
    have hh := mul_le_mul_of_nonneg_right hK (norm_nonneg u)
    linarith only [hEqNorm, hh, hLam]
  have hThetaEq : lam * (lam - 1) = -(ω : ℂ) ^ 2 - (ω : ℂ) * Complex.I := by
    dsimp [lam]
    rw [mul_sub, mul_one, ← pow_two, mul_pow, pow_two Complex.I, Complex.I_mul_I]
    ring
  have hTheta : ‖-(ω : ℂ) ^ 2 - (ω : ℂ) * Complex.I‖ ≤ 20 := by
    rw [← hThetaEq]
    exact (norm_product_bound hLam hlam₁ (by norm_num)).trans_eq (by norm_num)
  have hRows (h : Fin 2) : ∑ g : Fin 2, A h g = 2 := hCrit.2 h
  have hTy : T.mulVec φ = y := by
    simpa only [hThetaEq, T, y, C₀, cD, D, Q, E, A, a, X, Δ, u, φ] using hEq
  obtain ⟨hMass, hRates⟩ := prescribedActualScalarRateBounds hb q hq
  have hA (h g : Fin 2) : |A h g| ≤ (2 : ℝ) ^ 18 := by
    change |d.amplitude q g * restartFourTangentRate d q a h g| ≤ _
    rw [abs_mul, abs_of_pos (hMass g).1]
    simpa only [one_mul] using
      mul_le_mul (hMass g).2.le (hRates h g).1 (abs_nonneg _) zero_le_one
  have hT (h g : Fin 2) : ‖T h g‖ ≤ (2 : ℝ) ^ 19 := by
    change ‖(-(ω : ℂ) ^ 2 - (ω : ℂ) * Complex.I) *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) h g - (A h g : ℂ)‖ ≤ _
    have hOne : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) h g‖ ≤ 1 := by
      by_cases hh : h = g <;> simp [Matrix.one_apply, hh]
    have hp := norm_product_bound hTheta hOne (by norm_num)
    have hA' : ‖(A h g : ℂ)‖ ≤ (2 : ℝ) ^ 18 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hA h g
    exact (norm_sub_le _ _).trans ((add_le_add hp hA').trans (by norm_num))
  have hcD : ‖cD‖ ≤ 8 := by
    change ‖((-2 / C₀ : ℝ) : ℂ)‖ ≤ 8
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hCpos]
    exact (div_le_iff₀ hCpos).2 (by linarith only [hC])
  have hE (h : Fin 2) : ‖E h‖ ≤ (2 : ℝ) ^ 25 := by
    change ‖(restartFourEll d q a h : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    change |(-2 / C₀) * (Δ.eval (X h) - Δ.eval a) / (X h - a)| ≤ _
    rw [abs_div, abs_mul]
    apply (div_le_iff₀ (by linarith only [hExtGap h])).2
    have hcDR : |(-2 / C₀ : ℝ)| ≤ 8 := by
      simpa only [cD, Complex.norm_real, Real.norm_eq_abs] using hcD
    have hdiff := (abs_sub (Δ.eval (X h)) (Δ.eval a)).trans (add_le_add (hDelta h) hDa.1)
    have nn := mul_le_mul hcDR hdiff (abs_nonneg _) (by norm_num)
    exact nn.trans ((by norm_num : (8 : ℝ) * (2 ^ 20 + 2 ^ 8) ≤ 2 ^ 25).trans
      (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hExtGap h) (show 0 ≤ (2 : ℝ) ^ 25 by positivity)))
  obtain ⟨hTangents, _, hLinear⟩ := prescribedActualTangentBounds hb hd q hq
  have hQ (j : Fin 3) : ‖Q j‖ ≤ (2 : ℝ) ^ 44 := by
    simpa only [Q, Complex.norm_real, Real.norm_eq_abs, prescribedHopfQLinear] using hLinear j
  have hV (j : Fin 3) (g : Fin 2) : ‖C_v j g‖ ≤ (2 : ℝ) ^ 43 := by
    change ‖((d.amplitude q g * d.tangent q a g j : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hMass g).1]
    simpa only [one_mul] using
      mul_le_mul (hMass g).2.le (hTangents g j).1 (abs_nonneg _) zero_le_one
  have hY (h : Fin 2) : ‖y h‖ ≤ (2 : ℝ) ^ 74 := by
    have hA₁ := norm_product_bound (hQ 2) (hX h) (by positivity : 0 ≤ (2 : ℝ) ^ 44)
    have hA₂ := norm_add_bound hA₁ (hQ 1)
    have hA₃ := norm_product_bound (hD h) hA₂ (by positivity)
    have hA₄ : ‖2 * Q 0‖ ≤ 2 * (2 : ℝ) ^ 44 :=
      norm_product_bound (by norm_num : ‖(2 : ℂ)‖ ≤ 2) (hQ 0) (by norm_num)
    have hR := norm_product_bound hcD (norm_add_bound hA₃ hA₄) (by norm_num)
    have hL := norm_product_bound
      (norm_product_bound hlam₁ (hE h) (by norm_num)) hu (by positivity)
    exact (norm_add_bound hL hR).trans (by norm_num)
  have hφ (g : Fin 2) : ‖φ g‖ ≤ (2 : ℝ) ^ 94 := by
    obtain ⟨_, _, hSolve⟩ := prescribedHopfTwoMassResolvent A ω hRows hω₁
    have hh := hSolve φ y ((2 : ℝ) ^ 19) ((2 : ℝ) ^ 74) hTy (by positivity) (by positivity) hT hY g
    exact hh.trans (by norm_num)
  have hBn (j : Fin 3) : ‖B j‖ ≤ (2 : ℝ) ^ 139 := by
    have h := hB j
    change (lam - 1) * B j = Q j + ∑ g : Fin 2, C_v j g * φ g at h
    have hRight : ‖Q j + ∑ g : Fin 2, C_v j g * φ g‖ ≤ (2 : ℝ) ^ 139 := by
      rw [Fin.sum_univ_two]
      exact (norm_add_bound (hQ j) (norm_add_bound
        (norm_product_bound (hV j 0) (hφ 0) (by positivity))
        (norm_product_bound (hV j 1) (hφ 1) (by positivity)))).trans (by norm_num)
    calc
      ‖B j‖ = 1 * ‖B j‖ := (one_mul _).symm
      _ ≤ ‖lam - 1‖ * ‖B j‖ := mul_le_mul_of_nonneg_right hlamlower (norm_nonneg _)
      _ = ‖(lam - 1) * B j‖ := (norm_mul _ _).symm
      _ = ‖Q j + ∑ g : Fin 2, C_v j g * φ g‖ := congrArg norm h
      _ ≤ _ := hRight
  let z := prescribedLogMassScale (d.amplitude q) v
  have hComponent (i : Fin 7) : ‖z.ofLp i‖ ≤ (2 : ℝ) ^ 139 := by
    fin_cases i
    · change ‖v.ofLp 0‖ ≤ _
      rw [hv, norm_one]
      norm_num
    · exact hu.trans (by norm_num)
    · exact hBn 0
    · exact hBn 1
    · exact hBn 2
    · change ‖(d.amplitude q 0 : ℂ) * φ 0‖ ≤ _
      have hC : ‖(d.amplitude q 0 : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hMass 0).1]
        exact (hMass 0).2.le
      exact (norm_product_bound hC (hφ 0) zero_le_one).trans (by norm_num)
    · change ‖(d.amplitude q 1 : ℂ) * φ 1‖ ≤ _
      have hC : ‖(d.amplitude q 1 : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hMass 1).1]
        exact (hMass 1).2.le
      exact (norm_product_bound hC (hφ 1) zero_le_one).trans (by norm_num)
  change ‖z‖ ≤ _
  have hSum : (∑ i : Fin 7, ‖z.ofLp i‖ ^ 2) ≤ ((2 : ℝ) ^ 142) ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 7, ((2 : ℝ) ^ 139) ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hComponent i) 2
      _ ≤ _ := by norm_num [Finset.sum_const]
  rw [PiLp.norm_eq_of_L2]
  exact (Real.sqrt_le_sqrt hSum).trans_eq (Real.sqrt_sq (by positivity))

end ForsytheCG

#print axioms ForsytheCG.prescribedActualScalarHopfNorm
