module

public import ProofProject.SixNodeRecovery
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section


/-!
# Exact six-node factor and remainder updates

The algebra in this file is collision-safe with respect to the two cubic
factors: no coprimality hypothesis on `P` and `Q` is used.  Distinctness is
required only for the six spectral nodes, so that their nodal polynomial has
the expected six roots.  The final root-increment formulas separately expose
the cross-root nonvanishing assumptions needed for division.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- The monic nodal sextic of six labelled spectral nodes. -/
def sixNodeNodalPolynomial (lam : Fin 6 → ℝ) : Polynomial ℝ :=
  Lagrange.nodal Finset.univ lam

theorem sixNodeNodalPolynomial_isMonicOfDegree (lam : Fin 6 → ℝ) :
    Polynomial.IsMonicOfDegree (sixNodeNodalPolynomial lam) 6 := by
  constructor
  · simp [sixNodeNodalPolynomial, Lagrange.natDegree_nodal]
  · exact Lagrange.nodal_monic

@[simp]
theorem sixNodeNodalPolynomial_eval_node
    (lam : Fin 6 → ℝ) (i : Fin 6) :
    (sixNodeNodalPolynomial lam).eval (lam i) = 0 := by
  exact Lagrange.eval_nodal_at_node (Finset.mem_univ i)

/-- Remainder on division by the current monic quadratic. -/
def sixNodeFactorRemainder
    (K F : Polynomial ℝ) : Polynomial ℝ :=
  F %ₘ K

/-- The two recovery identities and the exact weight update force the
degree-eight factor identity.  The returned polynomial `U` is affine.

No coprimality of `P` and `Q` is assumed, so this statement includes simple
and tied off-node collisions of their roots. -/
theorem sixNode_factor_identity_exists
    {lam w w₁ : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q K K₁ : Polynomial ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hK₁ : Polynomial.IsMonicOfDegree K₁ 2)
    {H₀ H₁ : ℝ} (hH₀ : H₀ ≠ 0)
    (hrecover : ∀ i : Fin 6,
      w i * P.eval (lam i) =
        H₀ * sixNodeNodalWeight lam i * K.eval (lam i))
    (hupdate : ∀ i : Fin 6,
      w₁ i = w i * P.eval (lam i) ^ 2 / H₀)
    (hrecover₁ : ∀ i : Fin 6,
      w₁ i * Q.eval (lam i) =
        H₁ * sixNodeNodalWeight lam i * K₁.eval (lam i)) :
    ∃ U : Polynomial ℝ, U.natDegree ≤ 1 ∧
      K * P * Q = sixNodeNodalPolynomial lam * (K + U) +
        Polynomial.C H₁ * K₁ := by
  let D := sixNodeNodalPolynomial lam
  let F := K * P * Q - Polynomial.C H₁ * K₁
  have hw₁ (i : Fin 6) :
      w₁ i = sixNodeNodalWeight lam i * K.eval (lam i) * P.eval (lam i) := by
    rw [hupdate i]
    calc
      w i * P.eval (lam i) ^ 2 / H₀ =
          (w i * P.eval (lam i)) * P.eval (lam i) / H₀ := by ring
      _ = (H₀ * sixNodeNodalWeight lam i * K.eval (lam i)) *
          P.eval (lam i) / H₀ := by rw [hrecover i]
      _ = sixNodeNodalWeight lam i * K.eval (lam i) * P.eval (lam i) := by
        field_simp [hH₀]
  have hFnode (i : Fin 6) : F.eval (lam i) = 0 := by
    have hnext := hrecover₁ i
    have hc : sixNodeNodalWeight lam i ≠ 0 :=
      sixNode_nodalWeight_ne_zero hlam i
    have hprod : sixNodeNodalWeight lam i *
        (K.eval (lam i) * P.eval (lam i) * Q.eval (lam i) -
          H₁ * K₁.eval (lam i)) = 0 := by
      calc
        sixNodeNodalWeight lam i *
            (K.eval (lam i) * P.eval (lam i) * Q.eval (lam i) -
              H₁ * K₁.eval (lam i)) =
            w₁ i * Q.eval (lam i) -
              H₁ * sixNodeNodalWeight lam i * K₁.eval (lam i) := by
          rw [hw₁ i]
          ring
        _ = 0 := sub_eq_zero.mpr hnext
    have hz := (mul_eq_zero.mp hprod).resolve_left hc
    simpa [F] using hz
  have hKPQ : Polynomial.IsMonicOfDegree (K * P * Q) 8 := by
    simpa using (hK.mul hP).mul hQ
  have hsmall : (Polynomial.C H₁ * K₁).natDegree < 8 := by
    calc
      (Polynomial.C H₁ * K₁).natDegree ≤ K₁.natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      _ = 2 := hK₁.natDegree_eq
      _ < 8 := by omega
  have hF : Polynomial.IsMonicOfDegree F 8 := by
    exact hKPQ.sub hsmall
  have hD : Polynomial.IsMonicOfDegree D 6 := by
    simpa [D] using sixNodeNodalPolynomial_isMonicOfDegree lam
  let R := F %ₘ D
  have hDneone : D ≠ 1 := by
    intro hDone
    have := hD.natDegree_eq
    rw [hDone, Polynomial.natDegree_one] at this
    omega
  have hRdeg : R.natDegree < 6 := by
    dsimp [R]
    simpa [hD.natDegree_eq] using
      Polynomial.natDegree_modByMonic_lt F hD.monic hDneone
  have hReval (i : Fin 6) : R.eval (lam i) = 0 := by
    have hroot : D.eval (lam i) = 0 := by
      simp [D]
    dsimp [R]
    rw [Polynomial.modByMonic_eq_sub_mul_div, Polynomial.eval_sub,
      Polynomial.eval_mul, hroot, zero_mul, sub_zero]
    exact hFnode i
  have hRzero : R = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero R hlam hReval
    simpa using hRdeg
  let Sigma := F /ₘ D
  have hdivide : D * Sigma = F := by
    have hdivision := Polynomial.modByMonic_add_div F D
    simpa [R, Sigma, hRzero] using hdivision
  have hSigmaDeg : Sigma.natDegree = 2 := by
    dsimp [Sigma]
    rw [Polynomial.natDegree_divByMonic F hD.monic,
      hF.natDegree_eq, hD.natDegree_eq]
  have hDFdegree : D.degree ≤ F.degree := by
    rw [Polynomial.degree_eq_natDegree hD.monic.ne_zero,
      Polynomial.degree_eq_natDegree hF.monic.ne_zero,
      hD.natDegree_eq, hF.natDegree_eq]
    norm_num
  have hSigmaMonic : Sigma.Monic := by
    rw [Polynomial.Monic.def]
    dsimp [Sigma]
    rw [Polynomial.leadingCoeff_divByMonic_of_monic hD.monic hDFdegree,
      hF.leadingCoeff_eq]
  have hSigma : Polynomial.IsMonicOfDegree Sigma 2 :=
    ⟨hSigmaDeg, hSigmaMonic⟩
  let U := Sigma - K
  have hUdeg : U.natDegree ≤ 1 := by
    have hlt : U.natDegree < 2 := by
      dsimp [U]
      exact hSigma.natDegree_sub_lt (by norm_num) hK
    omega
  refine ⟨U, hUdeg, ?_⟩
  dsimp [F] at hdivide
  dsimp [U]
  calc
    K * P * Q = D * Sigma + Polynomial.C H₁ * K₁ := by
      rw [hdivide]
      ring
    _ = sixNodeNodalPolynomial lam * (K + (Sigma - K)) +
        Polynomial.C H₁ * K₁ := by
      dsimp [D]
      ring

/-- Exact update of the second-kind quadratic obtained by reducing the factor
identity modulo the current `K`. -/
theorem sixNode_factor_update
    {P Q D K K₁ U : Polynomial ℝ} {H₁ : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hK₁ : Polynomial.IsMonicOfDegree K₁ 2)
    (hH₁ : H₁ ≠ 0)
    (hfactor : K * P * Q = D * (K + U) + Polynomial.C H₁ * K₁) :
    K₁ - K = Polynomial.C (-(1 / H₁)) * sixNodeFactorRemainder K (D * U) := by
  let delta := K₁ - K
  have hdeltaDeg : delta.degree < K.degree := by
    apply Polynomial.degree_lt_degree
    rw [hK.natDegree_eq]
    dsimp [delta]
    exact hK₁.natDegree_sub_lt (by norm_num) hK
  have hdeltaRem : delta %ₘ K = delta :=
    (Polynomial.modByMonic_eq_self_iff hK.monic).2 hdeltaDeg
  have hdiv : K ∣ D * U + Polynomial.C H₁ * delta := by
    refine ⟨P * Q - D - Polynomial.C H₁, ?_⟩
    dsimp [delta]
    calc
      D * U + Polynomial.C H₁ * (K₁ - K) =
          (D * (K + U) + Polynomial.C H₁ * K₁) -
            D * K - Polynomial.C H₁ * K := by ring
      _ = K * P * Q - D * K - Polynomial.C H₁ * K := by
        rw [← hfactor]
      _ = K * (P * Q - D - Polynomial.C H₁) := by ring
  have hzero :
      (D * U + Polynomial.C H₁ * delta) %ₘ K = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hK.monic).2 hdiv
  have hscaledRem :
      (Polynomial.C H₁ * delta) %ₘ K = Polynomial.C H₁ * delta := by
    rw [← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic, hdeltaRem,
      Polynomial.smul_eq_C_mul]
  rw [Polynomial.add_modByMonic, hscaledRem] at hzero
  have hscaled : H₁ • delta = -(sixNodeFactorRemainder K (D * U)) := by
    rw [Polynomial.smul_eq_C_mul]
    exact eq_neg_of_add_eq_zero_right hzero
  change delta = Polynomial.C (-(1 / H₁)) * sixNodeFactorRemainder K (D * U)
  calc
    delta = H₁⁻¹ • (H₁ • delta) := by
      simp [smul_smul, hH₁]
    _ = H₁⁻¹ • (-(sixNodeFactorRemainder K (D * U))) := by
      rw [hscaled]
    _ = Polynomial.C (-(1 / H₁)) * sixNodeFactorRemainder K (D * U) := by
      simp [Polynomial.smul_eq_C_mul, one_div]

/-- Exact increment of the first labelled root.  The only collision excluded
is the cross equality `rho = sigma₁`, which is precisely the denominator
appearing in the formula. -/
theorem sixNode_firstRoot_increment
    {P Q D K K₁ U : Polynomial ℝ} {H₁ rho sigma rho₁ sigma₁ : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hK₁ : Polynomial.IsMonicOfDegree K₁ 2)
    (hH₁ : H₁ ≠ 0)
    (hfactor : K * P * Q = D * (K + U) + Polynomial.C H₁ * K₁)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hK₁fac : K₁ = (Polynomial.X - Polynomial.C rho₁) *
      (Polynomial.X - Polynomial.C sigma₁))
    (hcross : rho ≠ sigma₁) :
    rho₁ - rho =
      (sixNodeFactorRemainder K (D * U)).eval rho /
        (H₁ * (rho - sigma₁)) := by
  have hup := sixNode_factor_update hK hK₁ hH₁ hfactor
  have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval rho) hup
  have hKroot : K.eval rho = 0 := by
    rw [hKfac]
    simp
  have hK₁eval : K₁.eval rho = (rho - rho₁) * (rho - sigma₁) := by
    rw [hK₁fac]
    simp
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at heval
  rw [hKroot, hK₁eval] at heval
  norm_num at heval
  have hden : H₁ * (rho - sigma₁) ≠ 0 :=
    mul_ne_zero hH₁ (sub_ne_zero.mpr hcross)
  apply (eq_div_iff hden).2
  field_simp [hH₁] at heval
  ring_nf at heval ⊢
  linarith

/-- Exact increment of the second labelled root.  The only collision excluded
is the cross equality `sigma = rho₁`. -/
theorem sixNode_secondRoot_increment
    {P Q D K K₁ U : Polynomial ℝ} {H₁ rho sigma rho₁ sigma₁ : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hK₁ : Polynomial.IsMonicOfDegree K₁ 2)
    (hH₁ : H₁ ≠ 0)
    (hfactor : K * P * Q = D * (K + U) + Polynomial.C H₁ * K₁)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hK₁fac : K₁ = (Polynomial.X - Polynomial.C rho₁) *
      (Polynomial.X - Polynomial.C sigma₁))
    (hcross : sigma ≠ rho₁) :
    sigma₁ - sigma =
      (sixNodeFactorRemainder K (D * U)).eval sigma /
        (H₁ * (sigma - rho₁)) := by
  have hup := sixNode_factor_update hK hK₁ hH₁ hfactor
  have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval sigma) hup
  have hKroot : K.eval sigma = 0 := by
    rw [hKfac]
    simp
  have hK₁eval : K₁.eval sigma = (sigma - rho₁) * (sigma - sigma₁) := by
    rw [hK₁fac]
    simp
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at heval
  rw [hKroot, hK₁eval] at heval
  norm_num at heval
  have hden : H₁ * (sigma - rho₁) ≠ 0 :=
    mul_ne_zero hH₁ (sub_ne_zero.mpr hcross)
  apply (eq_div_iff hden).2
  field_simp [hH₁] at heval
  ring_nf at heval ⊢
  linarith

end

end ProofProject
