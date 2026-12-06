module

public import ProofProject.TwoRestartFactorCoordinateReconstruction

@[expose] public section


/-!
# The arbitrary-restart squared-phase partner and factor chart

The outgoing monic phase polynomial is constructed from the unnormalized squared weight. Its canonical orthogonality gives the `r`
factor moments and hence forces the remainder modulo the `r+2` core factor
to have degree at most one.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- The unnormalized squared-phase weight attached to an incoming monic
polynomial. -/
def twoRestartPhasePartnerRawWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (A : ℝ[X]) (i : Fin (r + 2)) : ℝ :=
  twoRestartPhaseCoefficientRawWeight source q a A i *
    A.eval (source.germ.coreRoot q i) ^ 2

/-- The actual outgoing canonical phase polynomial. -/
def twoRestartPhasePartnerPolynomial
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (A : ℝ[X]) : ℝ[X] :=
  canonicalMonicPolynomial r (source.germ.coreRoot q)
    (twoRestartPhasePartnerRawWeight source q a A)

theorem twoRestartPhasePartnerPolynomial_isMonicOfDegree
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (A : ℝ[X]) :
    IsMonicOfDegree
      (twoRestartPhasePartnerPolynomial source q a A) r := by
  unfold twoRestartPhasePartnerPolynomial canonicalMonicPolynomial
  exact generalMonicPolynomial_isMonicOfDegree
    (lt_of_lt_of_le (by norm_num) source.restart_ge_four) _

/-- On the `P` sheet, the partner raw weight is the `Q`-phase
weight. -/
theorem twoRestartPhasePartnerRawWeight_P_eq_phaseQ
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ) :
    twoRestartPhasePartnerRawWeight source q a (source.P q) =
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a := by
  funext i
  have hP := source.core_P_eval_ne_zero hq i
  have hdelta := source.core_delta_derivative_ne_zero hq i
  simp only [twoRestartPhasePartnerRawWeight,
    twoRestartPhaseCoefficientRawWeight, scalarHopfPhaseWeightQ]
  field_simp [hP, hdelta]

/-- Hence the actual partner at the fixed `P` sheet is exactly `Q`. -/
theorem twoRestartPhasePartnerPolynomial_P_eq_Q
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    twoRestartPhasePartnerPolynomial source q a (source.P q) =
      source.Q q := by
  have hraw := twoRestartPhasePartnerRawWeight_P_eq_phaseQ
    source hq a
  have hQeval : ∀ i : Fin (r + 2),
      (source.Q q).eval (source.germ.coreRoot q i) ≠ 0 :=
    source.core_Q_eval_ne_zero hq
  have hcanonical :=
    twoRestartPhaseCoefficientPolynomial_eq_canonical
      (source := source) (q := q) (a := a) (A := source.Q q)
      hq (source.Q_monic_on q hq) hQeval
      (by simpa only [
          (twoRestartPhaseCoefficientWeight_Q_eq_phaseQ
            source hq a).2] using hdetQ)
  unfold twoRestartPhasePartnerPolynomial
  rw [hraw]
  rw [← (twoRestartPhaseCoefficientWeight_Q_eq_phaseQ
    source hq a).2]
  exact hcanonical.symm

/-- Canonical orthogonality of the outgoing phase, with the incoming
evaluation cancelled, is exactly the factor-moment system. -/
theorem twoRestartPhasePartner_factor_moments
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a : ℝ} {A : ℝ[X]}
    (hAeval : ∀ i : Fin (r + 2),
      A.eval (source.germ.coreRoot q i) ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q a A)).det ≠ 0) :
    ∀ j : Fin r,
      ∑ i : Fin (r + 2),
        (source.germ.coreRoot q i - a) *
            A.eval (source.germ.coreRoot q i) *
            (twoRestartPhasePartnerPolynomial source q a A).eval
              (source.germ.coreRoot q i) *
            source.germ.coreRoot q i ^ (j : ℕ) /
          (scalarHopfDelta source.germ.coreRoot q).derivative.eval
            (source.germ.coreRoot q i) = 0 := by
  intro j
  have horth := canonicalMonicPolynomial_orthogonal_polynomial
    hdet (q := X ^ (j : ℕ)) (by simpa using j.isLt)
  have horth' :
      (∑ i : Fin (r + 2),
        twoRestartPhasePartnerRawWeight source q a A i *
          (twoRestartPhasePartnerPolynomial source q a A).eval
            (source.germ.coreRoot q i) *
          source.germ.coreRoot q i ^ (j : ℕ)) = 0 := by
    simpa [twoRestartPhasePartnerPolynomial] using horth
  rw [show (∑ i : Fin (r + 2),
      (source.germ.coreRoot q i - a) *
          A.eval (source.germ.coreRoot q i) *
          (twoRestartPhasePartnerPolynomial source q a A).eval
            (source.germ.coreRoot q i) *
          source.germ.coreRoot q i ^ (j : ℕ) /
        (scalarHopfDelta source.germ.coreRoot q).derivative.eval
          (source.germ.coreRoot q i)) =
      ∑ i : Fin (r + 2),
        twoRestartPhasePartnerRawWeight source q a A i *
          (twoRestartPhasePartnerPolynomial source q a A).eval
            (source.germ.coreRoot q i) *
          source.germ.coreRoot q i ^ (j : ℕ) by
    apply Finset.sum_congr rfl
    intro i _
    let xi := source.germ.coreRoot q i
    let av := A.eval xi
    let dv := (scalarHopfDelta source.germ.coreRoot q).derivative.eval xi
    let bv :=
      (twoRestartPhasePartnerPolynomial source q a A).eval xi
    have hav : av ≠ 0 := by simpa [av, xi] using hAeval i
    change (xi - a) * av * bv * xi ^ (j : ℕ) / dv =
      ((xi - a) / (av * dv) * av ^ 2) * bv * xi ^ (j : ℕ)
    simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
    calc
      (xi - a) * av * bv * xi ^ (j : ℕ) * dv⁻¹ =
          (av⁻¹ * av) *
            ((xi - a) * av * bv * xi ^ (j : ℕ) * dv⁻¹) := by
              rw [inv_mul_cancel₀ hav, one_mul]
      _ = (xi - a) * (dv⁻¹ * av⁻¹) * (av * av) * bv *
          xi ^ (j : ℕ) := by ring]
  exact horth'

/-- The top Lagrange coefficient formula, in degree-uniform form. -/
theorem twoRestart_sum_eval_div_nodal_derivative_eq_topCoeff
    {n : ℕ} (lam : Fin n → ℝ) (hlam : Function.Injective lam)
    (hn : 0 < n) {R : ℝ[X]} (hdegree : R.natDegree < n) :
    (∑ i : Fin n,
      R.eval (lam i) /
        (Lagrange.nodal Finset.univ lam).derivative.eval (lam i)) =
      R.coeff (n - 1) := by
  have hdegree' : R.degree <
      ((Finset.univ : Finset (Fin n)).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hdegree)
  have h := Lagrange.coeff_eq_sum
    (s := (Finset.univ : Finset (Fin n)))
    (v := lam) hlam.injOn hdegree'
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc
    (∑ i : Fin n,
        R.eval (lam i) /
          (Lagrange.nodal Finset.univ lam).derivative.eval (lam i)) =
        ∑ i : Fin n,
          R.eval (lam i) * Lagrange.nodalWeight Finset.univ lam i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [div_eq_mul_inv,
              Lagrange.nodalWeight_eq_eval_derivative_nodal
                (Finset.mem_univ i)]
    _ = R.coeff (n - 1) := by
      simpa [Lagrange.nodalWeight, div_eq_mul_inv,
        Finset.prod_inv_distrib, Nat.pred_eq_sub_one] using h.symm

private theorem twoRestart_natDegree_le_of_succ_le_of_coeff_succ_eq_zero
    {R : ℝ[X]} {n : ℕ} (hdegree : R.natDegree ≤ n + 1)
    (hcoeff : R.coeff (n + 1) = 0) :
    R.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  by_cases htop : N = n + 1
  · simpa [htop] using hcoeff
  · apply coeff_eq_zero_of_natDegree_lt
    exact hdegree.trans_lt (by omega)

/-- `r` vanishing nodal moments remove all coefficients above degree one
from an `(r+2)`-node interpolation remainder. -/
theorem twoRestart_natDegree_le_one_of_nodal_moments
    {r : ℕ} (lam : Fin (r + 2) → ℝ)
    (hlam : Function.Injective lam)
    {R : ℝ[X]} (hdegree : R.natDegree < r + 2)
    (hmoment : ∀ j : Fin r,
      ∑ i : Fin (r + 2),
        R.eval (lam i) * lam i ^ (j : ℕ) /
          (Lagrange.nodal Finset.univ lam).derivative.eval (lam i) = 0) :
    R.natDegree ≤ 1 := by
  have hdegree0 : R.natDegree ≤ r + 1 := by omega
  have hstep (j : ℕ) (hj : j < r)
      (hdeg : R.natDegree ≤ r + 1 - j) :
      R.natDegree ≤ r - j := by
    let jf : Fin r := ⟨j, hj⟩
    have hprodDegree : (R * X ^ j).natDegree < r + 2 := by
      calc
        (R * X ^ j).natDegree ≤
            R.natDegree + (X ^ j : ℝ[X]).natDegree := natDegree_mul_le
        _ ≤ (r + 1 - j) + j := Nat.add_le_add hdeg (by simp)
        _ = r + 1 := by omega
        _ < r + 2 := by omega
    have htop := twoRestart_sum_eval_div_nodal_derivative_eq_topCoeff
      lam hlam (by omega : 0 < r + 2) hprodDegree
    have htop' :
        (∑ i : Fin (r + 2),
          (R * X ^ j).eval (lam i) /
            (Lagrange.nodal Finset.univ lam).derivative.eval (lam i)) =
          (R * X ^ j).coeff (r + 1) := by
      rw [show r + 2 - 1 = r + 1 by omega] at htop
      exact htop
    have hzero : (R * X ^ j).coeff (r + 1) = 0 := by
      rw [← htop']
      simpa [eval_mul, jf] using hmoment jf
    have hindex : r + 1 = (r + 1 - j) + j := by omega
    rw [hindex, coeff_mul_X_pow] at hzero
    have hsucc : r + 1 - j = (r - j) + 1 := by omega
    rw [hsucc] at hdeg hzero
    exact twoRestart_natDegree_le_of_succ_le_of_coeff_succ_eq_zero
      hdeg hzero
  have hall : ∀ j : ℕ, j ≤ r → R.natDegree ≤ r + 1 - j := by
    intro j hj
    induction j with
    | zero => simpa using hdegree0
    | succ j ih =>
        have hjr : j < r := by omega
        have hprev := ih (by omega)
        have hnext := hstep j hjr hprev
        convert hnext using 1 <;> omega
  have hfinal := hall r le_rfl
  simpa using hfinal

/-- The actual partner's factor remainder has degree at most one. -/
theorem twoRestartPhasePartner_remainder_natDegree_le_one
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a : ℝ} {A : ℝ[X]}
    (hq : q ∈ source.parameterDomain)
    (hAeval : ∀ i : Fin (r + 2),
      A.eval (source.germ.coreRoot q i) ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q a A)).det ≠ 0) :
    (twoRestartPhaseFactorRemainder
      (scalarHopfDelta source.germ.coreRoot q) a A
      (twoRestartPhasePartnerPolynomial source q a A)).natDegree ≤ 1 := by
  let Delta := scalarHopfDelta source.germ.coreRoot q
  let B := twoRestartPhasePartnerPolynomial source q a A
  let F := twoRestartPhaseFactorProduct a A B
  let R := twoRestartPhaseFactorRemainder Delta a A B
  have hDelta : IsMonicOfDegree Delta (r + 2) := by
    dsimp only [Delta]
    rw [← twoRestartScalarFactorAt_delta source hq]
    exact (twoRestartScalarFactorAt source q hq).delta_isMonicOfDegree
      source.restart_ge_two
  have hRdegree : R.natDegree < r + 2 := by
    have h := natDegree_modByMonic_lt F hDelta.monic
      (by intro heq
          have hd := hDelta.natDegree_eq
          rw [heq, natDegree_one] at hd
          omega)
    change R.natDegree < Delta.natDegree at h
    rw [hDelta.natDegree_eq] at h
    exact h
  apply twoRestart_natDegree_le_one_of_nodal_moments
    (source.germ.coreRoot q) (source.coreRoot_injective_on q hq) hRdegree
  intro j
  have hroot (i : Fin (r + 2)) :
      Delta.eval (source.germ.coreRoot q i) = 0 := by
    dsimp only [Delta]
    unfold scalarHopfDelta
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have hremEval (i : Fin (r + 2)) :
      R.eval (source.germ.coreRoot q i) =
        F.eval (source.germ.coreRoot q i) := by
    dsimp only [R, twoRestartPhaseFactorRemainder]
    exact eval₂_modByMonic_eq_self_of_root
      (f := RingHom.id ℝ) (p := F) (q := Delta) (hroot i)
  rw [show (∑ i : Fin (r + 2),
      R.eval (source.germ.coreRoot q i) *
          source.germ.coreRoot q i ^ (j : ℕ) /
        (Lagrange.nodal Finset.univ (source.germ.coreRoot q)).derivative.eval
          (source.germ.coreRoot q i)) =
      ∑ i : Fin (r + 2),
        (source.germ.coreRoot q i - a) *
            A.eval (source.germ.coreRoot q i) *
            B.eval (source.germ.coreRoot q i) *
            source.germ.coreRoot q i ^ (j : ℕ) /
          Delta.derivative.eval (source.germ.coreRoot q i) by
    apply Finset.sum_congr rfl
    intro i _
    rw [hremEval i]
    simp [F, twoRestartPhaseFactorProduct, Delta, scalarHopfDelta,
      Lagrange.nodal]]
  exact twoRestartPhasePartner_factor_moments hAeval hdet j

end

end ProofProject
