module

public import ProofProject.SpectralParametricKernelSchur
public import ProofProject.SpectralNormalizedTangentRateCarrier
public import ProofProject.CanonicalTranslation

@[expose] public section


/-!
# Zero-slice identification of the generic elevation kernels

The analytic Schur extensions are useful for the Hopf implicit-function
argument only after their zero-elevation values are identified with the
polynomial witnesses tangent construction. This module
isolates that algebra at arbitrary restart length.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 3000000

/-! ## A degree-independent Christoffel--Darboux moment lemma -/

/-- If `U` is the top dual monomial for a degree-`r` canonical phase and
`K` satisfies the Christoffel--Darboux divided-difference identity, then
`K` is the reproducing polynomial at `x`. -/
theorem spectralKernel_moment_of_topDual
    {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : 1 ≤ r)
    (lam w : ι → ℝ) (P U K : ℝ[X]) (x : ℝ)
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hPcanonical : P = canonicalMonicPolynomial r lam w)
    (hPdegree : IsMonicOfDegree P r)
    (hU : ∀ j : Fin r,
      ∑ i, w i * U.eval (lam i) * lam i ^ (j : ℕ) =
        if (j : ℕ) + 1 = r then 1 else 0)
    (hKdegree : K.natDegree < r)
    (hidentity : (X - C x) * K =
      C (U.eval x) * P - C (P.eval x) * U)
    (hPx : P.eval x ≠ 0) (j : Fin r) :
    ∑ i, w i * K.eval (lam i) * lam i ^ (j : ℕ) =
      x ^ (j : ℕ) := by
  let m (n : ℕ) : ℝ := ∑ i, w i * K.eval (lam i) * lam i ^ n
  have hPmoment (k : Fin r) :
      ∑ i, w i * P.eval (lam i) * lam i ^ (k : ℕ) = 0 := by
    rw [hPcanonical]
    simpa [canonicalMonicPolynomial_eval] using
      (generalMonicCoefficients_orthogonal r lam w hdet k)
  have hrec (k : Fin r) :
      m ((k : ℕ) + 1) - x * m (k : ℕ) =
        -(P.eval x) * (if (k : ℕ) + 1 = r then 1 else 0) := by
    have heval (i : ι) := congrArg (fun p : ℝ[X] ↦ p.eval (lam i))
      hidentity
    simp only [eval_mul, eval_sub, eval_X, eval_C] at heval
    calc
      m ((k : ℕ) + 1) - x * m (k : ℕ) =
          ∑ i, w i * ((lam i - x) * K.eval (lam i)) *
            lam i ^ (k : ℕ) := by
        simp only [m, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      _ = ∑ i, w i *
          (U.eval x * P.eval (lam i) - P.eval x * U.eval (lam i)) *
            lam i ^ (k : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [heval i]
      _ = U.eval x *
            (∑ i, w i * P.eval (lam i) * lam i ^ (k : ℕ)) -
          P.eval x *
            (∑ i, w i * U.eval (lam i) * lam i ^ (k : ℕ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = -(P.eval x) *
          (if (k : ℕ) + 1 = r then 1 else 0) := by
        rw [hPmoment, hU]
        ring
  have hmom_lt : ∀ k : ℕ, k < r → m k = x ^ k * m 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hklt : k < r := lt_trans (Nat.lt_succ_self k) hk
        have hnot : k + 1 ≠ r := by omega
        have h := hrec ⟨k, hklt⟩
        simp only [Fin.val_mk, hnot, ↓reduceIte, mul_zero, neg_zero,
          Nat.succ_eq_add_one] at h
        rw [ih hklt] at h
        calc
          m (k + 1) = x * (x ^ k * m 0) := by linarith
          _ = x ^ (k + 1) * m 0 := by rw [pow_succ]; ring
  let top : Fin r := ⟨r - 1, by omega⟩
  have htop : (top : ℕ) + 1 = r := by
    dsimp only [top]
    omega
  have hrecTop := hrec top
  rw [if_pos htop] at hrecTop
  have hprevLt : r - 1 < r := by omega
  have hmPrev := hmom_lt (r - 1) hprevLt
  have hpow : x * x ^ (r - 1) = x ^ r := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hr]
  have hmR : m r = x ^ r * m 0 - P.eval x := by
    rw [htop, hmPrev] at hrecTop
    calc
      m r = x * (x ^ (r - 1) * m 0) - P.eval x := by linarith
      _ = x ^ r * m 0 - P.eval x := by rw [← mul_assoc, hpow]
  obtain ⟨R, hPform, hRdegree⟩ :=
    hPdegree.exists_natDegree_lt (Nat.ne_of_gt hr)
  let c : Fin r → ℝ := fun k ↦ R.coeff (k : ℕ)
  have hReval (t : ℝ) : lowerPolynomialEval c t = R.eval t := by
    unfold lowerPolynomialEval c
    rw [R.eval_eq_sum_range' hRdegree]
    exact Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ R.coeff k * t ^ k) r
  have hRmoment :
      ∑ i, w i * K.eval (lam i) * R.eval (lam i) = R.eval x * m 0 := by
    calc
      (∑ i, w i * K.eval (lam i) * R.eval (lam i)) =
          ∑ i, ∑ k : Fin r,
            c k * (w i * K.eval (lam i) * lam i ^ (k : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hReval]
        unfold lowerPolynomialEval
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = ∑ k : Fin r, ∑ i,
          c k * (w i * K.eval (lam i) * lam i ^ (k : ℕ)) := by
        rw [Finset.sum_comm]
      _ = ∑ k : Fin r, c k * m (k : ℕ) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
      _ = ∑ k : Fin r, c k * (x ^ (k : ℕ) * m 0) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hmom_lt (k : ℕ) k.isLt]
      _ = lowerPolynomialEval c x * m 0 := by
        unfold lowerPolynomialEval
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = R.eval x * m 0 := by rw [hReval]
  have horth : ∑ i, w i * P.eval (lam i) * K.eval (lam i) = 0 := by
    rw [hPcanonical]
    exact canonicalMonicPolynomial_orthogonal_polynomial hdet hKdegree
  have horth' : m r + R.eval x * m 0 = 0 := by
    rw [hPform] at horth
    simp only [eval_add, eval_pow, eval_X] at horth
    have hsplit :
        (∑ i, w i * (lam i ^ r + R.eval (lam i)) * K.eval (lam i)) =
          m r + ∑ i, w i * K.eval (lam i) * R.eval (lam i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsplit, hRmoment] at horth
    exact horth
  have hPeval : P.eval x = x ^ r + R.eval x := by
    rw [hPform]
    simp
  have hcancel : P.eval x * m 0 = P.eval x := by
    rw [hmR] at horth'
    rw [hPeval]
    ring_nf at horth' ⊢
    linarith
  have hm0 : m 0 = 1 := by
    apply mul_left_cancel₀ hPx
    simpa using hcancel
  change m (j : ℕ) = x ^ (j : ℕ)
  rw [hmom_lt (j : ℕ) j.isLt, hm0, mul_one]

/-! ## Top-dual moments from a scalar tangent construction -/

private theorem scalarFactor_weightP_mul_UP_eq
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) (AP BP UP : ℝ[X])
    (hfactor : data.delta hr = AP * data.P + BP)
    (hUPidentity : C data.C0 * (X - C a) * UP =
      C (BP.eval a / data.P.eval a) * data.P - BP)
    (hxa : ∀ i, data.coreRoot hr i ≠ a)
    (i : Fin (r + 2)) :
    data.phaseWeightP hr a i * UP.eval (data.coreRoot hr i) =
      ((BP.eval a / data.P.eval a) + AP.eval (data.coreRoot hr i)) /
        (data.delta hr).derivative.eval (data.coreRoot hr i) := by
  let x := data.coreRoot hr i
  let pv := data.P.eval x
  let qv := data.Q.eval x
  let dp := (data.delta hr).derivative.eval x
  let s := BP.eval a / data.P.eval a
  have hdp : dp ≠ 0 := by
    have hnw := Lagrange.nodalWeight_ne_zero
      (data.coreRoot_injective hr).injOn (Finset.mem_univ i)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
      (s := Finset.univ) (v := data.coreRoot hr) (i := i)
      (Finset.mem_univ i)] at hnw
    dsimp only [dp]
    rw [data.delta_eq_nodal hr]
    intro hzero
    apply hnw
    rw [show data.coreRoot hr i = x by rfl, hzero, inv_zero]
  have hpq : pv * qv = data.C0 := by
    simpa [x, pv, qv] using data.coreRoot_product_eq_C0 hr i
  have hdelta : (data.delta hr).eval x = 0 := by
    rw [data.delta_eq_nodal hr]
    simp only [Lagrange.nodal, eval_prod, eval_sub, eval_X, eval_C]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [x]
  have hBP : BP.eval x = -(AP.eval x) * pv := by
    have h := congrArg (fun p : ℝ[X] ↦ p.eval x) hfactor
    simp only [eval_add, eval_mul] at h
    change (data.delta hr).eval x = AP.eval x * pv + BP.eval x at h
    rw [hdelta] at h
    linarith
  have hUP := congrArg (fun p : ℝ[X] ↦ p.eval x) hUPidentity
  simp only [eval_mul, eval_C, eval_sub, eval_X] at hUP
  change data.C0 * (x - a) * UP.eval x = s * pv - BP.eval x at hUP
  rw [hBP] at hUP
  change ((x - a) * qv / dp) * UP.eval x = (s + AP.eval x) / dp
  have hC : data.C0 ≠ 0 := data.C0_pos.ne'
  have hxa' : x - a ≠ 0 := sub_ne_zero.mpr (hxa i)
  field_simp [hdp, hC, hxa'] at hUP ⊢
  apply mul_left_cancel₀ hC
  calc
    data.C0 * ((x - a) * UP.eval x * qv) =
        qv * (data.C0 * (x - a) * UP.eval x) := by ring
    _ = qv * (pv * (s - -(AP.eval x))) := by rw [hUP]
    _ = data.C0 * (s + AP.eval x) := by
      rw [← hpq]
      ring

theorem scalarFactor_UP_topDual_moment
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) (AP BP UP : ℝ[X])
    (hfactor : data.delta hr = AP * data.P + BP)
    (hBPdegree : BP.natDegree < r)
    (hUPidentity : C data.C0 * (X - C a) * UP =
      C (BP.eval a / data.P.eval a) * data.P - BP)
    (hxa : ∀ i, data.coreRoot hr i ≠ a)
    (j : Fin r) :
    ∑ i : Fin (r + 2), data.phaseWeightP hr a i *
        UP.eval (data.coreRoot hr i) *
          data.coreRoot hr i ^ (j : ℕ) =
      if (j : ℕ) + 1 = r then 1 else 0 := by
  have hBPdegree' : BP.degree < data.P.degree := by
    by_cases hBPzero : BP = 0
    · rw [hBPzero, degree_zero,
        degree_eq_natDegree data.P_monic.monic.ne_zero,
        data.P_monic.natDegree_eq]
      exact WithBot.bot_lt_coe r
    · rw [degree_eq_natDegree hBPzero,
        degree_eq_natDegree data.P_monic.monic.ne_zero,
        data.P_monic.natDegree_eq]
      exact_mod_cast hBPdegree
  have hunique := Polynomial.div_modByMonic_unique AP BP data.P_monic.monic
    ⟨by
      calc
        BP + data.P * AP = AP * data.P + BP := by ring
        _ = data.delta hr := hfactor.symm,
      hBPdegree'⟩
  have hAPeq : AP = scalarTangentAP (data.delta hr) data.P := by
    simpa [scalarTangentAP] using hunique.1.symm
  have hAPdegree : IsMonicOfDegree AP 2 := by
    rw [hAPeq]
    exact scalarTangentAP_isMonicOfDegree
      (data.delta_isMonicOfDegree hr) data.P_monic
  have hpoint (i : Fin (r + 2)) := scalarFactor_weightP_mul_UP_eq
    hr data a AP BP UP hfactor hUPidentity hxa i
  let s := BP.eval a / data.P.eval a
  let R : ℝ[X] := (C s + AP) * X ^ (j : ℕ)
  have hR_eval (i : Fin (r + 2)) :
      R.eval (data.coreRoot hr i) =
        (s + AP.eval (data.coreRoot hr i)) *
          data.coreRoot hr i ^ (j : ℕ) := by
    simp [R]
  have hreduce :
      (∑ i : Fin (r + 2), data.phaseWeightP hr a i *
          UP.eval (data.coreRoot hr i) *
            data.coreRoot hr i ^ (j : ℕ)) =
        ∑ i : Fin (r + 2),
          R.eval (data.coreRoot hr i) /
            (data.delta hr).derivative.eval (data.coreRoot hr i) := by
    apply Finset.sum_congr rfl
    intro i _hi
    rw [hpoint i, hR_eval]
    ring
  rw [hreduce]
  by_cases hj : (j : ℕ) + 1 = r
  · have hmonicBase : IsMonicOfDegree (C s + AP) 2 :=
      Polynomial.IsMonicOfDegree.add_left (by simp) hAPdegree
    have hmonicRaw : IsMonicOfDegree R (2 + (j : ℕ)) := by
      simpa [R] using hmonicBase.mul (isMonicOfDegree_X_pow ℝ (j : ℕ))
    have hdegree : 2 + (j : ℕ) = r + 1 := by omega
    have hmonic : IsMonicOfDegree R (r + 1) := by
      simpa only [hdegree] using hmonicRaw
    have hlag := sum_eval_div_nodal_derivative_eq_one
      (data.coreRoot hr) (data.coreRoot_injective hr)
      hmonic.monic hmonic.natDegree_eq
    rw [← data.delta_eq_nodal hr] at hlag
    simpa [hj] using hlag
  · have hRdegree : R.natDegree < r + 1 := by
      calc
        R.natDegree ≤ (C s + AP).natDegree +
            (X ^ (j : ℕ) : ℝ[X]).natDegree := natDegree_mul_le
        _ ≤ 2 + (j : ℕ) := Nat.add_le_add
          ((natDegree_add_le _ _).trans (max_le (by simp)
            hAPdegree.natDegree_eq.le)) (by simp)
        _ < r + 1 := by omega
    have hlag := sum_eval_div_nodal_derivative_eq_zero
      (data.coreRoot hr) (data.coreRoot_injective hr) hRdegree
    rw [← data.delta_eq_nodal hr] at hlag
    simpa [hj] using hlag

/-- The phase-swapped form of `scalarFactor_UP_topDual_moment`. -/
theorem scalarFactor_UQ_topDual_moment
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) (AQ BQ UQ : ℝ[X])
    (hfactor : data.delta hr = AQ * data.Q + BQ)
    (hBQdegree : BQ.natDegree < r)
    (hUQidentity : C data.C0 * (X - C a) * UQ =
      C (BQ.eval a / data.Q.eval a) * data.Q - BQ)
    (hxa : ∀ i, data.coreRoot hr i ≠ a)
    (j : Fin r) :
    ∑ i : Fin (r + 2), data.phaseWeightQ hr a i *
        UQ.eval (data.coreRoot hr i) *
          data.coreRoot hr i ^ (j : ℕ) =
      if (j : ℕ) + 1 = r then 1 else 0 := by
  let swapped : ScalarEqualityFactorConfiguration r :=
    { P := data.Q
      Q := data.P
      C0 := data.C0
      root := data.root
      P_monic := data.Q_monic
      Q_monic := data.P_monic
      C0_pos := data.C0_pos
      root_injective := data.root_injective
      factorization := by simpa [mul_comm] using data.factorization }
  have hdelta : swapped.delta hr = data.delta hr := by
    unfold ScalarEqualityFactorConfiguration.delta
    rfl
  have hcore (i : Fin (r + 2)) :
      swapped.coreRoot hr i = data.coreRoot hr i := by
    unfold ScalarEqualityFactorConfiguration.coreRoot
    rfl
  have hphase (i : Fin (r + 2)) :
      swapped.phaseWeightP hr a i = data.phaseWeightQ hr a i := by
    unfold ScalarEqualityFactorConfiguration.phaseWeightP
      ScalarEqualityFactorConfiguration.phaseWeightQ
    rw [hcore, hdelta]
  have hfactor' : swapped.delta hr = AQ * swapped.P + BQ := by
    rw [hdelta]
    simpa [swapped] using hfactor
  have hUQidentity' : C swapped.C0 * (X - C a) * UQ =
      C (BQ.eval a / swapped.P.eval a) * swapped.P - BQ := by
    simpa [swapped] using hUQidentity
  have hxa' : ∀ i, swapped.coreRoot hr i ≠ a := by
    intro i
    rw [hcore]
    exact hxa i
  have h := scalarFactor_UP_topDual_moment hr swapped a AQ BQ UQ
    hfactor' hBQdegree hUQidentity' hxa' j
  calc
    (∑ i : Fin (r + 2), data.phaseWeightQ hr a i *
        UQ.eval (data.coreRoot hr i) *
          data.coreRoot hr i ^ (j : ℕ)) =
        ∑ i : Fin (r + 2), swapped.phaseWeightP hr a i *
          UQ.eval (swapped.coreRoot hr i) *
            swapped.coreRoot hr i ^ (j : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [hphase, hcore]
    _ = if (j : ℕ) + 1 = r then 1 else 0 := h

/-! ## The scalar factor configuration at every source parameter -/

private theorem spectral_finprod_cast_eq
    {n m : ℕ} {M : Type*} [CommMonoid M]
    (h : n = m) (f : Fin m → M) :
    (∏ i : Fin n, f (Fin.cast h i)) = ∏ i : Fin m, f i :=
  Fin.prod_congr' f h

/-- Full equality-root list at an arbitrary parameter chart. -/
def spectralEqualityRootAt {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) (q : ℝ) :
    Fin (2 * r) → ℝ :=
  let size : 2 * r = (r + 2) + (r - 2) := by
    have hrs := source.restart_ge_four
    omega
  let joined : Fin ((r + 2) + (r - 2)) → ℝ :=
    Fin.append (source.germ.coreRoot q) (source.removedRoot q)
  joined ∘ Fin.cast size

theorem spectralEqualityRootAt_injective {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (hq : q ∈ source.parameterDomain) :
    Function.Injective (spectralEqualityRootAt source q) := by
  apply (Fin.append_injective_iff.mpr
    ⟨source.coreRoot_injective_on q hq,
      source.removedRoot_injective_on q hq,
      source.core_removed_ne_on q hq⟩).comp
  exact Fin.cast_injective _

/-- The equality-factor configuration supplied by the source germ at `q`. -/
def spectralScalarFactorAt {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (hq : q ∈ source.parameterDomain) :
    ScalarEqualityFactorConfiguration r where
  P := source.P q
  Q := source.Q q
  C0 := source.C0
  root := spectralEqualityRootAt source q
  P_monic := source.P_monic_on q hq
  Q_monic := source.Q_monic_on q hq
  C0_pos := source.C0_pos
  root_injective := spectralEqualityRootAt_injective source q hq
  factorization := by
    rw [source.factorization_on q hq]
    let core : Fin (r + 2) → ℝ := source.germ.coreRoot q
    let hidden : Fin (r - 2) → ℝ := source.removedRoot q
    let joined : Fin ((r + 2) + (r - 2)) → ℝ := Fin.append core hidden
    let factor : Fin ((r + 2) + (r - 2)) → ℝ[X] :=
      fun i ↦ X - C (joined i)
    have hrs := source.restart_ge_four
    let size : 2 * r = (r + 2) + (r - 2) := by omega
    have hcast :
        (∏ i : Fin (2 * r),
          (X - C (spectralEqualityRootAt source q i))) =
        ∏ i : Fin ((r + 2) + (r - 2)), factor i := by
      change (∏ i : Fin (2 * r), factor (Fin.cast size i)) =
        ∏ i : Fin ((r + 2) + (r - 2)), factor i
      exact spectral_finprod_cast_eq size factor
    rw [hcast, Fin.prod_univ_add]
    simp only [scalarHopfDelta, scalarHopfH, factor, joined, core,
      hidden, Fin.append_left, Fin.append_right]

@[simp] theorem spectralScalarFactorAt_coreRoot {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (hq : q ∈ source.parameterDomain) (i : Fin (r + 2)) :
    (spectralScalarFactorAt source q hq).coreRoot
        source.restart_ge_two i = source.germ.coreRoot q i := by
  simp [ScalarEqualityFactorConfiguration.coreRoot,
    spectralScalarFactorAt, spectralEqualityRootAt]

@[simp] theorem spectralScalarFactorAt_delta {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (hq : q ∈ source.parameterDomain) :
    (spectralScalarFactorAt source q hq).delta
        source.restart_ge_two = scalarHopfDelta source.germ.coreRoot q := by
  apply Polynomial.funext
  intro t
  simp only [ScalarEqualityFactorConfiguration.delta, scalarHopfDelta,
    eval_prod, eval_sub, eval_X, eval_C]
  apply Finset.prod_congr rfl
  intro i _hi
  change t - (spectralScalarFactorAt source q hq).coreRoot
      source.restart_ge_two i = t - source.germ.coreRoot q i
  rw [spectralScalarFactorAt_coreRoot]

@[simp] theorem spectralScalarFactorAt_phaseWeightP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (hq : q ∈ source.parameterDomain) (i : Fin (r + 2)) :
    (spectralScalarFactorAt source q hq).phaseWeightP
        source.restart_ge_two a i =
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a i := by
  simp only [ScalarEqualityFactorConfiguration.phaseWeightP,
    scalarHopfPhaseWeightP]
  rw [spectralScalarFactorAt_coreRoot,
    spectralScalarFactorAt_delta]
  rfl

@[simp] theorem spectralScalarFactorAt_phaseWeightQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (hq : q ∈ source.parameterDomain) (i : Fin (r + 2)) :
    (spectralScalarFactorAt source q hq).phaseWeightQ
        source.restart_ge_two a i =
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i := by
  simp only [ScalarEqualityFactorConfiguration.phaseWeightQ,
    scalarHopfPhaseWeightQ]
  rw [spectralScalarFactorAt_coreRoot,
    spectralScalarFactorAt_delta]
  rfl

/-! ## Reproducing moments of the witnesses in the tangent construction -/

/-- The `KP/KQ` polynomials supplied by any scalar tangent construction are
the two reproducing polynomials for the corresponding core phase measures. -/
theorem exists_tangentRateWitness_with_reproducingMoments
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a x normal : ℝ) (tangent : Fin (r - 1) → ℝ)
    (hconstruction : IsScalarHopfTangentConstruction hr
      data.P data.Q data.C0 (data.delta hr) a x normal tangent)
    (hPa : data.P.eval a ≠ 0) (hQa : data.Q.eval a ≠ 0)
    (hxa : ∀ i, data.coreRoot hr i ≠ a)
    (hproduct : data.P.eval x * data.Q.eval x = -data.C0)
    (hdetP : (finiteMomentGram r (data.coreRoot hr)
      (data.phaseWeightP hr a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (data.coreRoot hr)
      (data.phaseWeightQ hr a)).det ≠ 0) :
    ∃ w : ScalarHopfTangentRateWitness hr data.P data.Q data.C0
        (data.delta hr) a x normal tangent,
      w.KP.natDegree < r ∧ w.KQ.natDegree < r ∧
      (∀ j : Fin r,
        ∑ i, data.phaseWeightP hr a i * w.KP.eval (data.coreRoot hr i) *
            data.coreRoot hr i ^ (j : ℕ) = x ^ (j : ℕ)) ∧
      (∀ j : Fin r,
        ∑ i, data.phaseWeightQ hr a i * w.KQ.eval (data.coreRoot hr i) *
            data.coreRoot hr i ^ (j : ℕ) = x ^ (j : ℕ)) := by
  rcases hconstruction with
    ⟨AP, BP, AQ, BQ, UP, UQ, KP, KQ, L,
      hPfactor, hBPdegree, hQfactor, hBQdegree,
      hUPidentity, hUQidentity, hKPidentity, hKQidentity,
      hLidentity, hVC, hfactor⟩
  let w : ScalarHopfTangentRateWitness hr data.P data.Q data.C0
      (data.delta hr) a x normal tangent :=
    { KP := KP
      KQ := KQ
      L := L
      L_identity := hLidentity
      tangent_C := hVC
      factor_identity := hfactor }
  have hBPdegree' : BP.degree < data.P.degree := by
    by_cases hBPzero : BP = 0
    · rw [hBPzero, degree_zero,
        degree_eq_natDegree data.P_monic.monic.ne_zero,
        data.P_monic.natDegree_eq]
      exact WithBot.bot_lt_coe r
    · rw [degree_eq_natDegree hBPzero,
        degree_eq_natDegree data.P_monic.monic.ne_zero,
        data.P_monic.natDegree_eq]
      exact_mod_cast hBPdegree
  have hBQdegree' : BQ.degree < data.Q.degree := by
    by_cases hBQzero : BQ = 0
    · rw [hBQzero, degree_zero,
        degree_eq_natDegree data.Q_monic.monic.ne_zero,
        data.Q_monic.natDegree_eq]
      exact WithBot.bot_lt_coe r
    · rw [degree_eq_natDegree hBQzero,
        degree_eq_natDegree data.Q_monic.monic.ne_zero,
        data.Q_monic.natDegree_eq]
      exact_mod_cast hBQdegree
  have hPunique := Polynomial.div_modByMonic_unique AP BP data.P_monic.monic
    ⟨by
      calc
        BP + data.P * AP = AP * data.P + BP := by ring
        _ = data.delta hr := hPfactor.symm,
      hBPdegree'⟩
  have hQunique := Polynomial.div_modByMonic_unique AQ BQ data.Q_monic.monic
    ⟨by
      calc
        BQ + data.Q * AQ = AQ * data.Q + BQ := by ring
        _ = data.delta hr := hQfactor.symm,
      hBQdegree'⟩
  have hBP : BP = scalarTangentBP (data.delta hr) data.P := by
    simpa [scalarTangentBP] using hPunique.2.symm
  have hBQ : BQ = scalarTangentBP (data.delta hr) data.Q := by
    simpa [scalarTangentBP] using hQunique.2.symm
  have hlinear : C data.C0 * (X - C a) ≠ (0 : ℝ[X]) :=
    mul_ne_zero (C_ne_zero.mpr data.C0_pos.ne') (monic_X_sub_C a).ne_zero
  have hUP : UP = scalarTangentUPolynomial data.C0 data.P
      (scalarTangentBP (data.delta hr) data.P) a := by
    rw [hBP] at hUPidentity
    apply mul_left_cancel₀ hlinear
    exact hUPidentity.trans
      (scalarTangentUPolynomial_identity data.C0_pos.ne' hPa).symm
  have hUQ : UQ = scalarTangentUPolynomial data.C0 data.Q
      (scalarTangentBP (data.delta hr) data.Q) a := by
    rw [hBQ] at hUQidentity
    apply mul_left_cancel₀ hlinear
    exact hUQidentity.trans
      (scalarTangentUPolynomial_identity data.C0_pos.ne' hQa).symm
  have hkernel : X - C x ≠ (0 : ℝ[X]) := (monic_X_sub_C x).ne_zero
  have hKP : KP = scalarTangentKernelPolynomial data.P UP x := by
    apply mul_left_cancel₀ hkernel
    exact hKPidentity.trans
      (scalarTangentKernelPolynomial_identity data.P UP x).symm
  have hKQ : KQ = scalarTangentKernelPolynomial data.Q UQ x := by
    apply mul_left_cancel₀ hkernel
    exact hKQidentity.trans
      (scalarTangentKernelPolynomial_identity data.Q UQ x).symm
  have hUPdegree : UP.natDegree < r := by
    rw [hUP]
    exact scalarTangentUPolynomial_natDegree_lt hr data.P_monic
      (scalarTangentBP_natDegree_lt (by omega) data.P_monic)
  have hUQdegree : UQ.natDegree < r := by
    rw [hUQ]
    exact scalarTangentUPolynomial_natDegree_lt hr data.Q_monic
      (scalarTangentBP_natDegree_lt (by omega) data.Q_monic)
  have hKPdegree : KP.natDegree < r := by
    rw [hKP]
    exact scalarTangentKernelPolynomial_natDegree_lt hr data.P_monic hUPdegree
  have hKQdegree : KQ.natDegree < r := by
    rw [hKQ]
    exact scalarTangentKernelPolynomial_natDegree_lt hr data.Q_monic hUQdegree
  have hPcanonical : data.P = canonicalMonicPolynomial r
      (data.coreRoot hr) (data.phaseWeightP hr a) := by
    apply eq_canonicalMonicPolynomial_of_monic_orthogonal (by omega)
      hdetP data.P_monic
    exact data.phaseWeightP_orthogonal hr a
  have hQcanonical : data.Q = canonicalMonicPolynomial r
      (data.coreRoot hr) (data.phaseWeightQ hr a) := by
    apply eq_canonicalMonicPolynomial_of_monic_orthogonal (by omega)
      hdetQ data.Q_monic
    exact data.phaseWeightQ_orthogonal hr a
  have hPx : data.P.eval x ≠ 0 := by
    intro hp
    rw [hp, zero_mul] at hproduct
    exact data.C0_pos.ne' (by linarith)
  have hQx : data.Q.eval x ≠ 0 := by
    intro hq
    rw [hq, mul_zero] at hproduct
    exact data.C0_pos.ne' (by linarith)
  have hUPmom := scalarFactor_UP_topDual_moment hr data a AP BP UP
    hPfactor hBPdegree hUPidentity hxa
  have hUQmom := scalarFactor_UQ_topDual_moment hr data a AQ BQ UQ
    hQfactor hBQdegree hUQidentity hxa
  refine ⟨w, hKPdegree, hKQdegree, ?_, ?_⟩
  · intro j
    exact spectralKernel_moment_of_topDual (by omega)
      (data.coreRoot hr) (data.phaseWeightP hr a) data.P UP KP x
      hdetP hPcanonical data.P_monic hUPmom hKPdegree hKPidentity hPx j
  · intro j
    exact spectralKernel_moment_of_topDual (by omega)
      (data.coreRoot hr) (data.phaseWeightQ hr a) data.Q UQ KQ x
      hdetQ hQcanonical data.Q_monic hUQmom hKQdegree hKQidentity hQx j

/-! ## From reproducing moments to inverse-Gram evaluation -/

theorem spectralReproducingKernelOldBlockValue_eq_polynomial_eval
    {ι : Type*} [Fintype ι]
    (r : ℕ) (lam weight : ι → ℝ) (h t : ℝ) (K : ℝ[X])
    (hdet : (finiteMomentGram r lam weight).det ≠ 0)
    (hdegree : K.natDegree < r)
    (hmoment : ∀ j : Fin r,
      ∑ i, weight i * K.eval (lam i) * lam i ^ (j : ℕ) =
        h ^ (j : ℕ)) :
    reproducingKernelOldBlockValue (finiteMomentGram r lam weight)
        (fun j ↦ t ^ (j : ℕ)) (fun j ↦ h ^ (j : ℕ)) =
      K.eval t := by
  let G := finiteMomentGram r lam weight
  let e : Fin r → ℝ := fun j ↦ h ^ (j : ℕ)
  let c : Fin r → ℝ := fun j ↦ K.coeff (j : ℕ)
  have hKeval (x : ℝ) : lowerPolynomialEval c x = K.eval x := by
    unfold lowerPolynomialEval c
    rw [K.eval_eq_sum_range' hdegree]
    exact Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ K.coeff j * x ^ j) r
  have hGc : G.mulVec c = e := by
    funext j
    rw [show G.mulVec c j =
        ∑ i, weight i * lowerPolynomialEval c (lam i) *
          lam i ^ (j : ℕ) by
      exact finiteMomentGram_mulVec r lam weight c j]
    simpa only [hKeval] using hmoment j
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
  have hsolve : G.mulVec (G⁻¹.mulVec e) = e := by
    calc
      G.mulVec (G⁻¹.mulVec e) = (G * G⁻¹).mulVec e :=
        Matrix.mulVec_mulVec e G G⁻¹
      _ = e := by rw [Matrix.mul_nonsing_inv G hunit, Matrix.one_mulVec]
  have hcoeff : G⁻¹.mulVec e = c :=
    Matrix.mulVec_injective_of_det_ne_zero hdet (hsolve.trans hGc.symm)
  unfold reproducingKernelOldBlockValue dotProduct
  rw [hcoeff]
  rw [← hKeval t]
  unfold lowerPolynomialEval
  apply Finset.sum_congr rfl
  intro j _hj
  ring

@[simp] theorem spectralParametricOldKernelBasis_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a t : ℝ) (j : Fin r) :
    spectralParametricOldKernelBasis source ((q, a), 0) t j =
      t ^ (j : ℕ) := by
  simp [spectralParametricOldKernelBasis,
    spectralParametricRightInverseScale,
    spectralParametricRightScaleDenominator]

theorem spectralParametricBoundedPhaseWeightP_zero_of_coreRoot_eq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ)
    (hcore : spectralParametricCoreRoot source (q, 0) =
      source.germ.coreRoot q) (i : Fin (r + 2)) :
    spectralParametricBoundedPhaseWeightP source i ((q, a), 0) =
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a i := by
  unfold spectralParametricBoundedPhaseWeightP
    spectralParametricBoundedPhaseCorrectionP
    spectralParametricContinuedPhaseWeightP
    oneStepParametricContinuedPhaseWeight scalarHopfPhaseWeightP
  simp only [zero_pow, zero_mul, add_zero, one_mul, zero_add, div_one,
    parameterizedPolynomialEval, hcore]
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)]
  simp only [div_eq_mul_inv, scalarHopfDelta, Lagrange.nodal]
  ring

theorem spectralParametricBoundedPhaseWeightQ_zero_of_coreRoot_eq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ)
    (hcore : spectralParametricCoreRoot source (q, 0) =
      source.germ.coreRoot q) (i : Fin (r + 2)) :
    spectralParametricBoundedPhaseWeightQ source i ((q, a), 0) =
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i := by
  unfold spectralParametricBoundedPhaseWeightQ
    spectralParametricBoundedPhaseCorrectionQ
    spectralParametricContinuedPhaseWeightQ
    oneStepParametricContinuedPhaseWeight scalarHopfPhaseWeightQ
  simp only [zero_pow, zero_mul, add_zero, one_mul, zero_add, div_one,
    parameterizedPolynomialEval, hcore]
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)]
  simp only [div_eq_mul_inv, scalarHopfDelta, Lagrange.nodal]
  ring

theorem spectralParametricBoundedKernelGramP_zero_of_coreRoot_eq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ)
    (hcore : spectralParametricCoreRoot source (q, 0) =
      source.germ.coreRoot q) :
    spectralParametricBoundedKernelGramP source ((q, a), 0) =
      finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a) := by
  ext j k
  unfold spectralParametricBoundedKernelGramP
    spectralParametricBoundedKernelGram finiteMomentGram
  apply Finset.sum_congr rfl
  intro i _hi
  rw [spectralParametricBoundedPhaseWeightP_zero_of_coreRoot_eq
    source q a hcore i]
  simp only [hcore, spectralParametricOldKernelBasis_zero, pow_add]
  ring

theorem spectralParametricBoundedKernelGramQ_zero_of_coreRoot_eq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ)
    (hcore : spectralParametricCoreRoot source (q, 0) =
      source.germ.coreRoot q) :
    spectralParametricBoundedKernelGramQ source ((q, a), 0) =
      finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a) := by
  ext j k
  unfold spectralParametricBoundedKernelGramQ
    spectralParametricBoundedKernelGram finiteMomentGram
  apply Finset.sum_congr rfl
  intro i _hi
  rw [spectralParametricBoundedPhaseWeightQ_zero_of_coreRoot_eq
    source q a hcore i]
  simp only [hcore, spectralParametricOldKernelBasis_zero, pow_add]
  ring

theorem spectralParametricKernelExtensionP_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a t g : ℝ) :
    spectralParametricKernelExtensionP source ((q, a), 0) t g =
      reproducingKernelOldBlockValue
        (spectralParametricBoundedKernelGramP source ((q, a), 0))
        (fun j : Fin r ↦ t ^ (j : ℕ)) (fun j : Fin r ↦ g ^ (j : ℕ)) := by
  unfold spectralParametricKernelExtensionP
  simp only [zero_mul, add_zero]
  congr 1
  · funext j
    exact spectralParametricOldKernelBasis_zero source q a t j
  · funext j
    exact spectralParametricOldKernelBasis_zero source q a g j

theorem spectralParametricKernelExtensionQ_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a t g : ℝ) :
    spectralParametricKernelExtensionQ source ((q, a), 0) t g =
      reproducingKernelOldBlockValue
        (spectralParametricBoundedKernelGramQ source ((q, a), 0))
        (fun j : Fin r ↦ t ^ (j : ℕ)) (fun j : Fin r ↦ g ^ (j : ℕ)) := by
  have hexp : 2 * r - 1 ≠ 0 := by
    have hrs := source.restart_ge_four
    omega
  unfold spectralParametricKernelExtensionQ
  rw [zero_pow hexp, zero_mul, add_zero]
  congr 1
  · funext j
    exact spectralParametricOldKernelBasis_zero source q a t j
  · funext j
    exact spectralParametricOldKernelBasis_zero source q a g j

/-- Pointwise zero-slice bridge. All hypotheses below are
open conditions that hold on a neighborhood of the selected `(q,a)`; the
next theorem packages that neighborhood. -/
theorem exists_spectralZeroSliceTangentRateWitness
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2)
    (hq : q ∈ source.parameterDomain) (ha : a ∈ source.recoveryDomain)
    (hcore : spectralParametricCoreRoot source (q, 0) =
      source.germ.coreRoot q)
    (hext : spectralParametricExternalRoot source (q, 0) =
      source.germ.externalRoot q)
    (hPa : (source.P q).eval a ≠ 0)
    (hQa : (source.Q q).eval a ≠ 0)
    (hxa : ∀ i, source.germ.coreRoot q i ≠ a)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    ∃ w : ScalarHopfTangentRateWitness source.restart_ge_two
        (source.P q) (source.Q q) source.C0
        (scalarHopfDelta source.germ.coreRoot q) a
        (source.germ.externalRoot q g)
        (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
          q a g)
        (source.germ.tangent q a g),
      ∀ t : ℝ,
        spectralParametricKernelExtensionP source ((q, a), 0) t
            (spectralParametricExternalRoot source (q, 0) g) =
          w.KP.eval t ∧
        spectralParametricKernelExtensionQ source ((q, a), 0) t
            (spectralParametricExternalRoot source (q, 0) g) =
          w.KQ.eval t := by
  let data := spectralScalarFactorAt source q hq
  have hPfield : data.P = source.P q := rfl
  have hQfield : data.Q = source.Q q := rfl
  have hCfield : data.C0 = source.C0 := rfl
  have hdelta : data.delta source.restart_ge_two =
      scalarHopfDelta source.germ.coreRoot q := by
    exact spectralScalarFactorAt_delta source q hq
  have hcoreData : data.coreRoot source.restart_ge_two =
      source.germ.coreRoot q := by
    funext i
    simpa only [data] using
      spectralScalarFactorAt_coreRoot source q hq i
  have hphasePData : data.phaseWeightP source.restart_ge_two a =
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a := by
    funext i
    simpa only [data] using
      spectralScalarFactorAt_phaseWeightP source q a hq i
  have hphaseQData : data.phaseWeightQ source.restart_ge_two a =
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a := by
    funext i
    simpa only [data] using
      spectralScalarFactorAt_phaseWeightQ source q a hq i
  have hconstruction : IsScalarHopfTangentConstruction source.restart_ge_two
      data.P data.Q data.C0 (data.delta source.restart_ge_two) a
      (source.germ.externalRoot q g)
      (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q a g)
      (source.germ.tangent q a g) := by
    rw [hPfield, hQfield, hCfield, hdelta]
    exact source.tangentConstruction_on q hq a ha g
  have hproduct : data.P.eval (source.germ.externalRoot q g) *
      data.Q.eval (source.germ.externalRoot q g) = -data.C0 := by
    rw [hPfield, hQfield, hCfield]
    exact source.external_sheet_on q hq g
  have hxaData : ∀ i, data.coreRoot source.restart_ge_two i ≠ a := by
    intro i
    rw [spectralScalarFactorAt_coreRoot]
    exact hxa i
  have hdetPData : (finiteMomentGram r
      (data.coreRoot source.restart_ge_two)
      (data.phaseWeightP source.restart_ge_two a)).det ≠ 0 := by
    rw [hcoreData, hphasePData]
    exact hdetP
  have hdetQData : (finiteMomentGram r
      (data.coreRoot source.restart_ge_two)
      (data.phaseWeightQ source.restart_ge_two a)).det ≠ 0 := by
    rw [hcoreData, hphaseQData]
    exact hdetQ
  have hwData :=
    exists_tangentRateWitness_with_reproducingMoments
      source.restart_ge_two data a (source.germ.externalRoot q g)
      (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q a g)
      (source.germ.tangent q a g) hconstruction
      (by rw [hPfield]; exact hPa) (by rw [hQfield]; exact hQa)
      hxaData hproduct hdetPData hdetQData
  rw [← hPfield, ← hQfield, ← hCfield, ← hdelta]
  obtain ⟨w, hKPdegree, hKQdegree, hKPmoment, hKQmoment⟩ := hwData
  rw [hcoreData, hphasePData] at hKPmoment
  rw [hcoreData, hphaseQData] at hKQmoment
  refine ⟨w, ?_⟩
  intro t
  constructor
  · rw [spectralParametricKernelExtensionP_zero,
      congrFun hext g,
      spectralParametricBoundedKernelGramP_zero_of_coreRoot_eq
        source q a hcore]
    exact spectralReproducingKernelOldBlockValue_eq_polynomial_eval
      r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a)
      (source.germ.externalRoot q g) t w.KP hdetP hKPdegree
      hKPmoment
  · rw [spectralParametricKernelExtensionQ_zero,
      congrFun hext g,
      spectralParametricBoundedKernelGramQ_zero_of_coreRoot_eq
        source q a hcore]
    exact spectralReproducingKernelOldBlockValue_eq_polynomial_eval
      r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)
      (source.germ.externalRoot q g) t w.KQ hdetQ hKQdegree
      hKQmoment

/-! ## The complete zero-slice germ -/

private theorem spectralAnalyticAt_matrixDet
    {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n]
    (A : E → Matrix n n ℝ) (x : E)
    (hA : ∀ i j, AnalyticAt ℝ (fun y ↦ A y i j) x) :
    AnalyticAt ℝ (fun y ↦ (A y).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.univ.analyticAt_fun_sum
  intro sigma _hsigma
  exact analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _hi ↦ hA (sigma i) i)

/-- On the whole source `(q,a)` germ, the zero-elevation analytic kernels
are exactly the polynomial witnesses from `tangentConstruction_on`. -/
theorem spectralParametricKernel_zeroSlice_eventually
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (source.parameter, source.germ.recovery source.parameter),
      ∀ g : Fin 2,
        ∃ w : ScalarHopfTangentRateWitness source.restart_ge_two
            (source.P qa.1) (source.Q qa.1) source.C0
            (scalarHopfDelta source.germ.coreRoot qa.1) qa.2
            (source.germ.externalRoot qa.1 g)
            (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
              qa.1 qa.2 g)
            (source.germ.tangent qa.1 qa.2 g),
          ∀ t : ℝ,
            spectralParametricKernelExtensionP source (qa, 0) t
                (spectralParametricExternalRoot source (qa.1, 0) g) =
              w.KP.eval t ∧
            spectralParametricKernelExtensionQ source (qa, 0) t
                (spectralParametricExternalRoot source (qa.1, 0) g) =
              w.KQ.eval t := by
  let base : ℝ × ℝ :=
    (source.parameter, source.germ.recovery source.parameter)
  have hfst : Tendsto Prod.fst (nhds base) (nhds source.parameter) :=
    continuousAt_fst
  have hsnd : Tendsto Prod.snd (nhds base)
      (nhds (source.germ.recovery source.parameter)) := continuousAt_snd
  have hinsert : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ (qa, (0 : ℝ))) base := analyticAt_id.prod analyticAt_const
  have hdetPAnalytic : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (spectralParametricBoundedKernelGramP source (qa, 0)).det)
      base := by
    apply spectralAnalyticAt_matrixDet
    intro i j
    change AnalyticAt ℝ
      ((fun qae ↦ spectralParametricBoundedKernelGramP source qae i j) ∘
        fun qa : ℝ × ℝ ↦ (qa, (0 : ℝ))) base
    exact (spectralParametricBoundedKernelGramP_analyticAt source
      (source.germ.recovery source.parameter) i j).comp_of_eq hinsert rfl
  have hdetQAnalytic : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (spectralParametricBoundedKernelGramQ source (qa, 0)).det)
      base := by
    apply spectralAnalyticAt_matrixDet
    intro i j
    change AnalyticAt ℝ
      ((fun qae ↦ spectralParametricBoundedKernelGramQ source qae i j) ∘
        fun qa : ℝ × ℝ ↦ (qa, (0 : ℝ))) base
    exact (spectralParametricBoundedKernelGramQ_analyticAt source
      (source.germ.recovery source.parameter) i j).comp_of_eq hinsert rfl
  have hdetPBase :
      (spectralParametricBoundedKernelGramP source (base, 0)).det ≠ 0 := by
    dsimp only [base]
    rw [spectralParametricBoundedKernelGramP_base]
    exact spectralCoreMomentGramP_det_ne_zero source
  have hdetQBase :
      (spectralParametricBoundedKernelGramQ source (base, 0)).det ≠ 0 := by
    dsimp only [base]
    rw [spectralParametricBoundedKernelGramQ_base]
    exact spectralCoreMomentGramQ_det_ne_zero source
  have hdetPEventually := hdetPAnalytic.continuousAt.eventually_ne hdetPBase
  have hdetQEventually := hdetQAnalytic.continuousAt.eventually_ne hdetQBase
  have hPaEventually : ∀ᶠ qa in nhds base,
      (source.P qa.1).eval qa.2 ≠ 0 := by
    have h := (source.evalP_analyticAt
      (source.germ.recovery source.parameter)).continuousAt.eventually_ne
        source.P_recovery_ne
    simpa [base, parameterizedPolynomialEval] using h
  have hQaEventually : ∀ᶠ qa in nhds base,
      (source.Q qa.1).eval qa.2 ≠ 0 := by
    have h := (source.evalQ_analyticAt
      (source.germ.recovery source.parameter)).continuousAt.eventually_ne
        source.Q_recovery_ne
    simpa [base, parameterizedPolynomialEval] using h
  have hcoreRecoveryEventually : ∀ᶠ qa in nhds base,
      ∀ i : Fin (r + 2), source.germ.coreRoot qa.1 i ≠ qa.2 := by
    rw [Filter.eventually_all]
    intro i
    have hbaseNe : source.germ.coreRoot source.parameter i ≠
        source.germ.recovery source.parameter := by
      intro heq
      have hp := source.phaseP_pos i
      simp [scalarHopfPhaseWeightP, heq] at hp
    have hroot : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ source.germ.coreRoot qa.1 i) base := by
      change AnalyticAt ℝ
        ((fun q ↦ source.germ.coreRoot q i) ∘ Prod.fst) base
      exact (source.coreRoot_analyticAt i).comp_of_eq analyticAt_fst rfl
    have hdiff : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ source.germ.coreRoot qa.1 i - qa.2) base :=
      hroot.sub analyticAt_snd
    have hne := hdiff.continuousAt.eventually_ne
      (sub_ne_zero.mpr hbaseNe)
    filter_upwards [hne] with qa hqa
    exact sub_ne_zero.mp hqa
  filter_upwards [hfst.eventually source.parameterDomain_mem_nhds,
    hsnd.eventually source.recoveryDomain_mem_nhds,
    hfst.eventually
      (spectralParametricCoreRoot_zeroSlice_eventuallyEq source),
    hfst.eventually
      (spectralParametricExternalRoot_zeroSlice_eventuallyEq source),
    hPaEventually, hQaEventually, hcoreRecoveryEventually,
    hdetPEventually, hdetQEventually] with qa hq ha hcore hext hPa hQa
      hxa hdetPBounded hdetQBounded
  intro g
  have hdetP : (finiteMomentGram r (source.germ.coreRoot qa.1)
      (scalarHopfPhaseWeightP source.Q source.germ.coreRoot qa.1 qa.2)).det ≠
      0 := by
    rw [← spectralParametricBoundedKernelGramP_zero_of_coreRoot_eq
      source qa.1 qa.2 hcore]
    exact hdetPBounded
  have hdetQ : (finiteMomentGram r (source.germ.coreRoot qa.1)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot qa.1 qa.2)).det ≠
      0 := by
    rw [← spectralParametricBoundedKernelGramQ_zero_of_coreRoot_eq
      source qa.1 qa.2 hcore]
    exact hdetQBounded
  exact exists_spectralZeroSliceTangentRateWitness source qa.1 qa.2 g
    hq ha hcore hext hPa hQa hxa hdetP hdetQ

end

end ProofProject
