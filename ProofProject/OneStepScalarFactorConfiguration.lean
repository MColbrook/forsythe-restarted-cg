module

public import ProofProject.OneStepDegreeElevationFactorPartition
public import ProofProject.RestartFourFixedSheetReturn

@[expose] public section


/-!
# An iterable scalar factor configuration for degree elevation

This module gives the part of a scalar Hopf configuration which the
one-step root construction actually preserves without any further analytic
input: the two monic phase polynomials, the positive sheet constant, and a
labelled exhaustive list of the simple equality-sheet roots. The first
`r+2` labels are reserved for the `Delta` factor and the remaining `r-2`
labels for `H`.

This is not called a positive transverse Hopf configuration.
Phase-weight positivity, the analytic `q`-family, the two bounded external
nodes, kernel convergence, and Hopf persistence are not fields of this
structure and remain obligations.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

/-- The exact fixed-parameter scalar factor data retained by one degree-elevation step. Injectivity plus the displayed factorisation implies
that every equality root is real and simple. -/
structure ScalarEqualityFactorConfiguration (r : ℕ) where
  P : ℝ[X]
  Q : ℝ[X]
  C0 : ℝ
  root : Fin (2 * r) → ℝ
  P_monic : IsMonicOfDegree P r
  Q_monic : IsMonicOfDegree Q r
  C0_pos : 0 < C0
  root_injective : Function.Injective root
  factorization :
    P * Q - C C0 = ∏ i : Fin (2 * r), (X - C (root i))

/-! ## The certified restart-four seed -/

/-- Reorder the eight certified minus-sheet labels so that the six core
`Delta` roots occur first and the two removed `H` roots occur last. -/
def restartFourPartitionIndex : Fin 8 → Fin 8 :=
  ![0, 1, 3, 4, 6, 7, 2, 5]

theorem restartFourPartitionIndex_injective :
    Function.Injective restartFourPartitionIndex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [restartFourPartitionIndex] at hij ⊢

theorem restartFourPartitionIndex_bijective :
    Function.Bijective restartFourPartitionIndex :=
  ⟨restartFourPartitionIndex_injective,
    Finite.injective_iff_surjective.mp restartFourPartitionIndex_injective⟩

/-- The actual certified restart-four equality roots, in the `Delta`-then-`H`
order used by the general one-step configuration. -/
def restartFourPartitionedMinusRoot
    (d : RestartFourAlgebraicData) (q : ℝ) : Fin 8 → ℝ :=
  d.minusRoots q ∘ restartFourPartitionIndex

/-- Fixed-parameter restart-four scalar factor data from an ordered
minus-sheet factorisation. -/
def restartFourScalarEqualityFactorConfigurationAt
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) :
    ScalarEqualityFactorConfiguration 4 := by
  let originalRoot : Fin 8 → ℝ := d.minusRoots q
  let partitionedRoot : Fin 8 → ℝ := restartFourPartitionedMinusRoot d q
  have hprod :
      (∏ i : Fin 8, (X - C (partitionedRoot i))) =
        ∏ i : Fin 8, (X - C (originalRoot i)) := by
    simpa [partitionedRoot, originalRoot, restartFourPartitionedMinusRoot]
      using restartFourPartitionIndex_bijective.prod_comp
        (fun i : Fin 8 ↦ X - C (originalRoot i))
  exact
    { P := restartFourP
      Q := restartFourQ q
      C0 := restartFourC
      root := partitionedRoot
      P_monic := restartFourP_isMonicOfDegree
      Q_monic := restartFourQ_isMonicOfDegree q
      C0_pos := by norm_num [restartFourC]
      root_injective := hminus.1.injective.comp
        restartFourPartitionIndex_injective
      factorization := by
        rw [restartFourFminus] at hminus
        exact hminus.2.trans hprod.symm }

/-- Every specified restart-four Hopf certificate supplies the concrete scalar
factor seed from which the fixed-parameter successor can be iterated. -/
def restartFourScalarEqualityFactorConfiguration
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ScalarEqualityFactorConfiguration 4 := by
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, hall, hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  obtain ⟨hminus, _hplus, _hfactor, _halphaMem, _hcritical,
    _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
    _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
    _hderivLower, _hderivUpper⟩ := hall d.qStar hqStar
  exact restartFourScalarEqualityFactorConfigurationAt d d.qStar hminus

theorem ScalarEqualityFactorConfiguration.root_eq
    {r : ℕ} (data : ScalarEqualityFactorConfiguration r)
    (i : Fin (2 * r)) :
    data.P.eval (data.root i) * data.Q.eval (data.root i) = data.C0 := by
  have h := congrArg
    (fun p : ℝ[X] ↦ p.eval (data.root i)) data.factorization
  have hzero :
      (∏ j : Fin (2 * r), (X - C (data.root j))).eval
        (data.root i) = 0 := by
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  rw [hzero] at h
  simpa only [eval_sub, eval_mul, eval_C, sub_eq_zero] using h

theorem ScalarEqualityFactorConfiguration.root_simple
    {r : ℕ} (data : ScalarEqualityFactorConfiguration r)
    (i : Fin (2 * r)) :
    deriv (fun t ↦ data.P.eval t * data.Q.eval t) (data.root i) ≠ 0 := by
  let nodal := Lagrange.nodal Finset.univ data.root
  have hfactor : data.P * data.Q - C data.C0 = nodal := by
    simpa [nodal, Lagrange.nodal] using data.factorization
  have hnodalWeight :
      Lagrange.nodalWeight Finset.univ data.root i ≠ 0 :=
    Lagrange.nodalWeight_ne_zero data.root_injective.injOn
      (Finset.mem_univ i)
  have hnodalDerivative :
      nodal.derivative.eval (data.root i) ≠ 0 := by
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
      (s := Finset.univ) (v := data.root) (i := i) (Finset.mem_univ i)]
      at hnodalWeight
    intro hzero
    exact hnodalWeight (by simpa [nodal] using hzero)
  have hderivative := congrArg Polynomial.derivative hfactor
  have hpqDerivative :
      (data.P * data.Q).derivative = nodal.derivative := by
    simpa using hderivative
  have hfun :
      (fun t ↦ data.P.eval t * data.Q.eval t) =
        fun t ↦ (data.P * data.Q).eval t := by
    funext t
    simp
  rw [hfun, Polynomial.deriv, hpqDerivative]
  exact hnodalDerivative

/-- The `Delta` factor selected by the first `r+2` equality-root labels. -/
def ScalarEqualityFactorConfiguration.delta
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r) : ℝ[X] :=
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  ∏ i : Fin (r + 2),
    (X - C (data.root (Fin.cast split (Fin.castAdd (r - 2) i))))

/-- The complementary `H` factor selected by the last `r-2` labels. -/
def ScalarEqualityFactorConfiguration.H
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r) : ℝ[X] :=
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  ∏ i : Fin (r - 2),
    (X - C (data.root (Fin.cast split (Fin.natAdd (r + 2) i))))

/-- The `i`th core spectral root in the retained `Delta` block. -/
def ScalarEqualityFactorConfiguration.coreRoot
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (i : Fin (r + 2)) : ℝ :=
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  data.root (Fin.cast split (Fin.castAdd (r - 2) i))

/-- The linearization, `P` phase: the partner polynomial is `Q`. -/
def ScalarEqualityFactorConfiguration.phaseWeightP
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) : ℝ :=
  let xi := data.coreRoot hr i
  (xi - a) * data.Q.eval xi / (data.delta hr).derivative.eval xi

/-- The linearization, `Q` phase: the partner polynomial is `P`. -/
def ScalarEqualityFactorConfiguration.phaseWeightQ
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) : ℝ :=
  let xi := data.coreRoot hr i
  (xi - a) * data.P.eval xi / (data.delta hr).derivative.eval xi

/-- The fixed-parameter positive phase part of the linearization. Analytic parameter
dependence, external nodes, and Hopf data are intentionally not included. -/
structure PositiveScalarPhaseConfiguration (r : ℕ) where
  factor : ScalarEqualityFactorConfiguration r
  degree_ge_two : 2 ≤ r
  recovery : ℝ
  phaseP_pos : ∀ i, 0 < factor.phaseWeightP degree_ge_two recovery i
  phaseQ_pos : ∀ i, 0 < factor.phaseWeightQ degree_ge_two recovery i

theorem restartFourScalarEqualityFactorConfigurationAt_coreRoot
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) (i : Fin 6) :
    (restartFourScalarEqualityFactorConfigurationAt d q hminus).coreRoot
        (by omega) i = restartFourCoreRoot d q i := by
  fin_cases i <;>
    simp [ScalarEqualityFactorConfiguration.coreRoot,
      restartFourScalarEqualityFactorConfigurationAt,
      restartFourPartitionedMinusRoot, restartFourPartitionIndex,
      restartFourCoreRoot, restartFourCoreIndex]

theorem restartFourScalarEqualityFactorConfigurationAt_delta
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) :
    (restartFourScalarEqualityFactorConfigurationAt d q hminus).delta
        (by omega) = restartFourDelta d q := by
  apply Polynomial.funext
  intro t
  simp only [ScalarEqualityFactorConfiguration.delta, restartFourDelta,
    eval_prod, eval_sub, eval_X, eval_C]
  apply Finset.prod_congr rfl
  intro i _
  have hi := restartFourScalarEqualityFactorConfigurationAt_coreRoot
    d q hminus i
  simpa [ScalarEqualityFactorConfiguration.coreRoot] using
    congrArg (fun x : ℝ ↦ t - x) hi

theorem restartFourScalarEqualityFactorConfigurationAt_phaseWeightP
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) (i : Fin 6) :
    (restartFourScalarEqualityFactorConfigurationAt d q hminus).phaseWeightP
        (by omega) a i = restartFourWeightP d q a i := by
  simp only [ScalarEqualityFactorConfiguration.phaseWeightP,
    restartFourWeightP]
  rw [restartFourScalarEqualityFactorConfigurationAt_coreRoot,
    restartFourScalarEqualityFactorConfigurationAt_delta]
  rfl

theorem restartFourScalarEqualityFactorConfigurationAt_phaseWeightQ
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) (i : Fin 6) :
    (restartFourScalarEqualityFactorConfigurationAt d q hminus).phaseWeightQ
        (by omega) a i = restartFourWeightQ d q a i := by
  simp only [ScalarEqualityFactorConfiguration.phaseWeightQ,
    restartFourWeightQ]
  rw [restartFourScalarEqualityFactorConfigurationAt_coreRoot,
    restartFourScalarEqualityFactorConfigurationAt_delta]
  rfl

/-- The certified positive phase data at the actual restart-four Hopf
parameter. -/
def restartFourPositiveScalarPhaseConfiguration
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    PositiveScalarPhaseConfiguration 4 := by
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, hall, hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  obtain ⟨hminus, _hplus, _hfactor, _halphaMem, _hcritical,
    _hcriticalUnique, _hdenom, hweights, _hsumP, _hsumQ,
    _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
    _hderivLower, _hderivUpper⟩ := hall d.qStar hqStar
  let factor := restartFourScalarEqualityFactorConfigurationAt
    d d.qStar hminus
  exact
    { factor := factor
      degree_ge_two := by omega
      recovery := d.alpha d.qStar
      phaseP_pos := by
        intro i
        rw [show factor.phaseWeightP (by omega) (d.alpha d.qStar) i =
            restartFourWeightP d d.qStar (d.alpha d.qStar) i by
          exact restartFourScalarEqualityFactorConfigurationAt_phaseWeightP
            d d.qStar (d.alpha d.qStar) hminus i]
        exact (by positivity : 0 < (1 / (2 : ℝ) ^ 19)).trans
          (hweights i).1
      phaseQ_pos := by
        intro i
        rw [show factor.phaseWeightQ (by omega) (d.alpha d.qStar) i =
            restartFourWeightQ d d.qStar (d.alpha d.qStar) i by
          exact restartFourScalarEqualityFactorConfigurationAt_phaseWeightQ
            d d.qStar (d.alpha d.qStar) hminus i]
        exact (by positivity : 0 < (1 / (2 : ℝ) ^ 19)).trans
          (hweights i).2.1 }

theorem ScalarEqualityFactorConfiguration.delta_isMonicOfDegree
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r) :
    IsMonicOfDegree (data.delta hr) (r + 2) := by
  unfold ScalarEqualityFactorConfiguration.delta
  exact isMonicOfDegree_finprod_X_sub_C _ _

theorem ScalarEqualityFactorConfiguration.H_isMonicOfDegree
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r) :
    IsMonicOfDegree (data.H hr) (r - 2) := by
  unfold ScalarEqualityFactorConfiguration.H
  exact isMonicOfDegree_finprod_X_sub_C _ _

theorem ScalarEqualityFactorConfiguration.coreRoot_injective
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r) :
    Function.Injective (data.coreRoot hr) := by
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  have hindex : Function.Injective
      (fun i : Fin (r + 2) ↦
        Fin.cast split (Fin.castAdd (r - 2) i)) := by
    intro i j hij
    apply Fin.ext
    have hval := congrArg (fun k : Fin (2 * r) ↦ k.val) hij
    simpa using hval
  exact data.root_injective.comp hindex

theorem ScalarEqualityFactorConfiguration.delta_eq_nodal
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r) :
    data.delta hr = Lagrange.nodal Finset.univ (data.coreRoot hr) := by
  simp only [ScalarEqualityFactorConfiguration.delta,
    ScalarEqualityFactorConfiguration.coreRoot, Lagrange.nodal]

/-- Exact linearization for the `P` phase. -/
theorem ScalarEqualityFactorConfiguration.phaseWeightP_sum_eq_one
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) :
    ∑ i : Fin (r + 2), data.phaseWeightP hr a i = 1 := by
  have hnumerator : IsMonicOfDegree ((X - C a) * data.Q) (r + 1) := by
    simpa [Nat.add_comm] using
      (isMonicOfDegree_X_sub_one a).mul data.Q_monic
  have hsum := sum_eval_div_nodal_derivative_eq_one
    (data.coreRoot hr) (data.coreRoot_injective hr)
      hnumerator.monic hnumerator.natDegree_eq
  rw [← data.delta_eq_nodal hr] at hsum
  simpa [ScalarEqualityFactorConfiguration.phaseWeightP, eval_mul,
    eval_sub, eval_X, eval_C] using hsum

/-- Exact linearization for the `Q` phase. -/
theorem ScalarEqualityFactorConfiguration.phaseWeightQ_sum_eq_one
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) :
    ∑ i : Fin (r + 2), data.phaseWeightQ hr a i = 1 := by
  have hnumerator : IsMonicOfDegree ((X - C a) * data.P) (r + 1) := by
    simpa [Nat.add_comm] using
      (isMonicOfDegree_X_sub_one a).mul data.P_monic
  have hsum := sum_eval_div_nodal_derivative_eq_one
    (data.coreRoot hr) (data.coreRoot_injective hr)
      hnumerator.monic hnumerator.natDegree_eq
  rw [← data.delta_eq_nodal hr] at hsum
  simpa [ScalarEqualityFactorConfiguration.phaseWeightQ, eval_mul,
    eval_sub, eval_X, eval_C] using hsum

theorem ScalarEqualityFactorConfiguration.coreRoot_product_eq_C0
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (i : Fin (r + 2)) :
    data.P.eval (data.coreRoot hr i) *
        data.Q.eval (data.coreRoot hr i) = data.C0 := by
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  exact data.root_eq (Fin.cast split (Fin.castAdd (r - 2) i))

/-- The displayed `P` is orthogonal for the `P`-phase weights. -/
theorem ScalarEqualityFactorConfiguration.phaseWeightP_orthogonal
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) (j : Fin r) :
    ∑ i : Fin (r + 2),
      data.phaseWeightP hr a i * data.P.eval (data.coreRoot hr i) *
        data.coreRoot hr i ^ (j : ℕ) = 0 := by
  let R : ℝ[X] := (X - C a) * X ^ (j : ℕ)
  have hRdegree : R.natDegree < r + 1 := by
    calc
      R.natDegree ≤
          (X - C a : ℝ[X]).natDegree +
            (X ^ (j : ℕ) : ℝ[X]).natDegree := by
              dsimp only [R]
              exact Polynomial.natDegree_mul_le
      _ = 1 + (j : ℕ) := by
        rw [natDegree_X_sub_C, natDegree_X_pow]
      _ < r + 1 := by omega
  have hlag := sum_eval_div_nodal_derivative_eq_zero
    (data.coreRoot hr) (data.coreRoot_injective hr) hRdegree
  rw [← data.delta_eq_nodal hr] at hlag
  have hlag' :
      ∑ i : Fin (r + 2),
        (data.coreRoot hr i - a) * data.coreRoot hr i ^ (j : ℕ) /
          (data.delta hr).derivative.eval (data.coreRoot hr i) = 0 := by
    simpa [R, eval_mul, eval_sub, eval_X, eval_C, eval_pow] using hlag
  calc
    (∑ i : Fin (r + 2),
      data.phaseWeightP hr a i * data.P.eval (data.coreRoot hr i) *
        data.coreRoot hr i ^ (j : ℕ)) =
        data.C0 * ∑ i : Fin (r + 2),
          (data.coreRoot hr i - a) * data.coreRoot hr i ^ (j : ℕ) /
            (data.delta hr).derivative.eval (data.coreRoot hr i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ScalarEqualityFactorConfiguration.phaseWeightP, div_eq_mul_inv,
        ← data.coreRoot_product_eq_C0 hr i]
      ring
    _ = 0 := by rw [hlag', mul_zero]

/-- The displayed `Q` is orthogonal for the `Q`-phase weights. -/
theorem ScalarEqualityFactorConfiguration.phaseWeightQ_orthogonal
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) (j : Fin r) :
    ∑ i : Fin (r + 2),
      data.phaseWeightQ hr a i * data.Q.eval (data.coreRoot hr i) *
        data.coreRoot hr i ^ (j : ℕ) = 0 := by
  let R : ℝ[X] := (X - C a) * X ^ (j : ℕ)
  have hRdegree : R.natDegree < r + 1 := by
    calc
      R.natDegree ≤
          (X - C a : ℝ[X]).natDegree +
            (X ^ (j : ℕ) : ℝ[X]).natDegree := by
              dsimp only [R]
              exact Polynomial.natDegree_mul_le
      _ = 1 + (j : ℕ) := by
        rw [natDegree_X_sub_C, natDegree_X_pow]
      _ < r + 1 := by omega
  have hlag := sum_eval_div_nodal_derivative_eq_zero
    (data.coreRoot hr) (data.coreRoot_injective hr) hRdegree
  rw [← data.delta_eq_nodal hr] at hlag
  have hlag' :
      ∑ i : Fin (r + 2),
        (data.coreRoot hr i - a) * data.coreRoot hr i ^ (j : ℕ) /
          (data.delta hr).derivative.eval (data.coreRoot hr i) = 0 := by
    simpa [R, eval_mul, eval_sub, eval_X, eval_C, eval_pow] using hlag
  calc
    (∑ i : Fin (r + 2),
      data.phaseWeightQ hr a i * data.Q.eval (data.coreRoot hr i) *
        data.coreRoot hr i ^ (j : ℕ)) =
        data.C0 * ∑ i : Fin (r + 2),
          (data.coreRoot hr i - a) * data.coreRoot hr i ^ (j : ℕ) /
            (data.delta hr).derivative.eval (data.coreRoot hr i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ScalarEqualityFactorConfiguration.phaseWeightQ, div_eq_mul_inv,
        ← data.coreRoot_product_eq_C0 hr i]
      ring
    _ = 0 := by rw [hlag', mul_zero]

theorem PositiveScalarPhaseConfiguration.phaseP_momentGram_det_ne_zero
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r) :
    (finiteMomentGram r (data.factor.coreRoot data.degree_ge_two)
      (data.factor.phaseWeightP data.degree_ge_two data.recovery)).det ≠ 0 := by
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem
    (data.factor.coreRoot data.degree_ge_two)
    (data.factor.phaseWeightP data.degree_ge_two data.recovery)
    (Fin.castAdd 2)
  · exact (data.factor.coreRoot_injective data.degree_ge_two).comp
      (Fin.castAdd_injective r 2)
  · exact fun i ↦ (data.phaseP_pos i).le
  · exact fun j ↦ data.phaseP_pos _

theorem PositiveScalarPhaseConfiguration.phaseQ_momentGram_det_ne_zero
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r) :
    (finiteMomentGram r (data.factor.coreRoot data.degree_ge_two)
      (data.factor.phaseWeightQ data.degree_ge_two data.recovery)).det ≠ 0 := by
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem
    (data.factor.coreRoot data.degree_ge_two)
    (data.factor.phaseWeightQ data.degree_ge_two data.recovery)
    (Fin.castAdd 2)
  · exact (data.factor.coreRoot_injective data.degree_ge_two).comp
      (Fin.castAdd_injective r 2)
  · exact fun i ↦ (data.phaseQ_pos i).le
  · exact fun j ↦ data.phaseQ_pos _

/-- Recognition half of linearization for the `P` phase. -/
theorem PositiveScalarPhaseConfiguration.P_eq_canonicalMonicPolynomial
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r) :
    data.factor.P = canonicalMonicPolynomial r
      (data.factor.coreRoot data.degree_ge_two)
      (data.factor.phaseWeightP data.degree_ge_two data.recovery) := by
  apply eq_canonicalMonicPolynomial_of_monic_orthogonal
    (lt_of_lt_of_le (by norm_num) data.degree_ge_two)
    data.phaseP_momentGram_det_ne_zero data.factor.P_monic
  exact data.factor.phaseWeightP_orthogonal
    data.degree_ge_two data.recovery

/-- Recognition half of linearization for the `Q` phase. -/
theorem PositiveScalarPhaseConfiguration.Q_eq_canonicalMonicPolynomial
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r) :
    data.factor.Q = canonicalMonicPolynomial r
      (data.factor.coreRoot data.degree_ge_two)
      (data.factor.phaseWeightQ data.degree_ge_two data.recovery) := by
  apply eq_canonicalMonicPolynomial_of_monic_orthogonal
    (lt_of_lt_of_le (by norm_num) data.degree_ge_two)
    data.phaseQ_momentGram_det_ne_zero data.factor.Q_monic
  exact data.factor.phaseWeightQ_orthogonal
    data.degree_ge_two data.recovery

theorem ScalarEqualityFactorConfiguration.factor_eq_delta_mul_H
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r) :
    data.P * data.Q - C data.C0 = data.delta hr * data.H hr := by
  rw [data.factorization]
  unfold ScalarEqualityFactorConfiguration.delta
    ScalarEqualityFactorConfiguration.H
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  let g : Fin (2 * r) → ℝ[X] := fun i ↦ X - C (data.root i)
  rw [← Fin.prod_congr' g split]
  simpa [g] using Fin.prod_univ_add
    (fun i : Fin ((r + 2) + (r - 2)) ↦ g (Fin.cast split i))

/-! ## The partition-preserving successor root order -/

/-- Reorder the one-step equality roots in the configuration order required
for another elevation: continued old `Delta` roots followed by the new right
root, then continued old `H` roots followed by the new left root. -/
def oneStepFactorPartitionedMinusSheetRoots
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 : ℝ) (root : Fin (2 * r) → ℝ)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (epsilon : ℝ) : Fin (2 * (r + 1)) → ℝ :=
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  let old : Fin (2 * r) → ℝ := oneStepNormalizedElevationOldRootFamily
    P Q C0 1 root hsimple epsilon
  let coreSnoc : Fin ((r + 2) + 1) → ℝ := Fin.snoc
    (fun i : Fin (r + 2) ↦
      old (Fin.cast split (Fin.castAdd (r - 2) i)))
    (oneStepRightNewRoot hr hP hQ C0 1 epsilon)
  let hiddenSnoc : Fin ((r - 2) + 1) → ℝ := Fin.snoc
    (fun i : Fin (r - 2) ↦
      old (Fin.cast split (Fin.natAdd (r + 2) i)))
    (oneStepLeftNewRoot hr hP hQ C0 1 epsilon)
  let core : Fin (r + 3) → ℝ := fun i ↦
    coreSnoc (Fin.cast (by omega) i)
  let hidden : Fin (r - 1) → ℝ := fun i ↦
    hiddenSnoc (Fin.cast (by omega) i)
  fun i ↦ Fin.append core hidden (Fin.cast (by omega) i)

/-- The partition-preserving successor list is pairwise distinct on the same
small positive inverse-distance collar as the raw old/left/right list. -/
theorem oneStepFactorPartitionedMinusSheetRoots_eventually_injective
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    {C0 : ℝ} (hC0 : 0 < C0) {root : Fin (2 * r) → ℝ}
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (hrootInjective : Function.Injective root) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      Function.Injective
        (oneStepFactorPartitionedMinusSheetRoots
          hr hP hQ C0 root hsimple epsilon) := by
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have holdInjective :=
    (oneStepNormalizedElevationOldRootFamily_eventually_injective
      (P := P) (Q := Q) (C0 := C0) (sheet := 1) (root := root)
      hsimple hrootInjective).filter_mono hwithin
  filter_upwards [
      holdInjective,
      oneStepOldRootFamily_eventually_lt_leftNewRoot
        hr hP hQ C0 1 root hsimple,
      oneStepMinusNewRoots_eventually_straddle_phase_roots
        hr hP hQ hC0] with epsilon holdInjective holdLeft hstraddle
  rcases hstraddle with ⟨hleftR, hRoneRight⟩
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  let old : Fin (2 * r) → ℝ := oneStepNormalizedElevationOldRootFamily
    P Q C0 1 root hsimple epsilon
  let left : ℝ := oneStepLeftNewRoot hr hP hQ C0 1 epsilon
  let right : ℝ := oneStepRightNewRoot hr hP hQ C0 1 epsilon
  have hleftRight : left < right := by
    exact hleftR.trans (lt_add_one epsilon⁻¹) |>.trans hRoneRight
  let oldCore : Fin (r + 2) → ℝ := fun i ↦
    old (Fin.cast split (Fin.castAdd (r - 2) i))
  let oldHidden : Fin (r - 2) → ℝ := fun i ↦
    old (Fin.cast split (Fin.natAdd (r + 2) i))
  have hcoreIndexInjective : Function.Injective
      (fun i : Fin (r + 2) ↦
        Fin.cast split (Fin.castAdd (r - 2) i)) := by
    intro i j hij
    apply Fin.ext
    have hval := congrArg (fun k : Fin (2 * r) ↦ k.val) hij
    simpa using hval
  have hhiddenIndexInjective : Function.Injective
      (fun i : Fin (r - 2) ↦
        Fin.cast split (Fin.natAdd (r + 2) i)) := by
    intro i j hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simp only [Fin.val_cast, Fin.val_natAdd] at hval
    omega
  have hcoreInjective : Function.Injective oldCore :=
    holdInjective.comp hcoreIndexInjective
  have hhiddenInjective : Function.Injective oldHidden :=
    holdInjective.comp hhiddenIndexInjective
  have hcoreLtLeft : ∀ i, oldCore i < left := fun i ↦ holdLeft _
  have hhiddenLtLeft : ∀ i, oldHidden i < left := fun i ↦ holdLeft _
  let coreSnoc : Fin ((r + 2) + 1) → ℝ := Fin.snoc oldCore right
  let hiddenSnoc : Fin ((r - 2) + 1) → ℝ := Fin.snoc oldHidden left
  have hcoreSnocInjective : Function.Injective coreSnoc := by
    apply Fin.snoc_injective_of_injective hcoreInjective
    rintro ⟨i, hi⟩
    exact (ne_of_lt ((hcoreLtLeft i).trans hleftRight)) hi
  have hhiddenSnocInjective : Function.Injective hiddenSnoc := by
    apply Fin.snoc_injective_of_injective hhiddenInjective
    rintro ⟨i, hi⟩
    exact (ne_of_lt (hhiddenLtLeft i)) hi
  have hcross : ∀ i j, coreSnoc i ≠ hiddenSnoc j := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
        induction j using Fin.lastCases with
        | last =>
            simpa [coreSnoc, hiddenSnoc] using ne_of_gt hleftRight
        | cast j =>
            simpa [coreSnoc, hiddenSnoc] using
              ne_of_gt ((hhiddenLtLeft j).trans hleftRight)
    | cast i =>
        induction j using Fin.lastCases with
        | last =>
            simpa [coreSnoc, hiddenSnoc] using ne_of_lt (hcoreLtLeft i)
        | cast j =>
            intro hij
            have holdEq : oldCore i = oldHidden j := by
              simpa [coreSnoc, hiddenSnoc] using hij
            have hindex := holdInjective holdEq
            have hval := congrArg Fin.val hindex
            simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hval
            omega
  let core : Fin (r + 3) → ℝ := fun i ↦
    coreSnoc (Fin.cast (by omega) i)
  let hidden : Fin (r - 1) → ℝ := fun i ↦
    hiddenSnoc (Fin.cast (by omega) i)
  have hcoreInjective' : Function.Injective core :=
    hcoreSnocInjective.comp (Fin.cast_injective (by omega))
  have hhiddenInjective' : Function.Injective hidden :=
    hhiddenSnocInjective.comp (Fin.cast_injective (by omega))
  have hcross' : ∀ i j, core i ≠ hidden j := fun i j ↦ hcross _ _
  have happend : Function.Injective (Fin.append core hidden) :=
    Fin.append_injective_iff.mpr
      ⟨hcoreInjective', hhiddenInjective', hcross'⟩
  unfold oneStepFactorPartitionedMinusSheetRoots
  dsimp only
  exact happend.comp
    (Fin.cast_injective (by omega : 2 * (r + 1) = (r + 3) + (r - 1)))

/-- The product over the partition-preserving successor labels is exactly
the `Delta_R * H_R` product. -/
theorem oneStepFactorPartitionedMinusSheetRoots_product
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 : ℝ) (root : Fin (2 * r) → ℝ)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (epsilon : ℝ) :
    (∏ i : Fin (2 * (r + 1)),
        (X - C (oneStepFactorPartitionedMinusSheetRoots
          hr hP hQ C0 root hsimple epsilon i))) =
      oneStepElevatedDeltaFactor hr hP hQ C0 root hsimple epsilon *
        oneStepElevatedHFactor hr hP hQ C0 root hsimple epsilon := by
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  let old : Fin (2 * r) → ℝ := oneStepNormalizedElevationOldRootFamily
    P Q C0 1 root hsimple epsilon
  let oldCore : Fin (r + 2) → ℝ := fun i ↦
    old (Fin.cast split (Fin.castAdd (r - 2) i))
  let oldHidden : Fin (r - 2) → ℝ := fun i ↦
    old (Fin.cast split (Fin.natAdd (r + 2) i))
  let right : ℝ := oneStepRightNewRoot hr hP hQ C0 1 epsilon
  let left : ℝ := oneStepLeftNewRoot hr hP hQ C0 1 epsilon
  let coreSnoc : Fin ((r + 2) + 1) → ℝ := Fin.snoc oldCore right
  let hiddenSnoc : Fin ((r - 2) + 1) → ℝ := Fin.snoc oldHidden left
  let coreEq : r + 3 = (r + 2) + 1 := by omega
  let hiddenEq : r - 1 = (r - 2) + 1 := by omega
  let core : Fin (r + 3) → ℝ := fun i ↦ coreSnoc (Fin.cast coreEq i)
  let hidden : Fin (r - 1) → ℝ := fun i ↦
    hiddenSnoc (Fin.cast hiddenEq i)
  let totalEq : 2 * (r + 1) = (r + 3) + (r - 1) := by omega
  let factor : Fin ((r + 3) + (r - 1)) → ℝ[X] := fun i ↦
    X - C (Fin.append core hidden i)
  rw [show (∏ i : Fin (2 * (r + 1)),
      (X - C (oneStepFactorPartitionedMinusSheetRoots
        hr hP hQ C0 root hsimple epsilon i))) =
      ∏ i : Fin ((r + 3) + (r - 1)), factor i by
    unfold oneStepFactorPartitionedMinusSheetRoots
    exact Fin.prod_congr' factor totalEq]
  rw [Fin.prod_univ_add]
  have hcore :
      (∏ i : Fin (r + 3), factor (Fin.castAdd (r - 1) i)) =
        (∏ i : Fin (r + 2), (X - C (oldCore i))) * (X - C right) := by
    simp only [factor, Fin.append_left]
    change (∏ i : Fin (r + 3), (X - C (core i))) = _
    rw [show (∏ i : Fin (r + 3), (X - C (core i))) =
        ∏ i : Fin ((r + 2) + 1), (X - C (coreSnoc i)) by
      exact Fin.prod_congr'
        (fun i : Fin ((r + 2) + 1) ↦ X - C (coreSnoc i)) coreEq]
    have hmap : (fun i : Fin ((r + 2) + 1) ↦ X - C (coreSnoc i)) =
        Fin.snoc (fun i : Fin (r + 2) ↦ X - C (oldCore i))
          (X - C right) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [coreSnoc]
      | cast i => simp [coreSnoc]
    rw [hmap, Fin.prod_snoc]
  have hhidden :
      (∏ i : Fin (r - 1), factor (Fin.natAdd (r + 3) i)) =
        (∏ i : Fin (r - 2), (X - C (oldHidden i))) * (X - C left) := by
    simp only [factor, Fin.append_right]
    change (∏ i : Fin (r - 1), (X - C (hidden i))) = _
    rw [show (∏ i : Fin (r - 1), (X - C (hidden i))) =
        ∏ i : Fin ((r - 2) + 1), (X - C (hiddenSnoc i)) by
      exact Fin.prod_congr'
        (fun i : Fin ((r - 2) + 1) ↦ X - C (hiddenSnoc i)) hiddenEq]
    have hmap : (fun i : Fin ((r - 2) + 1) ↦ X - C (hiddenSnoc i)) =
        Fin.snoc (fun i : Fin (r - 2) ↦ X - C (oldHidden i))
          (X - C left) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [hiddenSnoc]
      | cast i => simp [hiddenSnoc]
    rw [hmap, Fin.prod_snoc]
  rw [hcore, hhidden]
  rfl

/-- The explicit successor associated to a selected positive inverse
distance.  Its labels retain the `Delta`-then-`H` partition required by the
next elevation step. -/
def ScalarEqualityFactorConfiguration.elevated
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (epsilon : ℝ)
    (hrootInjective : Function.Injective
      (oneStepFactorPartitionedMinusSheetRoots
        hr data.P_monic data.Q_monic data.C0
        data.root data.root_simple epsilon))
    (hfactorization :
      oneStepElevatedP epsilon⁻¹ data.P *
          oneStepElevatedQ epsilon⁻¹ data.Q -
          C (oneStepElevatedC epsilon⁻¹ data.C0) =
        ∏ i : Fin (2 * r + 2),
          (X - C (oneStepFactorPartitionedMinusSheetRoots
            hr data.P_monic data.Q_monic data.C0 data.root
              data.root_simple epsilon (Fin.cast (by omega) i))))
    (hepsilon : 0 < epsilon) :
    ScalarEqualityFactorConfiguration (r + 1) where
  P := oneStepElevatedP epsilon⁻¹ data.P
  Q := oneStepElevatedQ epsilon⁻¹ data.Q
  C0 := oneStepElevatedC epsilon⁻¹ data.C0
  root := oneStepFactorPartitionedMinusSheetRoots
    hr data.P_monic data.Q_monic data.C0 data.root data.root_simple epsilon
  P_monic := oneStepElevatedP_isMonicOfDegree data.P_monic _
  Q_monic := oneStepElevatedQ_isMonicOfDegree data.Q_monic _
  C0_pos := by
    unfold oneStepElevatedC
    have hR : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon
    exact mul_pos (mul_pos hR (by linarith)) data.C0_pos
  root_injective := hrootInjective
  factorization := by
    let roots := oneStepFactorPartitionedMinusSheetRoots
      hr data.P_monic data.Q_monic data.C0 data.root data.root_simple epsilon
    let degreeEq : 2 * r + 2 = 2 * (r + 1) := by omega
    change oneStepElevatedP epsilon⁻¹ data.P *
          oneStepElevatedQ epsilon⁻¹ data.Q -
          C (oneStepElevatedC epsilon⁻¹ data.C0) =
        ∏ i : Fin (2 * (r + 1)), (X - C (roots i))
    rw [← Fin.prod_congr'
      (fun i : Fin (2 * (r + 1)) ↦ X - C (roots i)) degreeEq]
    simpa [roots] using hfactorization

/-- Every scalar equality-factor configuration of degree at least two has a
one-step successor. The inverse distance is selected from the
single common punctured neighbourhood on which injectivity and the exact
full factorisation both hold. -/
theorem ScalarEqualityFactorConfiguration.exists_elevated
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r) :
    Nonempty (ScalarEqualityFactorConfiguration (r + 1)) := by
  have hinjective :=
    oneStepFactorPartitionedMinusSheetRoots_eventually_injective
    hr data.P_monic data.Q_monic data.C0_pos data.root_simple
      data.root_injective
  have hfactorIdentity := oneStepElevated_factorIdentity_eventually
      hr data.P_monic data.Q_monic data.C0_pos data.root_eq
        data.root_simple data.root_injective
  have hfactorization : ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      oneStepElevatedP epsilon⁻¹ data.P *
            oneStepElevatedQ epsilon⁻¹ data.Q -
            C (oneStepElevatedC epsilon⁻¹ data.C0) =
          ∏ i : Fin (2 * r + 2),
            (X - C (oneStepFactorPartitionedMinusSheetRoots
              hr data.P_monic data.Q_monic data.C0 data.root
                data.root_simple epsilon (Fin.cast (by omega) i))) := by
    filter_upwards [hfactorIdentity] with epsilon hfactorIdentity
    have hproduct := oneStepFactorPartitionedMinusSheetRoots_product
      hr data.P_monic data.Q_monic data.C0 data.root data.root_simple epsilon
    exact hfactorIdentity.trans (by
      rw [← hproduct]
      exact (Fin.prod_congr'
        (fun i : Fin (2 * (r + 1)) ↦
          X - C (oneStepFactorPartitionedMinusSheetRoots
            hr data.P_monic data.Q_monic data.C0 data.root
              data.root_simple epsilon i)) (by omega)).symm)
  have hboth : ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      Function.Injective
          (oneStepFactorPartitionedMinusSheetRoots
            hr data.P_monic data.Q_monic data.C0 data.root
              data.root_simple epsilon) ∧
        oneStepElevatedP epsilon⁻¹ data.P *
              oneStepElevatedQ epsilon⁻¹ data.Q -
              C (oneStepElevatedC epsilon⁻¹ data.C0) =
            ∏ i : Fin (2 * r + 2),
              (X - C (oneStepFactorPartitionedMinusSheetRoots
                hr data.P_monic data.Q_monic data.C0 data.root
                  data.root_simple epsilon (Fin.cast (by omega) i))) ∧
        0 < epsilon := by
    filter_upwards [hinjective, hfactorization, self_mem_nhdsWithin] with
      epsilon hinjective hfactorization hepsilon
    exact ⟨hinjective, hfactorization, hepsilon⟩
  rcases hboth.exists with ⟨epsilon, hinjective, hfactorization, hepsilon⟩
  exact ⟨data.elevated hr epsilon hinjective hfactorization hepsilon⟩

/-- The concrete scalar-factor family supplies the exact one-step
configuration persistence interface consumed by the all-degree induction. -/
def scalarEqualityFactorConfiguration_oneStepElevation :
    ForsytheConfigurationOneStepElevation
      ScalarEqualityFactorConfiguration := by
  intro r hr data
  exact Classical.choice (data.exists_elevated (by omega))

/-- The certified restart-four seed and the concrete constructor give
scalar equality-factor configurations at every restart length at least four.
This theorem intentionally stops before phase positivity and Hopf
persistence. -/
theorem nonempty_scalarEqualityFactorConfiguration_all_ge_four
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ s : ℕ, 4 ≤ s → Nonempty (ScalarEqualityFactorConfiguration s) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ⟨restartFourScalarEqualityFactorConfiguration d hd⟩
  | succ r hr ih =>
      rcases ih with ⟨data⟩
      exact data.exists_elevated (by omega)

/-- Existential form starting from the public restart-four certificate
predicate. -/
theorem nonempty_scalarEqualityFactorConfiguration_all_ge_four_of_certificate
    (hcertificate : RestartFourAlgebraicHopfCertificate) :
    ∀ s : ℕ, 4 ≤ s → Nonempty (ScalarEqualityFactorConfiguration s) := by
  rcases hcertificate with ⟨d, hd⟩
  exact nonempty_scalarEqualityFactorConfiguration_all_ge_four d hd

end

end ProofProject
