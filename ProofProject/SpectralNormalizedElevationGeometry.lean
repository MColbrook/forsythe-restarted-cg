module

public import ProofProject.SpectralElevatedTangentJointAnalyticity
public import ProofProject.OneStepParametricNewRoots

@[expose] public section


/-!
# The pole-free elevation geometry

This module keeps the inverse distant-node scale `epsilon` as a analytic parameter. It constructs the bounded continuations of the old
equality and external roots, the scaled displacement of the new right core
root, and the normalized `P`, `Q`, and `Delta` evaluations of the Hopf crossing.

The resulting functions are analytic through `epsilon = 0` and restrict
there to the unelevated source data. Thus the only remaining singular part
of the limit is the new high-degree reproducing-kernel direction (and
the tangent column built from it), rather than any root or polynomial
geometry.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 1000000

/-! ## Analytic coefficient and homogenized families -/

theorem SpectralElevatableHopfConfiguration.P_coeff_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (j : ℕ) :
    AnalyticAt ℝ (fun q ↦ (source.P q).coeff j) source.parameter := by
  apply polynomial_coeff_analyticAt_of_fixed_degree_evaluation r j
  · intro t
    have hcurve : AnalyticAt ℝ (fun q : ℝ ↦ (q, t)) source.parameter :=
      analyticAt_id.prod analyticAt_const
    change AnalyticAt ℝ
      (parameterizedPolynomialEval source.P ∘ fun q : ℝ ↦ (q, t))
        source.parameter
    exact (source.evalP_analyticAt t).comp
      (f := fun q : ℝ ↦ (q, t)) hcurve
  · filter_upwards [source.parameterDomain_mem_nhds] with q hq
    exact (source.P_monic_on q hq).natDegree_eq.le

theorem SpectralElevatableHopfConfiguration.Q_coeff_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (j : ℕ) :
    AnalyticAt ℝ (fun q ↦ (source.Q q).coeff j) source.parameter := by
  apply polynomial_coeff_analyticAt_of_fixed_degree_evaluation r j
  · intro t
    have hcurve : AnalyticAt ℝ (fun q : ℝ ↦ (q, t)) source.parameter :=
      analyticAt_id.prod analyticAt_const
    change AnalyticAt ℝ
      (parameterizedPolynomialEval source.Q ∘ fun q : ℝ ↦ (q, t))
        source.parameter
    exact (source.evalQ_analyticAt t).comp
      (f := fun q : ℝ ↦ (q, t)) hcurve
  · filter_upwards [source.parameterDomain_mem_nhds] with q hq
    exact (source.Q_monic_on q hq).natDegree_eq.le

/-- Joint coefficientwise homogenization of the incoming phase family.
It represents `epsilon^r P_q(epsilon⁻¹+z)` away from zero. -/
def spectralParametricHomogenizedEvalP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qez : (ℝ × ℝ) × ℝ) : ℝ :=
  oneStepHomogenizedEval r (source.P qez.1.1) (qez.1.2, qez.2)

/-- Joint coefficientwise homogenization of the partner phase family. -/
def spectralParametricHomogenizedEvalQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qez : (ℝ × ℝ) × ℝ) : ℝ :=
  oneStepHomogenizedEval r (source.Q qez.1.1) (qez.1.2, qez.2)

theorem spectralParametricHomogenizedEvalP_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (z : ℝ) :
    AnalyticAt ℝ (spectralParametricHomogenizedEvalP source)
      ((source.parameter, 0), z) := by
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, 0), z)
  have hqe : AnalyticAt ℝ (fun qez : (ℝ × ℝ) × ℝ ↦ qez.1) base :=
    analyticAt_fst
  have hq : AnalyticAt ℝ (fun qez : (ℝ × ℝ) × ℝ ↦ qez.1.1) base :=
    analyticAt_fst.comp hqe
  have hepsilon : AnalyticAt ℝ
      (fun qez : (ℝ × ℝ) × ℝ ↦ qez.1.2) base :=
    analyticAt_snd.comp hqe
  have hz : AnalyticAt ℝ (fun qez : (ℝ × ℝ) × ℝ ↦ qez.2) base :=
    analyticAt_snd
  unfold spectralParametricHomogenizedEvalP oneStepHomogenizedEval
  apply Finset.univ.analyticAt_fun_sum
  intro k _hk
  have hcoeff : AnalyticAt ℝ
      (fun qez : (ℝ × ℝ) × ℝ ↦
        (source.P qez.1.1).coeff (k : ℕ)) base := by
    change AnalyticAt ℝ
      ((fun q ↦ (source.P q).coeff (k : ℕ)) ∘
        fun qez : (ℝ × ℝ) × ℝ ↦ qez.1.1) base
    exact (source.P_coeff_analyticAt (k : ℕ)).comp
      (f := fun qez : (ℝ × ℝ) × ℝ ↦ qez.1.1) hq
  exact ((hcoeff.mul (hepsilon.pow _)).mul
    ((analyticAt_const.add (hepsilon.mul hz)).pow _))

theorem spectralParametricHomogenizedEvalQ_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (z : ℝ) :
    AnalyticAt ℝ (spectralParametricHomogenizedEvalQ source)
      ((source.parameter, 0), z) := by
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, 0), z)
  have hqe : AnalyticAt ℝ (fun qez : (ℝ × ℝ) × ℝ ↦ qez.1) base :=
    analyticAt_fst
  have hq : AnalyticAt ℝ (fun qez : (ℝ × ℝ) × ℝ ↦ qez.1.1) base :=
    analyticAt_fst.comp hqe
  have hepsilon : AnalyticAt ℝ
      (fun qez : (ℝ × ℝ) × ℝ ↦ qez.1.2) base :=
    analyticAt_snd.comp hqe
  have hz : AnalyticAt ℝ (fun qez : (ℝ × ℝ) × ℝ ↦ qez.2) base :=
    analyticAt_snd
  unfold spectralParametricHomogenizedEvalQ oneStepHomogenizedEval
  apply Finset.univ.analyticAt_fun_sum
  intro k _hk
  have hcoeff : AnalyticAt ℝ
      (fun qez : (ℝ × ℝ) × ℝ ↦
        (source.Q qez.1.1).coeff (k : ℕ)) base := by
    change AnalyticAt ℝ
      ((fun q ↦ (source.Q q).coeff (k : ℕ)) ∘
        fun qez : (ℝ × ℝ) × ℝ ↦ qez.1.1) base
    exact (source.Q_coeff_analyticAt (k : ℕ)).comp
      (f := fun qez : (ℝ × ℝ) × ℝ ↦ qez.1.1) hq
  exact ((hcoeff.mul (hepsilon.pow _)).mul
    ((analyticAt_const.add (hepsilon.mul hz)).pow _))

@[simp] theorem spectralParametricHomogenizedEvalP_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (z : ℝ) :
    spectralParametricHomogenizedEvalP source
        ((source.parameter, 0), z) = 1 := by
  exact oneStepHomogenizedEval_zero
    (source.P_monic_on source.parameter source.parameter_mem) z

@[simp] theorem spectralParametricHomogenizedEvalQ_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (z : ℝ) :
    spectralParametricHomogenizedEvalQ source
        ((source.parameter, 0), z) = 1 := by
  exact oneStepHomogenizedEval_zero
    (source.Q_monic_on source.parameter source.parameter_mem) z

/-! ## Canonical joint root branches -/

theorem spectralEqualityRoot_simple {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (2 * r)) :
    deriv (fun t ↦ parameterizedPolynomialEval source.P
        (source.parameter, t) *
      parameterizedPolynomialEval source.Q (source.parameter, t))
        (source.equalityRoot i) ≠ 0 := by
  simpa [parameterizedPolynomialEval,
    SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
    using source.scalarFactorAtParameter.root_simple i

/-- All old equality-sheet labels continued jointly in `(q,epsilon)`. -/
def spectralParametricEqualityRoot {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :
    ℝ × ℝ → Fin (2 * r) → ℝ :=
  oneStepParametricElevationOldRootFamily
    (parameterizedPolynomialEval source.P)
    (parameterizedPolynomialEval source.Q) source.C0 1 source.parameter
    source.equalityRoot
    (fun i ↦ source.evalP_analyticAt (source.equalityRoot i))
    (fun i ↦ source.evalQ_analyticAt (source.equalityRoot i))
    (spectralEqualityRoot_simple source)

/-- The old core portion of the equality-sheet continuation. -/
def spectralParametricCoreRoot {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :
  ℝ × ℝ → Fin (r + 2) → ℝ :=
  fun qe i ↦ spectralParametricEqualityRoot source qe
    (Fin.cast (by
      have hr := source.restart_ge_four
      omega) (Fin.castAdd (r - 2) i))

/-- The two selected opposite-sheet roots continued jointly in
`(q,epsilon)`. -/
def spectralParametricExternalRoot {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :
    ℝ × ℝ → Fin 2 → ℝ :=
  oneStepParametricElevationOldRootFamily
    (parameterizedPolynomialEval source.P)
    (parameterizedPolynomialEval source.Q) source.C0 (-1) source.parameter
    (source.germ.externalRoot source.parameter)
    (fun g ↦ source.evalP_analyticAt
      (source.germ.externalRoot source.parameter g))
    (fun g ↦ source.evalQ_analyticAt
      (source.germ.externalRoot source.parameter g))
    (fun g ↦ by
      simpa [parameterizedPolynomialEval] using
        source.externalRoot_simple_on source.parameter source.parameter_mem g)

theorem spectralParametricEqualityRoot_analyticAt {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (spectralParametricEqualityRoot source)
      (source.parameter, 0) := by
  exact oneStepParametricElevationOldRootFamily_analyticAt _ _ _ _ _ _ _ _ _

theorem spectralParametricCoreRoot_analyticAt {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (spectralParametricCoreRoot source)
      (source.parameter, 0) := by
  apply AnalyticAt.pi
  intro i
  let proj : (Fin (2 * r) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ)
      (Fin.cast (by
        have hr := source.restart_ge_four
        omega) (Fin.castAdd (r - 2) i))
  change AnalyticAt ℝ
    (proj ∘ spectralParametricEqualityRoot source)
      (source.parameter, 0)
  exact (proj.analyticAt _).comp
    (spectralParametricEqualityRoot_analyticAt source)

theorem spectralParametricExternalRoot_analyticAt {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (spectralParametricExternalRoot source)
      (source.parameter, 0) := by
  exact oneStepParametricElevationOldRootFamily_analyticAt _ _ _ _ _ _ _ _ _

@[simp] theorem spectralParametricEqualityRoot_base {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :
    spectralParametricEqualityRoot source (source.parameter, 0) =
      source.equalityRoot := by
  exact oneStepParametricElevationOldRootFamily_base _ _ _ _ _ _ _ _ _

@[simp] theorem spectralParametricCoreRoot_base {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :
    spectralParametricCoreRoot source (source.parameter, 0) =
      source.germ.coreRoot source.parameter := by
  funext i
  unfold spectralParametricCoreRoot
  rw [spectralParametricEqualityRoot_base]
  exact source.scalarFactor_coreRoot i

@[simp] theorem spectralParametricExternalRoot_base {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :
    spectralParametricExternalRoot source (source.parameter, 0) =
      source.germ.externalRoot source.parameter := by
  exact oneStepParametricElevationOldRootFamily_base _ _ _ _ _ _ _ _ _

/-! ## The right far-root scale and normalized evaluations -/

/-- Scaled displacement `y` in
`x⁺ = epsilon⁻¹ + 1 + epsilon^(2r-2)y`. -/
def spectralParametricRightNewRootDisplacement {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) : ℝ × ℝ → ℝ :=
  oneStepParametricRightNewRootDisplacement source.restart_ge_two
    (spectralParametricHomogenizedEvalP source)
    (spectralParametricHomogenizedEvalQ source)
    source.C0 1 source.parameter
    (spectralParametricHomogenizedEvalP_analyticAt source 1)
    (spectralParametricHomogenizedEvalQ_analyticAt source 1)
    (spectralParametricHomogenizedEvalP_base source 1)
    (spectralParametricHomogenizedEvalQ_base source 1)

theorem spectralParametricRightNewRootDisplacement_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (spectralParametricRightNewRootDisplacement source)
      (source.parameter, 0) := by
  exact oneStepParametricRightNewRootDisplacement_analyticAt
    source.restart_ge_two _ _ source.C0 1 source.parameter _ _ _ _

@[simp] theorem spectralParametricRightNewRootDisplacement_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    spectralParametricRightNewRootDisplacement source
        (source.parameter, 0) = source.C0 := by
  change oneStepParametricRightNewRootDisplacement
      source.restart_ge_two
      (spectralParametricHomogenizedEvalP source)
      (spectralParametricHomogenizedEvalQ source)
      source.C0 1 source.parameter
      (spectralParametricHomogenizedEvalP_analyticAt source 1)
      (spectralParametricHomogenizedEvalQ_analyticAt source 1)
      (spectralParametricHomogenizedEvalP_base source 1)
      (spectralParametricHomogenizedEvalQ_base source 1)
      (source.parameter, 0) = source.C0
  exact (oneStepParametricRightNewRootDisplacement_base
    source.restart_ge_two
    (spectralParametricHomogenizedEvalP source)
    (spectralParametricHomogenizedEvalQ source)
    source.C0 1 source.parameter
    (spectralParametricHomogenizedEvalP_analyticAt source 1)
    (spectralParametricHomogenizedEvalQ_analyticAt source 1)
    (spectralParametricHomogenizedEvalP_base source 1)
    (spectralParametricHomogenizedEvalQ_base source 1)).trans
      (one_mul source.C0)

/-- Normalized incoming evaluation `\bar P_R(t)`. -/
def spectralParametricNormalizedPValue {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t : ℝ) : ℝ :=
  (1 - qae.2 * t) * (source.P qae.1.1).eval t

/-- Normalized partner evaluation `\bar Q_R(t)` for unit spacing. -/
def spectralParametricNormalizedQValue {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t : ℝ) : ℝ :=
  (1 - qae.2 / (1 + qae.2) * t) * (source.Q qae.1.1).eval t

/-- Product over the continued bounded core roots. -/
def spectralParametricBoundedDeltaValue {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t : ℝ) : ℝ :=
  ∏ i : Fin (r + 2),
    (t - spectralParametricCoreRoot source
      (qae.1.1, qae.2) i)

/-- Pole-free core-factor evaluation
`\bar Delta_R(t)=-Delta_R(t)/(R+1)`. -/
def spectralParametricNormalizedDeltaValue {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t : ℝ) : ℝ :=
  let epsilon := qae.2
  let y := spectralParametricRightNewRootDisplacement source
    (qae.1.1, epsilon)
  ((1 + epsilon + epsilon ^ (2 * r - 1) * y - epsilon * t) /
      (1 + epsilon)) *
    spectralParametricBoundedDeltaValue source qae t

@[simp] theorem spectralParametricNormalizedPValue_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a t : ℝ) :
    spectralParametricNormalizedPValue source
        ((source.parameter, a), 0) t = (source.P source.parameter).eval t := by
  simp [spectralParametricNormalizedPValue]

@[simp] theorem spectralParametricNormalizedQValue_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a t : ℝ) :
    spectralParametricNormalizedQValue source
        ((source.parameter, a), 0) t = (source.Q source.parameter).eval t := by
  simp [spectralParametricNormalizedQValue]

@[simp] theorem spectralParametricBoundedDeltaValue_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a t : ℝ) :
    spectralParametricBoundedDeltaValue source
        ((source.parameter, a), 0) t =
      (scalarHopfDelta source.germ.coreRoot source.parameter).eval t := by
  simp [spectralParametricBoundedDeltaValue, scalarHopfDelta,
    eval_prod]

@[simp] theorem spectralParametricNormalizedDeltaValue_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a t : ℝ) :
    spectralParametricNormalizedDeltaValue source
        ((source.parameter, a), 0) t =
      (scalarHopfDelta source.germ.coreRoot source.parameter).eval t := by
  have hexp : 2 * r - 1 ≠ 0 := by
    have hr := source.restart_ge_four
    omega
  simp [spectralParametricNormalizedDeltaValue, hexp]

/-! ## Joint analyticity of the normalized geometry -/

theorem spectralParametricNormalizedPValue_analyticAt_comp
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) {t : ((ℝ × ℝ) × ℝ) → ℝ}
    (ht : AnalyticAt ℝ t ((source.parameter, a), 0)) :
    AnalyticAt ℝ
      (fun qae ↦ spectralParametricNormalizedPValue source qae
        (t qae)) ((source.parameter, a), 0) := by
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base := analyticAt_fst
  have hq : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.1) base :=
    analyticAt_fst.comp hqa
  have hepsilon : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.2) base := analyticAt_snd
  have hqt : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, t qae)) base :=
    hq.prod ht
  have hEval : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        (source.P qae.1.1).eval (t qae)) base := by
    change AnalyticAt ℝ
      (parameterizedPolynomialEval source.P ∘
        fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, t qae)) base
    exact (source.evalP_analyticAt (t base)).comp_of_eq hqt rfl
  unfold spectralParametricNormalizedPValue
  exact (analyticAt_const.sub (hepsilon.mul ht)).mul hEval

theorem spectralParametricNormalizedQValue_analyticAt_comp
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) {t : ((ℝ × ℝ) × ℝ) → ℝ}
    (ht : AnalyticAt ℝ t ((source.parameter, a), 0)) :
    AnalyticAt ℝ
      (fun qae ↦ spectralParametricNormalizedQValue source qae
        (t qae)) ((source.parameter, a), 0) := by
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base := analyticAt_fst
  have hq : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.1) base :=
    analyticAt_fst.comp hqa
  have hepsilon : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.2) base := analyticAt_snd
  have hqt : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, t qae)) base :=
    hq.prod ht
  have hEval : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        (source.Q qae.1.1).eval (t qae)) base := by
    change AnalyticAt ℝ
      (parameterizedPolynomialEval source.Q ∘
        fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, t qae)) base
    exact (source.evalQ_analyticAt (t base)).comp_of_eq hqt rfl
  have hden : (1 + (base : (ℝ × ℝ) × ℝ).2) ≠ 0 := by simp [base]
  unfold spectralParametricNormalizedQValue
  exact (analyticAt_const.sub
      (((hepsilon.div (analyticAt_const.add hepsilon) hden).mul ht))).mul
    hEval

theorem spectralParametricCoreRoot_apply_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        spectralParametricCoreRoot source (qae.1.1, qae.2) i)
      ((source.parameter, a), 0) := by
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base := analyticAt_fst
  have hqe : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, qae.2)) base :=
    (analyticAt_fst.comp hqa).prod analyticAt_snd
  have hroot : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        spectralParametricCoreRoot source (qae.1.1, qae.2)) base := by
    change AnalyticAt ℝ
      (spectralParametricCoreRoot source ∘
        fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, qae.2)) base
    exact (spectralParametricCoreRoot_analyticAt source).comp_of_eq
      hqe rfl
  let proj : (Fin (r + 2) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) i
  change AnalyticAt ℝ
    (proj ∘ fun qae : (ℝ × ℝ) × ℝ ↦
      spectralParametricCoreRoot source (qae.1.1, qae.2)) base
  exact (proj.analyticAt _).comp hroot

theorem spectralParametricExternalRoot_apply_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (g : Fin 2) :
    AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        spectralParametricExternalRoot source
          (qae.1.1, qae.2) g)
      ((source.parameter, a), 0) := by
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base := analyticAt_fst
  have hqe : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, qae.2)) base :=
    (analyticAt_fst.comp hqa).prod analyticAt_snd
  have hroot : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        spectralParametricExternalRoot source
          (qae.1.1, qae.2)) base := by
    change AnalyticAt ℝ
      (spectralParametricExternalRoot source ∘
        fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, qae.2)) base
    exact (spectralParametricExternalRoot_analyticAt source).comp_of_eq
      hqe rfl
  let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) g
  change AnalyticAt ℝ
    (proj ∘ fun qae : (ℝ × ℝ) × ℝ ↦
      spectralParametricExternalRoot source
        (qae.1.1, qae.2)) base
  exact (proj.analyticAt _).comp hroot

theorem spectralParametricNormalizedDeltaValue_analyticAt_comp
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) {t : ((ℝ × ℝ) × ℝ) → ℝ}
    (ht : AnalyticAt ℝ t ((source.parameter, a), 0)) :
    AnalyticAt ℝ
      (fun qae ↦ spectralParametricNormalizedDeltaValue source qae
        (t qae)) ((source.parameter, a), 0) := by
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base := analyticAt_fst
  have hq : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.1) base :=
    analyticAt_fst.comp hqa
  have hepsilon : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.2) base := analyticAt_snd
  have hqe : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, qae.2)) base :=
    hq.prod hepsilon
  have hy : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        spectralParametricRightNewRootDisplacement source
          (qae.1.1, qae.2)) base := by
    change AnalyticAt ℝ
      (spectralParametricRightNewRootDisplacement source ∘
        fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, qae.2)) base
    exact
      (spectralParametricRightNewRootDisplacement_analyticAt source
        ).comp_of_eq hqe rfl
  have hbounded : AnalyticAt ℝ
      (fun qae ↦ spectralParametricBoundedDeltaValue source qae
        (t qae)) base := by
    unfold spectralParametricBoundedDeltaValue
    apply Finset.univ.analyticAt_fun_prod
    intro i _hi
    exact ht.sub (spectralParametricCoreRoot_apply_analyticAt
      source a i)
  have hnumerator : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        1 + qae.2 + qae.2 ^ (2 * r - 1) *
          spectralParametricRightNewRootDisplacement source
            (qae.1.1, qae.2) - qae.2 * t qae) base :=
    ((analyticAt_const.add hepsilon).add
      ((hepsilon.pow _).mul hy)).sub (hepsilon.mul ht)
  have hden : (1 + (base : (ℝ × ℝ) × ℝ).2) ≠ 0 := by simp [base]
  exact (hnumerator.div (analyticAt_const.add hepsilon) hden).mul hbounded

/-! ## The regular coefficients -/

def spectralParametricNormalizedNormalCoeff {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (g : Fin 2) : ℝ :=
  let x := spectralParametricExternalRoot source
    (qae.1.1, qae.2) g
  4 * spectralParametricNormalizedPValue source qae x / (x - qae.1.2) *
    (spectralParametricNormalizedPValue source qae x /
        spectralParametricNormalizedPValue source qae qae.1.2 -
      spectralParametricNormalizedQValue source qae x /
        spectralParametricNormalizedQValue source qae qae.1.2)

def spectralParametricNormalizedKappa {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  2 * spectralParametricNormalizedDeltaValue source qae qae.1.2 /
    source.C0

def spectralParametricNormalizedEll {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (h : Fin 2) : ℝ :=
  let x := spectralParametricExternalRoot source
    (qae.1.1, qae.2) h
  (-2 / source.C0) *
    (spectralParametricNormalizedDeltaValue source qae x -
      spectralParametricNormalizedDeltaValue source qae qae.1.2) /
        (x - qae.1.2)

def spectralParametricNormalizedVC {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (g : Fin 2) : ℝ :=
  let x := spectralParametricExternalRoot source
    (qae.1.1, qae.2) g
  4 * (spectralParametricNormalizedPValue source qae x ^ 2 /
      (1 + qae.2) + source.C0)

@[simp] theorem spectralParametricNormalizedNormalCoeff_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (g : Fin 2) :
    spectralParametricNormalizedNormalCoeff source
        ((source.parameter, source.germ.recovery source.parameter), 0) g =
      scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
        source.parameter (source.germ.recovery source.parameter) g := by
  simp [spectralParametricNormalizedNormalCoeff,
    scalarHopfNormalCoeff]

@[simp] theorem spectralParametricNormalizedKappa_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    spectralParametricNormalizedKappa source
        ((source.parameter, source.germ.recovery source.parameter), 0) =
      2 * (scalarHopfDelta source.germ.coreRoot source.parameter).eval
          (source.germ.recovery source.parameter) / source.C0 := by
  simp [spectralParametricNormalizedKappa]

@[simp] theorem spectralParametricNormalizedEll_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (h : Fin 2) :
    spectralParametricNormalizedEll source
        ((source.parameter, source.germ.recovery source.parameter), 0) h =
      scalarHopfEll source.germ.coreRoot source.germ.externalRoot source.C0
        source.parameter (source.germ.recovery source.parameter) h := by
  simp [spectralParametricNormalizedEll, scalarHopfEll]

@[simp] theorem spectralParametricNormalizedVC_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (g : Fin 2) :
    spectralParametricNormalizedVC source
        ((source.parameter, source.germ.recovery source.parameter), 0) g =
      4 * ((source.P source.parameter).eval
        (source.germ.externalRoot source.parameter g) ^ 2 + source.C0) := by
  simp [spectralParametricNormalizedVC]

theorem spectralParametricNormalizedNormalCoeff_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (g : Fin 2) :
    AnalyticAt ℝ
      (fun qae ↦ spectralParametricNormalizedNormalCoeff source qae g)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  let a := source.germ.recovery source.parameter
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base := analyticAt_fst
  have ha : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.2) base :=
    analyticAt_snd.comp hqa
  have hx := spectralParametricExternalRoot_apply_analyticAt source a g
  have hPx := spectralParametricNormalizedPValue_analyticAt_comp
    source a hx
  have hPa := spectralParametricNormalizedPValue_analyticAt_comp
    source a ha
  have hQx := spectralParametricNormalizedQValue_analyticAt_comp
    source a hx
  have hQa := spectralParametricNormalizedQValue_analyticAt_comp
    source a ha
  have hxa : source.germ.externalRoot source.parameter g - a ≠ 0 :=
    sub_ne_zero.mpr (source.recovery_external_ne g)
  have hxa' :
      ((fun qae : (ℝ × ℝ) × ℝ ↦
          spectralParametricExternalRoot source
            (qae.1.1, qae.2) g) -
        fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.2) base ≠ 0 := by
    simpa [base, a] using hxa
  have hPa0 : spectralParametricNormalizedPValue source base
      base.1.2 ≠ 0 := by
    simpa [base, a] using source.P_recovery_ne
  have hQa0 : spectralParametricNormalizedQValue source base
      base.1.2 ≠ 0 := by
    simpa [base, a] using source.Q_recovery_ne
  unfold spectralParametricNormalizedNormalCoeff
  exact (((analyticAt_const.mul hPx).div (hx.sub ha) hxa').mul
    ((hPx.div hPa hPa0).sub (hQx.div hQa hQa0)))

theorem spectralParametricNormalizedKappa_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (spectralParametricNormalizedKappa source)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  let a := source.germ.recovery source.parameter
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base := analyticAt_fst
  have ha : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.2) base :=
    analyticAt_snd.comp hqa
  unfold spectralParametricNormalizedKappa
  exact (analyticAt_const.mul
    (spectralParametricNormalizedDeltaValue_analyticAt_comp
      source a ha)).div analyticAt_const source.C0_pos.ne'

theorem spectralParametricNormalizedEll_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (h : Fin 2) :
    AnalyticAt ℝ
      (fun qae ↦ spectralParametricNormalizedEll source qae h)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  let a := source.germ.recovery source.parameter
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base := analyticAt_fst
  have ha : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.2) base :=
    analyticAt_snd.comp hqa
  have hx := spectralParametricExternalRoot_apply_analyticAt source a h
  have hDx := spectralParametricNormalizedDeltaValue_analyticAt_comp
    source a hx
  have hDa := spectralParametricNormalizedDeltaValue_analyticAt_comp
    source a ha
  have hxa : source.germ.externalRoot source.parameter h - a ≠ 0 :=
    sub_ne_zero.mpr (source.recovery_external_ne h)
  have hxa' :
      ((fun qae : (ℝ × ℝ) × ℝ ↦
          spectralParametricExternalRoot source
            (qae.1.1, qae.2) h) -
        fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.2) base ≠ 0 := by
    simpa [base, a] using hxa
  unfold spectralParametricNormalizedEll
  exact (analyticAt_const.mul (hDx.sub hDa)).div (hx.sub ha) hxa'

theorem spectralParametricNormalizedVC_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (g : Fin 2) :
    AnalyticAt ℝ
      (fun qae ↦ spectralParametricNormalizedVC source qae g)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  let a := source.germ.recovery source.parameter
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hx := spectralParametricExternalRoot_apply_analyticAt source a g
  have hPx := spectralParametricNormalizedPValue_analyticAt_comp
    source a hx
  have hepsilon : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.2) base := analyticAt_snd
  have hden : (1 + (base : (ℝ × ℝ) × ℝ).2) ≠ 0 := by simp [base]
  unfold spectralParametricNormalizedVC
  exact analyticAt_const.mul
    (((hPx.pow 2).div (analyticAt_const.add hepsilon) hden).add
      analyticAt_const)

end

end ProofProject
