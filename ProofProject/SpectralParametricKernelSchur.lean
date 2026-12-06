module

public import ProofProject.SpectralParametricKernelWeights
public import ProofProject.OneStepReproducingKernelSchur
public import ProofProject.GeneralSquaredWeightAnalyticity

@[expose] public section


/-!
# Generic Schur extension for elevation

The old monomial block is written in the adapted basis
`(1-t/X)t^j`, and the last direction is `(t/X)^r`. After extracting the
exact powers of the inverse distance, both phase kernels have analytic
extensions through `epsilon = 0`.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 3000000

/-! ## Adapted basis -/

def spectralParametricRightScaleDenominator {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  1 + qae.2 *
    (1 + qae.2 ^ (2 * r - 2) *
      spectralParametricRightNewRootDisplacement source
        (qae.1.1, qae.2))

def spectralParametricRightInverseScale {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  qae.2 / spectralParametricRightScaleDenominator source qae

def spectralParametricOldKernelBasis {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t : ℝ) (j : Fin r) : ℝ :=
  (1 - spectralParametricRightInverseScale source qae * t) *
    t ^ (j : ℕ)

def spectralParametricScaledLastKernelBasis {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t : ℝ) : ℝ :=
  (t / spectralParametricRightScaleDenominator source qae) ^ r

def spectralParametricLastKernelBasis {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t : ℝ) : ℝ :=
  qae.2 ^ r * spectralParametricScaledLastKernelBasis source qae t

theorem spectralParametricRightScaleDenominator_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) :
    AnalyticAt ℝ (spectralParametricRightScaleDenominator source)
      ((source.parameter, a), 0) := by
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base :=
    analyticAt_fst
  have hq : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.1) base :=
    analyticAt_fst.comp hqa
  have hepsilon : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.2) base :=
    analyticAt_snd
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
    exact (spectralParametricRightNewRootDisplacement_analyticAt source
      ).comp_of_eq hqe rfl
  exact analyticAt_const.add
    (hepsilon.mul (analyticAt_const.add ((hepsilon.pow _).mul hy)))

@[simp] theorem spectralParametricRightScaleDenominator_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) :
    spectralParametricRightScaleDenominator source
      ((source.parameter, a), 0) = 1 := by
  simp [spectralParametricRightScaleDenominator]

theorem spectralParametricRightInverseScale_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) :
    AnalyticAt ℝ (spectralParametricRightInverseScale source)
      ((source.parameter, a), 0) := by
  apply analyticAt_snd.div
    (spectralParametricRightScaleDenominator_analyticAt source a)
  simp

@[simp] theorem spectralParametricRightInverseScale_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) :
    spectralParametricRightInverseScale source
      ((source.parameter, a), 0) = 0 := by
  simp [spectralParametricRightInverseScale]

theorem spectralParametricRightInverseScale_eq_inv
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (hepsilon : epsilon ≠ 0) :
    spectralParametricRightInverseScale source ((q, a), epsilon) =
      (spectralParametricRightNewRoot source (q, epsilon))⁻¹ := by
  unfold spectralParametricRightInverseScale
    spectralParametricRightScaleDenominator
    spectralParametricRightNewRoot
  dsimp only
  field_simp [hepsilon]
  ring

theorem spectralParametricOldKernelBasis_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a t : ℝ) (j : Fin r) :
    AnalyticAt ℝ
      (fun qae ↦ spectralParametricOldKernelBasis source qae t j)
      ((source.parameter, a), 0) := by
  exact (analyticAt_const.sub
    ((spectralParametricRightInverseScale_analyticAt source a).mul
      analyticAt_const)).mul analyticAt_const

theorem spectralParametricScaledLastKernelBasis_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a t : ℝ) :
    AnalyticAt ℝ
      (fun qae ↦ spectralParametricScaledLastKernelBasis source qae t)
      ((source.parameter, a), 0) := by
  apply (analyticAt_const.div
    (spectralParametricRightScaleDenominator_analyticAt source a)
      (by simp)).pow

@[simp] theorem spectralParametricOldKernelBasis_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a t : ℝ) (j : Fin r) :
    spectralParametricOldKernelBasis source
      ((source.parameter, a), 0) t j = t ^ (j : ℕ) := by
  simp [spectralParametricOldKernelBasis]

@[simp] theorem spectralParametricScaledLastKernelBasis_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a t : ℝ) :
    spectralParametricScaledLastKernelBasis source
      ((source.parameter, a), 0) t = t ^ r := by
  simp [spectralParametricScaledLastKernelBasis]

theorem spectralParametricLastKernelBasis_eq_pow_div_right
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon t : ℝ) (hepsilon : epsilon ≠ 0) :
    spectralParametricLastKernelBasis source ((q, a), epsilon) t =
      (t / spectralParametricRightNewRoot source (q, epsilon)) ^ r := by
  rw [spectralParametricLastKernelBasis,
    spectralParametricScaledLastKernelBasis]
  unfold spectralParametricRightScaleDenominator
    spectralParametricRightNewRoot
  dsimp only
  field_simp [hepsilon]
  ring

/-! ## Bounded Gram blocks -/

def spectralParametricBoundedKernelGram {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (weight : Fin (r + 2) → ((ℝ × ℝ) × ℝ) → ℝ)
    (qae : (ℝ × ℝ) × ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun j k ↦ ∑ i : Fin (r + 2), weight i qae *
    spectralParametricOldKernelBasis source qae
      (spectralParametricCoreRoot source (qae.1.1, qae.2) i) j *
    spectralParametricOldKernelBasis source qae
      (spectralParametricCoreRoot source (qae.1.1, qae.2) i) k

def spectralParametricScaledKernelCross {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (weight : Fin (r + 2) → ((ℝ × ℝ) × ℝ) → ℝ)
    (qae : (ℝ × ℝ) × ℝ) (j : Fin r) : ℝ :=
  ∑ i : Fin (r + 2), weight i qae *
    spectralParametricOldKernelBasis source qae
      (spectralParametricCoreRoot source (qae.1.1, qae.2) i) j *
    spectralParametricScaledLastKernelBasis source qae
      (spectralParametricCoreRoot source (qae.1.1, qae.2) i)

def spectralParametricScaledKernelLast {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (weight : Fin (r + 2) → ((ℝ × ℝ) × ℝ) → ℝ)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  ∑ i : Fin (r + 2), weight i qae *
    spectralParametricScaledLastKernelBasis source qae
      (spectralParametricCoreRoot source (qae.1.1, qae.2) i) ^ 2

def spectralParametricBoundedKernelGramP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :=
  spectralParametricBoundedKernelGram source
    (spectralParametricBoundedPhaseWeightP source)

def spectralParametricBoundedKernelGramQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :=
  spectralParametricBoundedKernelGram source
    (spectralParametricBoundedPhaseWeightQ source)

def spectralParametricScaledKernelCrossP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :=
  spectralParametricScaledKernelCross source
    (spectralParametricBoundedPhaseWeightP source)

def spectralParametricScaledKernelCrossQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :=
  spectralParametricScaledKernelCross source
    (spectralParametricBoundedPhaseWeightQ source)

def spectralParametricScaledKernelLastP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :=
  spectralParametricScaledKernelLast source
    (spectralParametricBoundedPhaseWeightP source)

def spectralParametricScaledKernelLastQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :=
  spectralParametricScaledKernelLast source
    (spectralParametricBoundedPhaseWeightQ source)

private theorem spectralParametricOldBasisAtRoot_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) (j : Fin r) :
    AnalyticAt ℝ (fun qae ↦
      spectralParametricOldKernelBasis source qae
        (spectralParametricCoreRoot source
          (qae.1.1, qae.2) i) j)
      ((source.parameter, a), 0) := by
  have hx := spectralParametricCoreRoot_apply_analyticAt source a i
  exact (analyticAt_const.sub
    ((spectralParametricRightInverseScale_analyticAt source a).mul hx)
      ).mul (hx.pow (j : ℕ))

private theorem spectralParametricScaledLastAtRoot_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    AnalyticAt ℝ (fun qae ↦
      spectralParametricScaledLastKernelBasis source qae
        (spectralParametricCoreRoot source
          (qae.1.1, qae.2) i))
      ((source.parameter, a), 0) := by
  have hx := spectralParametricCoreRoot_apply_analyticAt source a i
  exact (hx.div
    (spectralParametricRightScaleDenominator_analyticAt source a)
      (by simp)).pow r

theorem spectralParametricBoundedKernelGram_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (weight : Fin (r + 2) → ((ℝ × ℝ) × ℝ) → ℝ)
    (hweight : ∀ i, AnalyticAt ℝ (weight i)
      ((source.parameter, a), 0)) :
    ∀ j k, AnalyticAt ℝ (fun qae ↦
      spectralParametricBoundedKernelGram source weight qae j k)
      ((source.parameter, a), 0) := by
  intro j k
  apply Finset.univ.analyticAt_fun_sum
  intro i _hi
  exact ((hweight i).mul
    (spectralParametricOldBasisAtRoot_analyticAt source a i j)).mul
    (spectralParametricOldBasisAtRoot_analyticAt source a i k)

theorem spectralParametricScaledKernelCross_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (weight : Fin (r + 2) → ((ℝ × ℝ) × ℝ) → ℝ)
    (hweight : ∀ i, AnalyticAt ℝ (weight i)
      ((source.parameter, a), 0)) :
    ∀ j, AnalyticAt ℝ (fun qae ↦
      spectralParametricScaledKernelCross source weight qae j)
      ((source.parameter, a), 0) := by
  intro j
  apply Finset.univ.analyticAt_fun_sum
  intro i _hi
  exact ((hweight i).mul
    (spectralParametricOldBasisAtRoot_analyticAt source a i j)).mul
    (spectralParametricScaledLastAtRoot_analyticAt source a i)

theorem spectralParametricScaledKernelLast_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (weight : Fin (r + 2) → ((ℝ × ℝ) × ℝ) → ℝ)
    (hweight : ∀ i, AnalyticAt ℝ (weight i)
      ((source.parameter, a), 0)) :
    AnalyticAt ℝ
      (spectralParametricScaledKernelLast source weight)
      ((source.parameter, a), 0) := by
  apply Finset.univ.analyticAt_fun_sum
  intro i _hi
  exact (hweight i).mul
    ((spectralParametricScaledLastAtRoot_analyticAt source a i).pow 2)

theorem spectralParametricBoundedKernelGramP_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) : ∀ j k, AnalyticAt ℝ (fun qae ↦
      spectralParametricBoundedKernelGramP source qae j k)
      ((source.parameter, a), 0) :=
  spectralParametricBoundedKernelGram_analyticAt source a _
    (spectralParametricBoundedPhaseWeightP_analyticAt source a)

theorem spectralParametricBoundedKernelGramQ_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) : ∀ j k, AnalyticAt ℝ (fun qae ↦
      spectralParametricBoundedKernelGramQ source qae j k)
      ((source.parameter, a), 0) :=
  spectralParametricBoundedKernelGram_analyticAt source a _
    (spectralParametricBoundedPhaseWeightQ_analyticAt source a)

theorem spectralParametricScaledKernelCrossP_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) : ∀ j, AnalyticAt ℝ (fun qae ↦
      spectralParametricScaledKernelCrossP source qae j)
      ((source.parameter, a), 0) :=
  spectralParametricScaledKernelCross_analyticAt source a _
    (spectralParametricBoundedPhaseWeightP_analyticAt source a)

theorem spectralParametricScaledKernelCrossQ_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) : ∀ j, AnalyticAt ℝ (fun qae ↦
      spectralParametricScaledKernelCrossQ source qae j)
      ((source.parameter, a), 0) :=
  spectralParametricScaledKernelCross_analyticAt source a _
    (spectralParametricBoundedPhaseWeightQ_analyticAt source a)

theorem spectralParametricScaledKernelLastP_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) : AnalyticAt ℝ
      (spectralParametricScaledKernelLastP source)
      ((source.parameter, a), 0) :=
  spectralParametricScaledKernelLast_analyticAt source a _
    (spectralParametricBoundedPhaseWeightP_analyticAt source a)

theorem spectralParametricScaledKernelLastQ_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) : AnalyticAt ℝ
      (spectralParametricScaledKernelLastQ source)
      ((source.parameter, a), 0) :=
  spectralParametricScaledKernelLast_analyticAt source a _
    (spectralParametricBoundedPhaseWeightQ_analyticAt source a)

@[simp] theorem spectralParametricBoundedKernelGramP_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) :
    spectralParametricBoundedKernelGramP source
        ((source.parameter, a), 0) =
      finiteMomentGram r (source.germ.coreRoot source.parameter)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot
          source.parameter a) := by
  ext j k
  simp [spectralParametricBoundedKernelGramP,
    spectralParametricBoundedKernelGram, finiteMomentGram]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [pow_add]
  ring

@[simp] theorem spectralParametricBoundedKernelGramQ_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) :
    spectralParametricBoundedKernelGramQ source
        ((source.parameter, a), 0) =
      finiteMomentGram r (source.germ.coreRoot source.parameter)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot
          source.parameter a) := by
  ext j k
  simp [spectralParametricBoundedKernelGramQ,
    spectralParametricBoundedKernelGram, finiteMomentGram]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [pow_add]
  ring

theorem spectralCoreMomentGramP_det_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (finiteMomentGram r (source.germ.coreRoot source.parameter)
      (scalarHopfPhaseWeightP source.Q source.germ.coreRoot source.parameter
        (source.germ.recovery source.parameter))).det ≠ 0 := by
  let data := source.positiveScalarPhaseAtParameter
  have h := data.phaseP_momentGram_det_ne_zero
  have hroot : data.factor.coreRoot data.degree_ge_two =
      source.germ.coreRoot source.parameter := by
    funext i
    exact source.scalarFactor_coreRoot i
  have hweight : data.factor.phaseWeightP data.degree_ge_two data.recovery =
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot source.parameter
        (source.germ.recovery source.parameter) := by
    funext i
    exact source.scalarFactor_phaseWeightP i
  rw [hroot, hweight] at h
  exact h

theorem spectralCoreMomentGramQ_det_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (finiteMomentGram r (source.germ.coreRoot source.parameter)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot source.parameter
        (source.germ.recovery source.parameter))).det ≠ 0 := by
  let data := source.positiveScalarPhaseAtParameter
  have h := data.phaseQ_momentGram_det_ne_zero
  have hroot : data.factor.coreRoot data.degree_ge_two =
      source.germ.coreRoot source.parameter := by
    funext i
    exact source.scalarFactor_coreRoot i
  have hweight : data.factor.phaseWeightQ data.degree_ge_two data.recovery =
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot source.parameter
        (source.germ.recovery source.parameter) := by
    funext i
    exact source.scalarFactor_phaseWeightQ i
  rw [hroot, hweight] at h
  exact h

/-! ## Analytic inverses and Schur residuals -/

private theorem spectralAnalyticAt_matrix_det_of_entries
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

private theorem spectralAnalyticAt_matrix_inv_entry_of_entries
    {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n]
    (A : E → Matrix n n ℝ) (x : E)
    (hA : ∀ i j, AnalyticAt ℝ (fun y ↦ A y i j) x)
    (hdet : (A x).det ≠ 0) (i j : n) :
    AnalyticAt ℝ (fun y ↦ (A y)⁻¹ i j) x := by
  have hdetAnalytic := spectralAnalyticAt_matrix_det_of_entries A x hA
  have hinv : AnalyticAt ℝ (fun y ↦ ((A y).det)⁻¹) x :=
    hdetAnalytic.inv hdet
  have hadj : AnalyticAt ℝ (fun y ↦ (A y).adjugate i j) x := by
    rw [show (fun y ↦ (A y).adjugate i j) =
        fun y ↦ ((A y).updateRow j (Pi.single i (1 : ℝ))).det by
      funext y
      exact Matrix.adjugate_apply _ _ _]
    apply spectralAnalyticAt_matrix_det_of_entries _ x
    intro row col
    by_cases hrow : row = j
    · subst row
      simpa only [Matrix.updateRow_self] using
        (analyticAt_const : AnalyticAt ℝ
          (fun _ : E ↦ (Pi.single i (1 : ℝ) : n → ℝ) col) x)
    · simpa only [Matrix.updateRow_ne hrow] using hA row col
  rw [show (fun y ↦ (A y)⁻¹ i j) =
      fun y ↦ ((A y).det)⁻¹ * (A y).adjugate i j by
    funext y
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv]]
  exact hinv.mul hadj

theorem spectralParametricBoundedKernelGramP_inv_entry_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (j k : Fin r) : AnalyticAt ℝ (fun qae ↦
      (spectralParametricBoundedKernelGramP source qae)⁻¹ j k)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  apply spectralAnalyticAt_matrix_inv_entry_of_entries _ _
    (spectralParametricBoundedKernelGramP_analyticAt source _)
  simpa using spectralCoreMomentGramP_det_ne_zero source

theorem spectralParametricBoundedKernelGramQ_inv_entry_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (j k : Fin r) : AnalyticAt ℝ (fun qae ↦
      (spectralParametricBoundedKernelGramQ source qae)⁻¹ j k)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  apply spectralAnalyticAt_matrix_inv_entry_of_entries _ _
    (spectralParametricBoundedKernelGramQ_analyticAt source _)
  simpa using spectralCoreMomentGramQ_det_ne_zero source

def spectralParametricScaledKernelSchurResidualP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  reproducingKernelSchurScalar
    (spectralParametricBoundedKernelGramP source qae)
    (spectralParametricScaledKernelCrossP source qae)
    (spectralParametricScaledKernelLastP source qae)

def spectralParametricScaledKernelSchurResidualQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  reproducingKernelSchurScalar
    (spectralParametricBoundedKernelGramQ source qae)
    (spectralParametricScaledKernelCrossQ source qae)
    (spectralParametricScaledKernelLastQ source qae)

theorem spectralParametricScaledKernelSchurResidualP_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (spectralParametricScaledKernelSchurResidualP source)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  unfold spectralParametricScaledKernelSchurResidualP
    reproducingKernelSchurScalar dotProduct Matrix.mulVec
  apply (spectralParametricScaledKernelLastP_analyticAt source _).sub
  apply Finset.univ.analyticAt_fun_sum
  intro i _hi
  apply (spectralParametricScaledKernelCrossP_analyticAt source _ i).mul
  apply Finset.univ.analyticAt_fun_sum
  intro j _hj
  exact (spectralParametricBoundedKernelGramP_inv_entry_analyticAt
    source i j).mul
      (spectralParametricScaledKernelCrossP_analyticAt source _ j)

theorem spectralParametricScaledKernelSchurResidualQ_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (spectralParametricScaledKernelSchurResidualQ source)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  unfold spectralParametricScaledKernelSchurResidualQ
    reproducingKernelSchurScalar dotProduct Matrix.mulVec
  apply (spectralParametricScaledKernelLastQ_analyticAt source _).sub
  apply Finset.univ.analyticAt_fun_sum
  intro i _hi
  apply (spectralParametricScaledKernelCrossQ_analyticAt source _ i).mul
  apply Finset.univ.analyticAt_fun_sum
  intro j _hj
  exact (spectralParametricBoundedKernelGramQ_inv_entry_analyticAt
    source i j).mul
      (spectralParametricScaledKernelCrossQ_analyticAt source _ j)

def spectralParametricScaledKernelSchurDenominatorP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  spectralParametricScaledFarPhaseWeightP source qae +
    qae.2 * spectralParametricScaledKernelSchurResidualP source qae

def spectralParametricScaledKernelSchurDenominatorQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  spectralParametricScaledFarPhaseWeightQ source qae +
    qae.2 ^ (2 * r - 1) *
      spectralParametricScaledKernelSchurResidualQ source qae

theorem spectralParametricScaledKernelSchurDenominatorP_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ
      (spectralParametricScaledKernelSchurDenominatorP source)
      ((source.parameter, source.germ.recovery source.parameter), 0) :=
  (spectralParametricScaledFarPhaseWeightP_analyticAt source _).add
    (analyticAt_snd.mul
      (spectralParametricScaledKernelSchurResidualP_analyticAt source))

theorem spectralParametricScaledKernelSchurDenominatorQ_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ
      (spectralParametricScaledKernelSchurDenominatorQ source)
      ((source.parameter, source.germ.recovery source.parameter), 0) :=
  (spectralParametricScaledFarPhaseWeightQ_analyticAt source _).add
    ((analyticAt_snd.pow _).mul
      (spectralParametricScaledKernelSchurResidualQ_analyticAt source))

@[simp] theorem spectralParametricScaledKernelSchurDenominatorP_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    spectralParametricScaledKernelSchurDenominatorP source
        ((source.parameter, source.germ.recovery source.parameter), 0) =
      source.C0 := by
  simp [spectralParametricScaledKernelSchurDenominatorP]

@[simp] theorem spectralParametricScaledKernelSchurDenominatorQ_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    spectralParametricScaledKernelSchurDenominatorQ source
        ((source.parameter, source.germ.recovery source.parameter), 0) = 1 := by
  have hexp : 2 * r - 1 ≠ 0 := by
    have hr := source.restart_ge_four
    omega
  simp [spectralParametricScaledKernelSchurDenominatorQ, hexp]

/-! ## Analytic kernel extensions -/

def spectralParametricOldKernelEvaluation {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t : ℝ) : Fin r → ℝ :=
  fun j ↦ spectralParametricOldKernelBasis source qae t j

def spectralParametricScaledKernelOrthogonalP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t : ℝ) : ℝ :=
  reproducingKernelOrthogonalLast
    (spectralParametricBoundedKernelGramP source qae)
    (spectralParametricScaledKernelCrossP source qae)
    (spectralParametricOldKernelEvaluation source qae t)
    (spectralParametricScaledLastKernelBasis source qae t)

def spectralParametricScaledKernelOrthogonalRightP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t : ℝ) : ℝ :=
  reproducingKernelOrthogonalLastRight
    (spectralParametricBoundedKernelGramP source qae)
    (spectralParametricScaledKernelCrossP source qae)
    (spectralParametricOldKernelEvaluation source qae t)
    (spectralParametricScaledLastKernelBasis source qae t)

def spectralParametricScaledKernelOrthogonalQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t : ℝ) : ℝ :=
  reproducingKernelOrthogonalLast
    (spectralParametricBoundedKernelGramQ source qae)
    (spectralParametricScaledKernelCrossQ source qae)
    (spectralParametricOldKernelEvaluation source qae t)
    (spectralParametricScaledLastKernelBasis source qae t)

def spectralParametricScaledKernelOrthogonalRightQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t : ℝ) : ℝ :=
  reproducingKernelOrthogonalLastRight
    (spectralParametricBoundedKernelGramQ source qae)
    (spectralParametricScaledKernelCrossQ source qae)
    (spectralParametricOldKernelEvaluation source qae t)
    (spectralParametricScaledLastKernelBasis source qae t)

def spectralParametricScaledKernelComplementP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t g : ℝ) : ℝ :=
  spectralParametricScaledKernelOrthogonalP source qae t *
    spectralParametricScaledKernelOrthogonalRightP source qae g /
      spectralParametricScaledKernelSchurDenominatorP source qae

def spectralParametricScaledKernelComplementQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t g : ℝ) : ℝ :=
  spectralParametricScaledKernelOrthogonalQ source qae t *
    spectralParametricScaledKernelOrthogonalRightQ source qae g /
      spectralParametricScaledKernelSchurDenominatorQ source qae

private theorem spectralAnalyticAt_reproducingKernelOrthogonalLast
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (G : E → Matrix (Fin r) (Fin r) ℝ)
    (b v : E → Fin r → ℝ) (phi : E → ℝ) (x : E)
    (hGinv : ∀ i j, AnalyticAt ℝ (fun y ↦ (G y)⁻¹ i j) x)
    (hb : ∀ i, AnalyticAt ℝ (fun y ↦ b y i) x)
    (hv : ∀ i, AnalyticAt ℝ (fun y ↦ v y i) x)
    (hphi : AnalyticAt ℝ phi x) :
    AnalyticAt ℝ (fun y ↦
      reproducingKernelOrthogonalLast (G y) (b y) (v y) (phi y)) x := by
  unfold reproducingKernelOrthogonalLast reproducingKernelLastProjection
    dotProduct Matrix.mulVec
  apply hphi.sub
  apply Finset.univ.analyticAt_fun_sum
  intro i _hi
  apply (hv i).mul
  apply Finset.univ.analyticAt_fun_sum
  intro j _hj
  exact (hGinv i j).mul (hb j)

private theorem spectralAnalyticAt_reproducingKernelOrthogonalLastRight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (G : E → Matrix (Fin r) (Fin r) ℝ)
    (b v : E → Fin r → ℝ) (phi : E → ℝ) (x : E)
    (hGinv : ∀ i j, AnalyticAt ℝ (fun y ↦ (G y)⁻¹ i j) x)
    (hb : ∀ i, AnalyticAt ℝ (fun y ↦ b y i) x)
    (hv : ∀ i, AnalyticAt ℝ (fun y ↦ v y i) x)
    (hphi : AnalyticAt ℝ phi x) :
    AnalyticAt ℝ (fun y ↦
      reproducingKernelOrthogonalLastRight (G y) (b y) (v y) (phi y)) x := by
  unfold reproducingKernelOrthogonalLastRight
    reproducingKernelLastProjectionRight dotProduct Matrix.mulVec
  apply hphi.sub
  apply Finset.univ.analyticAt_fun_sum
  intro i _hi
  apply (hb i).mul
  apply Finset.univ.analyticAt_fun_sum
  intro j _hj
  exact (hGinv i j).mul (hv j)

private theorem spectralParametricScaledKernelOrthogonal_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (phaseP : Bool) (t : ℝ) :
    AnalyticAt ℝ (fun qae ↦
      if phaseP then spectralParametricScaledKernelOrthogonalP source qae t
      else spectralParametricScaledKernelOrthogonalQ source qae t)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  cases phaseP with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply spectralAnalyticAt_reproducingKernelOrthogonalLast
        (spectralParametricBoundedKernelGramQ source)
        (spectralParametricScaledKernelCrossQ source)
        (fun qae ↦ spectralParametricOldKernelEvaluation source qae t)
        (fun qae ↦ spectralParametricScaledLastKernelBasis source qae t)
        _
      · exact spectralParametricBoundedKernelGramQ_inv_entry_analyticAt source
      · exact spectralParametricScaledKernelCrossQ_analyticAt source _
      · exact spectralParametricOldKernelBasis_analyticAt source _ t
      · exact spectralParametricScaledLastKernelBasis_analyticAt source _ t
  | true =>
      simp only [↓reduceIte]
      apply spectralAnalyticAt_reproducingKernelOrthogonalLast
        (spectralParametricBoundedKernelGramP source)
        (spectralParametricScaledKernelCrossP source)
        (fun qae ↦ spectralParametricOldKernelEvaluation source qae t)
        (fun qae ↦ spectralParametricScaledLastKernelBasis source qae t)
        _
      · exact spectralParametricBoundedKernelGramP_inv_entry_analyticAt source
      · exact spectralParametricScaledKernelCrossP_analyticAt source _
      · exact spectralParametricOldKernelBasis_analyticAt source _ t
      · exact spectralParametricScaledLastKernelBasis_analyticAt source _ t

private theorem spectralParametricScaledKernelOrthogonalRight_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (phaseP : Bool) (t : ℝ) :
    AnalyticAt ℝ (fun qae ↦
      if phaseP then
        spectralParametricScaledKernelOrthogonalRightP source qae t
      else spectralParametricScaledKernelOrthogonalRightQ source qae t)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  cases phaseP with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply spectralAnalyticAt_reproducingKernelOrthogonalLastRight
        (spectralParametricBoundedKernelGramQ source)
        (spectralParametricScaledKernelCrossQ source)
        (fun qae ↦ spectralParametricOldKernelEvaluation source qae t)
        (fun qae ↦ spectralParametricScaledLastKernelBasis source qae t)
        _
      · exact spectralParametricBoundedKernelGramQ_inv_entry_analyticAt source
      · exact spectralParametricScaledKernelCrossQ_analyticAt source _
      · exact spectralParametricOldKernelBasis_analyticAt source _ t
      · exact spectralParametricScaledLastKernelBasis_analyticAt source _ t
  | true =>
      simp only [↓reduceIte]
      apply spectralAnalyticAt_reproducingKernelOrthogonalLastRight
        (spectralParametricBoundedKernelGramP source)
        (spectralParametricScaledKernelCrossP source)
        (fun qae ↦ spectralParametricOldKernelEvaluation source qae t)
        (fun qae ↦ spectralParametricScaledLastKernelBasis source qae t)
        _
      · exact spectralParametricBoundedKernelGramP_inv_entry_analyticAt source
      · exact spectralParametricScaledKernelCrossP_analyticAt source _
      · exact spectralParametricOldKernelBasis_analyticAt source _ t
      · exact spectralParametricScaledLastKernelBasis_analyticAt source _ t

theorem spectralParametricScaledKernelComplementP_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (t g : ℝ) : AnalyticAt ℝ (fun qae ↦
      spectralParametricScaledKernelComplementP source qae t g)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  apply ((spectralParametricScaledKernelOrthogonal_analyticAt
    source true t).mul
      (spectralParametricScaledKernelOrthogonalRight_analyticAt
        source true g)).div
    (spectralParametricScaledKernelSchurDenominatorP_analyticAt source)
  simpa using source.C0_pos.ne'

theorem spectralParametricScaledKernelComplementQ_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (t g : ℝ) : AnalyticAt ℝ (fun qae ↦
      spectralParametricScaledKernelComplementQ source qae t g)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  apply ((spectralParametricScaledKernelOrthogonal_analyticAt
    source false t).mul
      (spectralParametricScaledKernelOrthogonalRight_analyticAt
        source false g)).div
    (spectralParametricScaledKernelSchurDenominatorQ_analyticAt source)
  simp

private theorem spectralAnalyticAt_reproducingKernelOldBlockValue
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (G : E → Matrix (Fin r) (Fin r) ℝ)
    (vx vy : E → Fin r → ℝ) (x : E)
    (hGinv : ∀ i j, AnalyticAt ℝ (fun y ↦ (G y)⁻¹ i j) x)
    (hvx : ∀ i, AnalyticAt ℝ (fun y ↦ vx y i) x)
    (hvy : ∀ i, AnalyticAt ℝ (fun y ↦ vy y i) x) :
    AnalyticAt ℝ (fun y ↦
      reproducingKernelOldBlockValue (G y) (vx y) (vy y)) x := by
  unfold reproducingKernelOldBlockValue dotProduct Matrix.mulVec
  apply Finset.univ.analyticAt_fun_sum
  intro i _hi
  apply (hvx i).mul
  apply Finset.univ.analyticAt_fun_sum
  intro j _hj
  exact (hGinv i j).mul (hvy j)

def spectralParametricKernelExtensionP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t g : ℝ) : ℝ :=
  reproducingKernelOldBlockValue
      (spectralParametricBoundedKernelGramP source qae)
      (spectralParametricOldKernelEvaluation source qae t)
      (spectralParametricOldKernelEvaluation source qae g) +
    qae.2 * spectralParametricScaledKernelComplementP source qae t g

def spectralParametricKernelExtensionQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t g : ℝ) : ℝ :=
  reproducingKernelOldBlockValue
      (spectralParametricBoundedKernelGramQ source qae)
      (spectralParametricOldKernelEvaluation source qae t)
      (spectralParametricOldKernelEvaluation source qae g) +
    qae.2 ^ (2 * r - 1) *
      spectralParametricScaledKernelComplementQ source qae t g

private theorem spectralParametricOldKernel_joint_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (phaseP : Bool) (t g : ℝ) :
    let a := source.germ.recovery source.parameter
    let G := if phaseP then spectralParametricBoundedKernelGramP source
      else spectralParametricBoundedKernelGramQ source
    AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        reproducingKernelOldBlockValue (G z.1)
          (spectralParametricOldKernelEvaluation source z.1 z.2.1)
          (spectralParametricOldKernelEvaluation source z.1 z.2.2))
      (((source.parameter, a), 0), (t, g)) := by
  dsimp only
  let a := source.germ.recovery source.parameter
  let base : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) :=
    (((source.parameter, a), 0), (t, g))
  let G := if phaseP then spectralParametricBoundedKernelGramP source
    else spectralParametricBoundedKernelGramQ source
  have hparam : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.1) base :=
    analyticAt_fst
  have heval : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.2) base :=
    analyticAt_snd
  have ht : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.2.1) base :=
    analyticAt_fst.comp heval
  have hg : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.2.2) base :=
    analyticAt_snd.comp heval
  have hscale : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricRightInverseScale source z.1) base :=
    (spectralParametricRightInverseScale_analyticAt source a).comp_of_eq
      hparam rfl
  have hGinv (i j : Fin r) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        (G z.1)⁻¹ i j) base := by
    cases phaseP with
    | false =>
        exact (spectralParametricBoundedKernelGramQ_inv_entry_analyticAt
          source i j).comp_of_eq hparam rfl
    | true =>
        exact (spectralParametricBoundedKernelGramP_inv_entry_analyticAt
          source i j).comp_of_eq hparam rfl
  have hvT (j : Fin r) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricOldKernelEvaluation source z.1 z.2.1 j) base :=
    (analyticAt_const.sub (hscale.mul ht)).mul (ht.pow (j : ℕ))
  have hvG (j : Fin r) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricOldKernelEvaluation source z.1 z.2.2 j) base :=
    (analyticAt_const.sub (hscale.mul hg)).mul (hg.pow (j : ℕ))
  exact spectralAnalyticAt_reproducingKernelOldBlockValue
    (fun z ↦ G z.1)
    (fun z ↦ spectralParametricOldKernelEvaluation source z.1 z.2.1)
    (fun z ↦ spectralParametricOldKernelEvaluation source z.1 z.2.2)
    base hGinv hvT hvG

theorem spectralParametricKernelExtensionP_joint_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (t g : ℝ) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricKernelExtensionP source z.1 z.2.1 z.2.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := by
  have hold := spectralParametricOldKernel_joint_analyticAt source true t g
  have hepsilon : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.1.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := analyticAt_snd.comp analyticAt_fst
  have hparam : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := analyticAt_fst
  have heval : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := analyticAt_snd
  have ht : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.2.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := analyticAt_fst.comp heval
  have hg : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.2.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := analyticAt_snd.comp heval
  have hscale : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricRightInverseScale source z.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) :=
    (spectralParametricRightInverseScale_analyticAt source _).comp_of_eq
      hparam rfl
  have hdenScale : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricRightScaleDenominator source z.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) :=
    (spectralParametricRightScaleDenominator_analyticAt source _).comp_of_eq
      hparam rfl
  have hGinv (i j : Fin r) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        (spectralParametricBoundedKernelGramP source z.1)⁻¹ i j)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := by
    change AnalyticAt ℝ
      ((fun qae ↦ (spectralParametricBoundedKernelGramP source qae)⁻¹ i j) ∘
        fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.1) _
    exact (spectralParametricBoundedKernelGramP_inv_entry_analyticAt
      source i j).comp_of_eq hparam rfl
  have hcross (i : Fin r) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledKernelCrossP source z.1 i)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := by
    change AnalyticAt ℝ
      ((fun qae ↦ spectralParametricScaledKernelCrossP source qae i) ∘
        fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g))
    exact (spectralParametricScaledKernelCrossP_analyticAt source _ i
      ).comp_of_eq hparam rfl
  have hvT (i : Fin r) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricOldKernelEvaluation source z.1 z.2.1 i)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) :=
    (analyticAt_const.sub (hscale.mul ht)).mul (ht.pow (i : ℕ))
  have hvG (i : Fin r) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricOldKernelEvaluation source z.1 z.2.2 i)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) :=
    (analyticAt_const.sub (hscale.mul hg)).mul (hg.pow (i : ℕ))
  have hphiT : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledLastKernelBasis source z.1 z.2.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := (ht.div hdenScale (by simp)).pow r
  have hphiG : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledLastKernelBasis source z.1 z.2.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := (hg.div hdenScale (by simp)).pow r
  have hleft : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledKernelOrthogonalP source z.1 z.2.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := by
    unfold spectralParametricScaledKernelOrthogonalP
      reproducingKernelOrthogonalLast reproducingKernelLastProjection
      dotProduct Matrix.mulVec
    apply hphiT.sub
    apply Finset.univ.analyticAt_fun_sum
    intro i _hi
    apply (hvT i).mul
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    exact (hGinv i j).mul (hcross j)
  have hright : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledKernelOrthogonalRightP source z.1 z.2.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := by
    unfold spectralParametricScaledKernelOrthogonalRightP
      reproducingKernelOrthogonalLastRight
      reproducingKernelLastProjectionRight dotProduct Matrix.mulVec
    apply hphiG.sub
    apply Finset.univ.analyticAt_fun_sum
    intro i _hi
    apply (hcross i).mul
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    exact (hGinv i j).mul (hvG j)
  have hden : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledKernelSchurDenominatorP source z.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) :=
    (spectralParametricScaledKernelSchurDenominatorP_analyticAt source
      ).comp_of_eq hparam rfl
  have hfull : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledKernelComplementP source z.1 z.2.1 z.2.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := by
    unfold spectralParametricScaledKernelComplementP
    apply (hleft.mul hright).div hden
    simpa using source.C0_pos.ne'
  unfold spectralParametricKernelExtensionP
  exact hold.add (hepsilon.mul hfull)

theorem spectralParametricKernelExtensionQ_joint_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (t g : ℝ) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricKernelExtensionQ source z.1 z.2.1 z.2.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := by
  have hold := spectralParametricOldKernel_joint_analyticAt source false t g
  have hepsilon : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.1.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := analyticAt_snd.comp analyticAt_fst
  have hparam : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := analyticAt_fst
  have heval : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := analyticAt_snd
  have ht : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.2.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := analyticAt_fst.comp heval
  have hg : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.2.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := analyticAt_snd.comp heval
  have hscale : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricRightInverseScale source z.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) :=
    (spectralParametricRightInverseScale_analyticAt source _).comp_of_eq
      hparam rfl
  have hdenScale : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricRightScaleDenominator source z.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) :=
    (spectralParametricRightScaleDenominator_analyticAt source _).comp_of_eq
      hparam rfl
  have hGinv (i j : Fin r) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        (spectralParametricBoundedKernelGramQ source z.1)⁻¹ i j)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := by
    change AnalyticAt ℝ
      ((fun qae ↦ (spectralParametricBoundedKernelGramQ source qae)⁻¹ i j) ∘
        fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.1) _
    exact (spectralParametricBoundedKernelGramQ_inv_entry_analyticAt
      source i j).comp_of_eq hparam rfl
  have hcross (i : Fin r) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledKernelCrossQ source z.1 i)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := by
    change AnalyticAt ℝ
      ((fun qae ↦ spectralParametricScaledKernelCrossQ source qae i) ∘
        fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦ z.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g))
    exact (spectralParametricScaledKernelCrossQ_analyticAt source _ i
      ).comp_of_eq hparam rfl
  have hvT (i : Fin r) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricOldKernelEvaluation source z.1 z.2.1 i)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) :=
    (analyticAt_const.sub (hscale.mul ht)).mul (ht.pow (i : ℕ))
  have hvG (i : Fin r) : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricOldKernelEvaluation source z.1 z.2.2 i)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) :=
    (analyticAt_const.sub (hscale.mul hg)).mul (hg.pow (i : ℕ))
  have hphiT : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledLastKernelBasis source z.1 z.2.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := (ht.div hdenScale (by simp)).pow r
  have hphiG : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledLastKernelBasis source z.1 z.2.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := (hg.div hdenScale (by simp)).pow r
  have hleft : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledKernelOrthogonalQ source z.1 z.2.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := by
    unfold spectralParametricScaledKernelOrthogonalQ
      reproducingKernelOrthogonalLast reproducingKernelLastProjection
      dotProduct Matrix.mulVec
    apply hphiT.sub
    apply Finset.univ.analyticAt_fun_sum
    intro i _hi
    apply (hvT i).mul
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    exact (hGinv i j).mul (hcross j)
  have hright : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledKernelOrthogonalRightQ source z.1 z.2.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := by
    unfold spectralParametricScaledKernelOrthogonalRightQ
      reproducingKernelOrthogonalLastRight
      reproducingKernelLastProjectionRight dotProduct Matrix.mulVec
    apply hphiG.sub
    apply Finset.univ.analyticAt_fun_sum
    intro i _hi
    apply (hcross i).mul
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    exact (hGinv i j).mul (hvG j)
  have hden : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledKernelSchurDenominatorQ source z.1)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) :=
    (spectralParametricScaledKernelSchurDenominatorQ_analyticAt source
      ).comp_of_eq hparam rfl
  have hfull : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
        spectralParametricScaledKernelComplementQ source z.1 z.2.1 z.2.2)
      (((source.parameter, source.germ.recovery source.parameter), 0),
        (t, g)) := by
    unfold spectralParametricScaledKernelComplementQ
    apply (hleft.mul hright).div hden
    norm_num
  unfold spectralParametricKernelExtensionQ
  exact hold.add ((hepsilon.pow (2 * r - 1)).mul hfull)

end

end ProofProject
