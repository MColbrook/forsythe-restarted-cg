module

public import ProofProject.SmoothFirstOrderDivision
public import ProofProject.ImplicitZeroBranch

@[expose] public section


/-!
# Implicit zeros after smooth amplitude division

This is the finite-dimensional core of the shooting formulation of Hopf
bifurcation.  A raw return defect vanishes on the zero-amplitude face.  Its
smooth Hadamard quotient has an invertible state derivative, so the implicit
function theorem selects exact raw zeros at every sufficiently small
amplitude.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped ContDiff Topology

variable {U E : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The amplitude-divided equation, ordered with amplitude first for the
product-domain implicit-function theorem. -/
def amplitudeDividedEquation (raw : U × ℝ → E) : ℝ × U → E :=
  fun ru ↦ parameterizedFirstOrderHadamardCoefficient raw (ru.2, ru.1)

/-- The divided equation at zero amplitude is the raw amplitude-direction
derivative. -/
@[simp] theorem amplitudeDividedEquation_zero
    (raw : U × ℝ → E) (u : U) :
    amplitudeDividedEquation raw (0, u) =
      fderiv ℝ raw (u, 0) (0, 1) := by
  simp [amplitudeDividedEquation]

/-- The derivative of the divided equation in the unknown direction at zero
amplitude is the derivative, with respect to the unknown, of the raw
amplitude-direction derivative.  This is the mixed-derivative identity used
by the finite-dimensional shooting calculation; it follows without choosing
coordinates from the exact zero-amplitude formula above. -/
theorem amplitudeDividedEquation_unknown_fderiv_at_zero
    (raw : U × ℝ → E) (hraw : ContDiff ℝ 2 raw) (u₀ : U) :
    fderiv ℝ (amplitudeDividedEquation raw) (0, u₀) ∘L
        ContinuousLinearMap.inr ℝ ℝ U =
      fderiv ℝ (fun u : U ↦ fderiv ℝ raw (u, 0) (0, 1)) u₀ := by
  have hdiv : ContDiff ℝ 1
      (parameterizedFirstOrderHadamardCoefficient raw) :=
    contDiff_parameterizedFirstOrderHadamardCoefficient hraw
  have hswap : ContDiff ℝ 1 (fun ru : ℝ × U ↦ (ru.2, ru.1)) := by
    fun_prop
  have hH : ContDiff ℝ 1 (amplitudeDividedEquation raw) := by
    exact hdiv.comp hswap
  have hinsert : HasFDerivAt (fun u : U ↦ ((0 : ℝ), u))
      (ContinuousLinearMap.inr ℝ ℝ U) u₀ := by
    exact (hasFDerivAt_const (x := u₀) (c := (0 : ℝ))).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) u₀)
  have hchain : HasFDerivAt
      (fun u : U ↦ amplitudeDividedEquation raw (0, u))
      (fderiv ℝ (amplitudeDividedEquation raw) (0, u₀) ∘L
        ContinuousLinearMap.inr ℝ ℝ U) u₀ := by
    exact ((hH.differentiable (by norm_num) (0, u₀)).hasFDerivAt).comp
      u₀ hinsert
  have hslice :
      (fun u : U ↦ amplitudeDividedEquation raw (0, u)) =
        (fun u : U ↦ fderiv ℝ raw (u, 0) (0, 1)) := by
    funext u
    exact amplitudeDividedEquation_zero raw u
  rw [hslice] at hchain
  exact hchain.fderiv.symm

/-- Exact zeros of the divided equation lift to exact zeros of the raw
equation at all sufficiently small prescribed amplitudes. -/
theorem exists_implicit_raw_zero_branch_of_amplitude_division
    {raw : U × ℝ → E} {u₀ : U}
    (hraw : ContDiff ℝ 2 raw)
    (hface : ∀ u : U, raw (u, 0) = 0)
    (hbase : amplitudeDividedEquation raw (0, u₀) = 0)
    (hinv :
      (fderiv ℝ (amplitudeDividedEquation raw) (0, u₀) ∘L
        ContinuousLinearMap.inr ℝ ℝ U).IsInvertible) :
    ∃ u : ℝ → U,
      u 0 = u₀ ∧ ContDiffAt ℝ 1 u 0 ∧
        ∀ᶠ r in nhds 0, raw (u r, r) = 0 := by
  have hdiv : ContDiff ℝ 1
      (parameterizedFirstOrderHadamardCoefficient raw) :=
    contDiff_parameterizedFirstOrderHadamardCoefficient hraw
  have hswap : ContDiff ℝ 1 (fun ru : ℝ × U ↦ (ru.2, ru.1)) := by
    fun_prop
  have hH : ContDiffAt ℝ 1 (amplitudeDividedEquation raw) (0, u₀) := by
    exact (hdiv.comp hswap).contDiffAt
  obtain ⟨u, hu₀, huSmooth, huZero⟩ :=
    exists_contDiff_implicit_zero_branch
      (H := amplitudeDividedEquation raw) (u₀ := u₀)
      (n := (1 : ℕ∞ω)) hH (by norm_num) hbase hinv
  refine ⟨u, hu₀, huSmooth, ?_⟩
  filter_upwards [huZero] with r hr
  have hsegment : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      ContDiffAt ℝ 1 raw (u r, t * r) := by
    intro t _ht
    exact hraw.contDiffAt.of_le (by norm_num)
  have hfactor := parameterized_eq_face_add_smul_firstOrderHadamard
    (f := raw) (p := u r) (a := r) hsegment
  have hquotient :
      parameterizedFirstOrderHadamardCoefficient raw (u r, r) = 0 := by
    simpa [amplitudeDividedEquation] using hr
  rw [hfactor, hface, hquotient, smul_zero, add_zero]

/-- The implicit branch contains a nonzero-amplitude raw zero in
every prescribed right-hand neighbourhood of the origin.  This is the step
that rules out merely recovering the equilibrium face after amplitude
division. -/
theorem exists_nonzero_implicit_raw_zero_of_amplitude_division
    {raw : U × ℝ → E} {u₀ : U}
    (hraw : ContDiff ℝ 2 raw)
    (hface : ∀ u : U, raw (u, 0) = 0)
    (hbase : amplitudeDividedEquation raw (0, u₀) = 0)
    (hinv :
      (fderiv ℝ (amplitudeDividedEquation raw) (0, u₀) ∘L
        ContinuousLinearMap.inr ℝ ℝ U).IsInvertible)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ∃ u : U, 0 < r ∧ r < ε ∧ raw (u, r) = 0 := by
  obtain ⟨u, _hu₀, _huSmooth, huZero⟩ :=
    exists_implicit_raw_zero_branch_of_amplitude_division
      hraw hface hbase hinv
  have huZeroRight : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      raw (u r, r) = 0 :=
    huZero.filter_mono nhdsWithin_le_nhds
  have hltRight : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), r < ε :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)
  obtain ⟨r, hrpos, hrlt, hrzero⟩ :=
    (eventually_mem_nhdsWithin.and (hltRight.and huZeroRight)).exists
  exact ⟨r, u r, hrpos, hrlt, hrzero⟩

/-- A nonzero-amplitude raw zero can be selected inside any prescribed
neighbourhood of the base shooting point.  This is the form needed to retain
the local exact-flow interpretation of a globally extended shooting map. -/
theorem exists_nonzero_implicit_raw_zero_of_amplitude_division_mem
    {raw : U × ℝ → E} {u₀ : U}
    (hraw : ContDiff ℝ 2 raw)
    (hface : ∀ u : U, raw (u, 0) = 0)
    (hbase : amplitudeDividedEquation raw (0, u₀) = 0)
    (hinv :
      (fderiv ℝ (amplitudeDividedEquation raw) (0, u₀) ∘L
        ContinuousLinearMap.inr ℝ ℝ U).IsInvertible)
    {S : Set (U × ℝ)} (hS : S ∈ nhds (u₀, 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ∃ u : U,
      0 < r ∧ r < ε ∧ (u, r) ∈ S ∧ raw (u, r) = 0 := by
  obtain ⟨u, hu₀, huSmooth, huZero⟩ :=
    exists_implicit_raw_zero_branch_of_amplitude_division
      hraw hface hbase hinv
  have huTend : Tendsto u (nhds 0) (nhds u₀) := by
    have h := huSmooth.continuousAt.tendsto
    simpa only [hu₀] using h
  have hpairTend : Tendsto (fun r : ℝ ↦ (u r, r))
      (nhds 0) (nhds (u₀, 0)) :=
    huTend.prodMk_nhds tendsto_id
  have hmem : ∀ᶠ r in nhds (0 : ℝ), (u r, r) ∈ S :=
    hpairTend.eventually hS
  have huZeroRight : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      raw (u r, r) = 0 :=
    huZero.filter_mono nhdsWithin_le_nhds
  have hmemRight : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (u r, r) ∈ S :=
    hmem.filter_mono nhdsWithin_le_nhds
  have hltRight : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), r < ε :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)
  obtain ⟨r, hrpos, hrlt, hrmem, hrzero⟩ :=
    (eventually_mem_nhdsWithin.and
      (hltRight.and (hmemRight.and huZeroRight))).exists
  exact ⟨r, u r, hrpos, hrlt, hrmem, hrzero⟩

end

end ProofProject
