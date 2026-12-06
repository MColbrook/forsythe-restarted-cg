module

public import ProofProject.SpectralNormalizedTangentRateCarrier
public import ProofProject.SpectralCriticalHopfPersistenceIFT

@[expose] public section


/-!
# The normalized critical map

This is the arbitrary-degree version of the critical map. The two scaled
external amplitudes and the recovery root are packed into `Fin 3`; the
parameter pair is `(q, epsilon)`. Analyticity is derived from the normalized
geometric coefficients and the tangent-rate carrier.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 1000000

/-! ## Projections of the flattened source state -/

@[simp] theorem scalarHopfStateA_stateJoin
    {r : ℕ} (hr : 2 ≤ r) (a u : ℝ) (B : Fin (r - 1) → ℝ)
    (phi : Fin 2 → ℝ) :
    scalarHopfStateA (scalarHopfStateJoin hr a u B phi) = a := by
  unfold scalarHopfStateA scalarHopfStateJoin
  change Fin.append ![a, u] (Fin.append B phi) (Fin.cast _ 0) = a
  rw [show Fin.cast _ (0 : Fin (r + 3)) =
      Fin.castAdd ((r - 1) + 2) (0 : Fin 2) by
    apply Fin.ext
    rfl]
  simp

@[simp] theorem scalarHopfStateU_stateJoin
    {r : ℕ} (hr : 2 ≤ r) (a u : ℝ) (B : Fin (r - 1) → ℝ)
    (phi : Fin 2 → ℝ) :
    scalarHopfStateU (scalarHopfStateJoin hr a u B phi) = u := by
  unfold scalarHopfStateU scalarHopfStateJoin
  change Fin.append ![a, u] (Fin.append B phi) (Fin.cast _ 1) = u
  rw [show Fin.cast _ (1 : Fin (r + 3)) =
      Fin.castAdd ((r - 1) + 2) (1 : Fin 2) by
    apply Fin.ext
    rfl]
  simp

@[simp] theorem scalarHopfStateB_stateJoin
    {r : ℕ} (hr : 2 ≤ r) (a u : ℝ) (B : Fin (r - 1) → ℝ)
    (phi : Fin 2 → ℝ) :
    scalarHopfStateB (scalarHopfStateJoin hr a u B phi) = B := by
  funext j
  unfold scalarHopfStateB scalarHopfStateJoin
  change Fin.append ![a, u] (Fin.append B phi)
      (Fin.cast _ ⟨(j : ℕ) + 2, by omega⟩) = B j
  rw [show Fin.cast _ ⟨(j : ℕ) + 2, by omega⟩ =
      Fin.natAdd 2 (Fin.castAdd 2 j) by
    apply Fin.ext
    change (j : ℕ) + 2 = 2 + (j : ℕ)
    omega]
  simp

@[simp] theorem scalarHopfStatePhi_stateJoin
    {r : ℕ} (hr : 2 ≤ r) (a u : ℝ) (B : Fin (r - 1) → ℝ)
    (phi : Fin 2 → ℝ) :
    scalarHopfStatePhi (scalarHopfStateJoin hr a u B phi) = phi := by
  funext g
  unfold scalarHopfStatePhi scalarHopfStateJoin
  change Fin.append ![a, u] (Fin.append B phi)
      (Fin.cast _ ⟨r + 1 + (g : ℕ), by omega⟩) = phi g
  rw [show Fin.cast _ ⟨r + 1 + (g : ℕ), by omega⟩ =
      Fin.natAdd 2 (Fin.natAdd (r - 1) g) by
    apply Fin.ext
    simp
    omega]
  simp

/-- Unpack the two scaled external amplitudes from `(a,c₋,c₊)`. -/
def spectralCriticalAmplitudes
    (x : SpectralCriticalVariable) : Fin 2 → ℝ :=
  ![x 1, x 2]

/-- The normalized parameter/recovery/elevation triple associated to a
packed critical variable. -/
def spectralCriticalQAE
    (p : ℝ × ℝ) (x : SpectralCriticalVariable) :
    (ℝ × ℝ) × ℝ :=
  ((p.1, x 0), p.2)

/-- Critical map before reassociating the recovery root and amplitudes into one
three-dimensional unknown. -/
def spectralNormalizedCriticalMapValue
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (qae : (ℝ × ℝ) × ℝ) (c : Fin 2 → ℝ) :
    SpectralCriticalVariable :=
  ![∑ g : Fin 2, c g *
      spectralParametricNormalizedNormalCoeff source qae g,
    (∑ g : Fin 2, c g * carrier.rate qae 0 g) - 2,
    (∑ g : Fin 2, c g * carrier.rate qae 1 g) - 2]

/-- The normalized critical map in the product ordering required by
the analytic implicit-function theorem. -/
def spectralNormalizedCriticalMap
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (z : (ℝ × ℝ) × SpectralCriticalVariable) :
    SpectralCriticalVariable :=
  spectralNormalizedCriticalMapValue carrier
    (spectralCriticalQAE z.1 z.2)
    (spectralCriticalAmplitudes z.2)

/-- The source critical point packed in the same coordinate order. -/
def spectralCriticalVariableValue
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    SpectralCriticalVariable :=
  ![source.germ.recovery source.parameter,
    source.germ.amplitude source.parameter 0,
    source.germ.amplitude source.parameter 1]

/-- The source equilibrium equation contains the critical normal-balance
row of the critical map. -/
theorem SpectralElevatableHopfConfiguration.critical_normalBalance
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∑ g : Fin 2, source.germ.amplitude source.parameter g *
      scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
        source.parameter (source.germ.recovery source.parameter) g = 0 := by
  have hfield := source.hopfFamily.equilibrium_zero.self_of_nhds
  rw [source.hopf_parameter, source.hopf_field_eq,
    source.hopf_equilibrium_eq] at hfield
  have hu := congrArg scalarHopfStateU hfield
  change _ = 0 at hu
  simpa [scalarHopfLeadingField, ScalarHopfLeadingGerm.equilibrium,
    Fin.sum_univ_two] using hu

/-- `scalarHopfDApply` sends the critical factor coordinate to the negative
amplitude-weighted sum of the two tangent columns. -/
theorem scalarHopfDApply_criticalB
    {r : ℕ} (hr : 2 ≤ r) (germ : ScalarHopfLeadingGerm r)
    (C0 q : ℝ) (h : Fin 2) :
    scalarHopfDApply hr germ.coreRoot germ.externalRoot C0 q h
        (germ.criticalB q) =
      -∑ g : Fin 2, germ.amplitude q g *
        scalarHopfDApply hr germ.coreRoot germ.externalRoot C0 q h
          (germ.tangent q (germ.recovery q) g) := by
  have hH : scalarHopfHVariation hr (germ.criticalB q) =
      -(Polynomial.C (germ.amplitude q 0) *
          scalarHopfHVariation hr
            (germ.tangent q (germ.recovery q) 0)) -
        Polynomial.C (germ.amplitude q 1) *
          scalarHopfHVariation hr
            (germ.tangent q (germ.recovery q) 1) := by
    unfold scalarHopfHVariation ScalarHopfLeadingGerm.criticalB
    simp only [Fin.sum_univ_two]
    calc
      (∑ j : Fin (r - 2),
          Polynomial.C
              (-(germ.amplitude q 0 *
                    germ.tangent q (germ.recovery q) 0
                      (scalarHopfHIndex hr j) +
                  germ.amplitude q 1 *
                    germ.tangent q (germ.recovery q) 1
                      (scalarHopfHIndex hr j))) * X ^ (j : ℕ)) =
        ∑ j : Fin (r - 2),
          (-(Polynomial.C (germ.amplitude q 0) *
              (Polynomial.C
                (germ.tangent q (germ.recovery q) 0
                  (scalarHopfHIndex hr j)) * X ^ (j : ℕ))) -
            Polynomial.C (germ.amplitude q 1) *
              (Polynomial.C
                (germ.tangent q (germ.recovery q) 1
                  (scalarHopfHIndex hr j)) * X ^ (j : ℕ))) := by
          apply Finset.sum_congr rfl
          intro j hj
          simp
          ring
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  unfold scalarHopfDApply
  dsimp only
  rw [hH]
  simp [ScalarHopfLeadingGerm.criticalB, Fin.sum_univ_two]
  ring

/-- The two logarithmic external equilibrium equations are exactly the two
critical rate-balance rows of the critical map. -/
theorem SpectralElevatableHopfConfiguration.critical_rateBalance
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (h : Fin 2) :
    ∑ g : Fin 2, source.germ.amplitude source.parameter g *
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 source.parameter h
        (source.germ.tangent source.parameter
          (source.germ.recovery source.parameter) g) = 2 := by
  have hfield := source.hopfFamily.equilibrium_zero.self_of_nhds
  rw [source.hopf_parameter, source.hopf_field_eq,
    source.hopf_equilibrium_eq] at hfield
  have hphi := congrArg (fun z ↦ scalarHopfStatePhi z h) hfield
  change _ = 0 at hphi
  have hraw : 2 +
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 source.parameter h
          (source.germ.criticalB source.parameter) = 0 := by
    simpa [scalarHopfLeadingField,
      ScalarHopfLeadingGerm.equilibrium] using hphi
  rw [scalarHopfDApply_criticalB] at hraw
  linarith

/-- The source critical variables solve the normalized critical map at
`epsilon = 0`; this is derived from the retained equilibrium identity. -/
theorem spectralNormalizedCriticalMap_base_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    spectralNormalizedCriticalMap carrier
      ((source.parameter, 0), spectralCriticalVariableValue source) =
        0 := by
  have hrate := carrier.rate_zeroSlice_eventually.self_of_nhds
  funext i
  fin_cases i
  · simpa [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralCriticalQAE, spectralCriticalAmplitudes,
      spectralCriticalVariableValue] using source.critical_normalBalance
  · simpa [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralCriticalQAE, spectralCriticalAmplitudes,
      spectralCriticalVariableValue, hrate] using
        sub_eq_zero.mpr (source.critical_rateBalance 0)
  · simpa [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralCriticalQAE, spectralCriticalAmplitudes,
      spectralCriticalVariableValue, hrate] using
        sub_eq_zero.mpr (source.critical_rateBalance 1)

theorem spectralNormalizedCriticalMap_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    AnalyticAt ℝ (spectralNormalizedCriticalMap carrier)
      ((source.parameter, 0), spectralCriticalVariableValue source) := by
  let x₀ := spectralCriticalVariableValue source
  let base : (ℝ × ℝ) × SpectralCriticalVariable :=
    ((source.parameter, 0), x₀)
  let qaeBase : (ℝ × ℝ) × ℝ :=
    ((source.parameter, source.germ.recovery source.parameter), 0)
  have hp : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦ z.1) base :=
    analyticAt_fst
  have hx : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦ z.2) base :=
    analyticAt_snd
  have hcoord (i : Fin 3) : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦ z.2 i) base := by
    let proj : SpectralCriticalVariable →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ fun z ↦ z.2) base
    exact (proj.analyticAt _).comp hx
  have hq : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦ z.1.1) base :=
    analyticAt_fst.comp hp
  have hepsilon : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦ z.1.2) base :=
    analyticAt_snd.comp hp
  have hqae : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
        spectralCriticalQAE z.1 z.2) base := by
    exact (hq.prod (hcoord 0)).prod hepsilon
  have hqaeBase : spectralCriticalQAE base.1 base.2 = qaeBase := by
    simp [base, x₀, qaeBase, spectralCriticalQAE,
      spectralCriticalVariableValue]
  have hamp (g : Fin 2) : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
        spectralCriticalAmplitudes z.2 g) base := by
    fin_cases g
    · simpa [spectralCriticalAmplitudes] using hcoord 1
    · simpa [spectralCriticalAmplitudes] using hcoord 2
  have hnormal (g : Fin 2) : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
        spectralParametricNormalizedNormalCoeff source
          (spectralCriticalQAE z.1 z.2) g) base := by
    have h := spectralParametricNormalizedNormalCoeff_analyticAt source g
    change AnalyticAt ℝ
      ((fun qae ↦ spectralParametricNormalizedNormalCoeff source qae g) ∘
        fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
          spectralCriticalQAE z.1 z.2) base
    exact h.comp_of_eq hqae hqaeBase
  have hrate (h g : Fin 2) : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
        carrier.rate (spectralCriticalQAE z.1 z.2) h g) base := by
    have ht := carrier.rate_analyticAt h g
    change AnalyticAt ℝ
      ((fun qae ↦ carrier.rate qae h g) ∘
        fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
          spectralCriticalQAE z.1 z.2) base
    exact ht.comp_of_eq hqae hqaeBase
  have hnormalRow : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
        ∑ g : Fin 2, spectralCriticalAmplitudes z.2 g *
          spectralParametricNormalizedNormalCoeff source
            (spectralCriticalQAE z.1 z.2) g) base := by
    exact Finset.univ.analyticAt_fun_sum fun g _ ↦
      (hamp g).mul (hnormal g)
  have hrateRow (h : Fin 2) : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
        (∑ g : Fin 2, spectralCriticalAmplitudes z.2 g *
          carrier.rate (spectralCriticalQAE z.1 z.2) h g) - 2) base := by
    exact (Finset.univ.analyticAt_fun_sum fun g _ ↦
      (hamp g).mul (hrate h g)).sub analyticAt_const
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue] using hnormalRow
  · simpa [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue] using hrateRow 0
  · simpa [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue] using hrateRow 1

/-- Once the base critical equations and their nonsingular partial
are supplied, the normalized carrier produces the analytic critical branch. -/
theorem exists_spectralNormalizedCriticalBranch_of_tangentCarrier
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (hinvertible :
      (fderiv ℝ (spectralNormalizedCriticalMap carrier)
          ((source.parameter, 0), spectralCriticalVariableValue source) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ)
          SpectralCriticalVariable).IsInvertible) :
    ∃ critical : ℝ × ℝ → SpectralCriticalVariable,
      critical (source.parameter, 0) =
          spectralCriticalVariableValue source ∧
      AnalyticAt ℝ critical (source.parameter, 0) ∧
      ∀ᶠ p in nhds (source.parameter, 0),
        spectralNormalizedCriticalMap carrier (p, critical p) = 0 :=
  exists_spectralNormalizedCriticalBranch
    (spectralNormalizedCriticalMap_analyticAt carrier)
    (spectralNormalizedCriticalMap_base_zero carrier) hinvertible

end

end ProofProject
