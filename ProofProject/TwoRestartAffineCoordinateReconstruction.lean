module

public import ProofProject.TwoRestartAffineCoreChart
public import ProofProject.TwoRestartPureNormalPhase
public import ProofProject.TwoRestartCoprimeNeighborhood

@[expose] public section


/-!
# A localized arbitrary-restart affine reconstruction

The affine encoder parametrizes the mass-one hyperplane. The ordinary
decoder is an exact inverse there, so it gives exact two-block covariance on
the concrete nonzero-energy domain used by shadowing. We use a
localized reconstruction interface: forcing a global inverse would cross the
singular zero-energy return and would not preserve the analytic affine chart.

The affine normal coordinates still do not identify the source's nonlinear
factor coordinates `(U,C,H)`. Consequently this file proves exact localized
covariance, not the uniform C1 Taylor estimate with the specified leading field.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

local notation "TwoRestartState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "TwoRestartWeight" => (fun r : ℕ ↦ (Fin (r + 4) → ℝ))

/-- The canonical equality between the specified weight cardinality and the
uncast `core ++ external` cardinality. -/
def twoRestartWeightIndexEquiv (r : ℕ) :
    Fin (r + 4) ≃ Fin ((r + 2) + 2) :=
  finCongr (by omega)

/-- Cast the affine `core ++ external` encoder to the specified `r+4` weight
indexing. -/
def twoRestartAffineChartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : TwoRestartState r) : TwoRestartWeight r :=
  twoRestartAffineChartToUncastWeight source q z ∘
    twoRestartWeightIndexEquiv r

/-- Uncast a specified `r+4` weight and apply the explicit affine decoder. -/
def twoRestartAffineWeightToChart
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : TwoRestartWeight r) : TwoRestartState r :=
  twoRestartAffineUncastWeightToChart source q
    (w ∘ (twoRestartWeightIndexEquiv r).symm)

theorem twoRestartAffineChartToWeight_sum
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (z : TwoRestartState r) :
    ∑ i, twoRestartAffineChartToWeight source q z i = 1 := by
  rw [show (∑ i, twoRestartAffineChartToWeight source q z i) =
      ∑ i, twoRestartAffineChartToUncastWeight source q z i by
    exact (twoRestartWeightIndexEquiv r).sum_comp _]
  exact twoRestartAffineChartToUncastWeight_sum source hq z

@[simp] theorem twoRestartAffineWeightToChart_chartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (z : TwoRestartState r) :
    twoRestartAffineWeightToChart source q
        (twoRestartAffineChartToWeight source q z) = z := by
  unfold twoRestartAffineWeightToChart
    twoRestartAffineChartToWeight
  have hcancel :
      (twoRestartAffineChartToUncastWeight source q z ∘
          twoRestartWeightIndexEquiv r) ∘
          (twoRestartWeightIndexEquiv r).symm =
        twoRestartAffineChartToUncastWeight source q z := by
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [hcancel]
  exact twoRestartAffineUncastWeightToChart_chartToWeight source hq z

theorem twoRestartAffineChartToWeight_weightToChart
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {w : TwoRestartWeight r} (hw : ∑ i, w i = 1) :
    twoRestartAffineChartToWeight source q
        (twoRestartAffineWeightToChart source q w) = w := by
  let e := twoRestartWeightIndexEquiv r
  let wu : TwoRestartUncastWeight r := w ∘ e.symm
  have hwu : ∑ i, wu i = 1 := by
    rw [show (∑ i, wu i) = ∑ i, w i by
      exact e.symm.sum_comp w]
    exact hw
  have hinv := twoRestartAffineChartToUncastWeight_weightToChart
    source hq hwu
  funext i
  change twoRestartAffineChartToUncastWeight source q
      (twoRestartAffineUncastWeightToChart source q wu) (e i) = w i
  rw [hinv]
  simp [wu, e]

/-- One normalized block either has total mass one, or is exactly zero at a
singular energy. -/
theorem generalSquaredWeightMap_sum_eq_one_or_eq_zero
    {r : ℕ} {m : ℕ} (lam w : Fin m → ℝ) :
    (∑ i, generalSquaredWeightMap r lam w i = 1) ∨
      generalSquaredWeightMap r lam w = 0 := by
  by_cases henergy : canonicalResidualEnergy r lam w = 0
  · right
    funext i
    simp [generalSquaredWeightMap, henergy]
  · left
    exact generalSquaredWeightMap_sum henergy

/-- The exact two-block source return always lies in the invariant enlarged
affine image: mass one or the singular zero weight. -/
theorem spectralExactSquaredWeightReturn_sum_eq_one_or_eq_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : TwoRestartWeight r) :
    (∑ i, spectralExactSquaredWeightReturn source q w i = 1) ∨
      spectralExactSquaredWeightReturn source q w = 0 := by
  unfold spectralExactSquaredWeightReturn
  exact generalSquaredWeightMap_sum_eq_one_or_eq_zero _ _

/-- The degree-uniform form of the two-restart expansion. On `r+2`
distinct core nodes with positive weights, the linearized orthogonality
moments detect every degree-below-`r` phase variation. This is the
coefficient-to-weight injectivity input for the missing nonlinear chart. -/
theorem twoRestart_degreeLT_eq_zero_of_positive_weighted_moments
    {r : ℕ} {lam w : Fin (r + 2) → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (v : Polynomial.degreeLT ℝ r)
    (hmoment : ∀ j : Fin r,
      ∑ i : Fin (r + 2),
        w i * v.1.eval (lam i) * lam i ^ (j : ℕ) = 0) :
    v.1 = 0 := by
  have heval (i : Fin (r + 2)) :
      v.1.eval (lam i) =
        ∑ j : Fin r,
          (Polynomial.degreeLTEquiv ℝ r v) j * lam i ^ (j : ℕ) :=
    Polynomial.eval_eq_sum_degreeLTEquiv v.2 (lam i)
  have hsquare :
      ∑ i : Fin (r + 2), w i * (v.1.eval (lam i)) ^ 2 = 0 := by
    calc
      (∑ i : Fin (r + 2), w i * (v.1.eval (lam i)) ^ 2) =
          ∑ i : Fin (r + 2), ∑ j : Fin r,
            (Polynomial.degreeLTEquiv ℝ r v) j *
              (w i * v.1.eval (lam i) * lam i ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          w i * (v.1.eval (lam i)) ^ 2 =
              v.1.eval (lam i) * (w i * v.1.eval (lam i)) := by ring
          _ = (∑ j : Fin r,
                (Polynomial.degreeLTEquiv ℝ r v) j *
                  lam i ^ (j : ℕ)) *
                (w i * v.1.eval (lam i)) := by rw [heval i]
          _ = ∑ j : Fin r,
              (Polynomial.degreeLTEquiv ℝ r v) j *
                (w i * v.1.eval (lam i) * lam i ^ (j : ℕ)) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = ∑ j : Fin r,
          (Polynomial.degreeLTEquiv ℝ r v) j *
            (∑ i : Fin (r + 2),
              w i * v.1.eval (lam i) * lam i ^ (j : ℕ)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
      _ = 0 := by simp [hmoment]
  have hevalZero : ∀ i : Fin (r + 2), v.1.eval (lam i) = 0 := by
    intro i
    have hterm : w i * (v.1.eval (lam i)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ mul_nonneg (hw k).le (sq_nonneg _))).mp hsquare
          i (Finset.mem_univ i)
    have hsquareZero : (v.1.eval (lam i)) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (hw i).ne'
    exact sq_eq_zero_iff.mp hsquareZero
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero v.1 hlam
    hevalZero
  have hvdegree : v.1.degree < r := Polynomial.mem_degreeLT.mp v.2
  by_cases hvzero : v.1 = 0
  · simp [hvzero]
  · have hnat : v.1.natDegree < r :=
      (Polynomial.natDegree_lt_iff_degree_lt hvzero).2 hvdegree
    simpa using hnat.trans_le (by
      simp only [Fintype.card_fin]
      omega : r ≤ Fintype.card (Fin (r + 2)))

/-- Specialization of the degree-uniform construction to the
actual source family at an arbitrary retained parameter. Coprimality is
kept explicit because the current source carrier does not store it. -/
theorem twoRestart_existsUnique_sourcePureNormalPhaseSplitting
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (hcoprime : IsCoprime (source.P q) (source.Q q))
    (a u : ℝ) :
    ∃! pq : degreeLT ℝ r × degreeLT ℝ r,
      source.Q q * pq.1.1 + source.P q * pq.2.1 =
        twoRestartPureNormalQuotient
          (scalarHopfDelta source.germ.coreRoot q) a u := by
  have hDelta :=
    (twoRestartScalarFactorAt source q hq).delta_isMonicOfDegree
      source.restart_ge_two
  rw [twoRestartScalarFactorAt_delta source hq] at hDelta
  exact twoRestart_existsUnique_pureNormalPhaseSplitting
    source.restart_ge_four (source.P_monic_on q hq) (source.Q_monic_on q hq)
      hcoprime hDelta

/-- On the regular parameter collar, the actual source family has the unique
pure-normal phase column at every recovery value and amplitude. -/
theorem SpectralElevatableHopfConfiguration.eventually_twoRestartSourcePureNormalPhaseSplitting
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (hPzero : (source.P source.parameter).eval 0 ≠ 0)
    (hQzero : (source.Q source.parameter).eval 0 ≠ 0) :
    ∀ᶠ q in nhds source.parameter,
      q ∈ source.parameterDomain ∧
      IsCoprime (source.P q) (source.Q q) ∧
      (source.P q).eval 0 ≠ 0 ∧ (source.Q q).eval 0 ≠ 0 ∧
      ∀ a u : ℝ, ∃! pq : degreeLT ℝ r × degreeLT ℝ r,
        source.Q q * pq.1.1 + source.P q * pq.2.1 =
          twoRestartPureNormalQuotient
            (scalarHopfDelta source.germ.coreRoot q) a u := by
  filter_upwards [source.twoRestartRegularParameterSet_mem_nhds
    hcoprime hPzero hQzero] with q hq
  exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2,
    fun a u ↦ twoRestart_existsUnique_sourcePureNormalPhaseSplitting
      source hq.1 hq.2.1 a u⟩

/-! ## The localized reconstruction interface -/

/-- A reconstruction chart whose inverse laws are required only on the
regular coordinate domain actually used by shadowing.  This avoids imposing
a false global inverse across singular zero-energy weights. -/
structure TwoRestartLocalCoordinateReconstruction
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) where
  reconstruct : ℕ → TwoRestartState r → TwoRestartWeight r
  coordinates : ℕ → TwoRestartWeight r → TwoRestartState r
  domain : ℕ → Set (TwoRestartState r)
  index_pos : ∀ n z, z ∈ domain n → 1 ≤ n
  coordinates_reconstruct : ∀ n z, z ∈ domain n →
    coordinates n (reconstruct n z) = z
  return_reconstruct_coordinates : ∀ n z, z ∈ domain n →
    reconstruct (n + 1)
        (coordinates (n + 1)
          (spectralExactSquaredWeightReturn source q
            (reconstruct n z))) =
      spectralExactSquaredWeightReturn source q (reconstruct n z)

def TwoRestartLocalCoordinateReconstruction.rescaledReturn
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (chart : TwoRestartLocalCoordinateReconstruction source q)
    (n : ℕ) (z : TwoRestartState r) : TwoRestartState r :=
  chart.coordinates (n + 1)
    (spectralExactSquaredWeightReturn source q (chart.reconstruct n z))

def TwoRestartLocalCoordinateReconstruction.remainder
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (chart : TwoRestartLocalCoordinateReconstruction source q)
    (n : ℕ) (z : TwoRestartState r) : TwoRestartState r :=
  ((n : ℝ) ^ 2) •
    (chart.rescaledReturn n z - z - (n : ℝ)⁻¹ •
      scalarHopfLeadingField source.restart_ge_two
        source.P source.Q source.C0 source.germ (q, z))

theorem TwoRestartLocalCoordinateReconstruction.rescaledReturn_eq_euler_add_remainder
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (chart : TwoRestartLocalCoordinateReconstruction source q)
    {n : ℕ} {z : TwoRestartState r} (hz : z ∈ chart.domain n) :
    chart.rescaledReturn n z =
      z + (n : ℝ)⁻¹ •
          scalarHopfLeadingField source.restart_ge_two
            source.P source.Q source.C0 source.germ (q, z) +
        ((n : ℝ) ^ 2)⁻¹ • chart.remainder n z := by
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (chart.index_pos n z hz))
  ext i
  simp only [TwoRestartLocalCoordinateReconstruction.remainder,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hn0]
  ring

/-- Exact covariance along the regular domain; no global chart extension is
needed. -/
theorem TwoRestartLocalCoordinateReconstruction.exactReturn_reconstruct_eq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (chart : TwoRestartLocalCoordinateReconstruction source q)
    {n : ℕ} {z : TwoRestartState r} (hz : z ∈ chart.domain n) :
    spectralExactSquaredWeightReturn source q (chart.reconstruct n z) =
      chart.reconstruct (n + 1)
        (z + (n : ℝ)⁻¹ •
            scalarHopfLeadingField source.restart_ge_two
              source.P source.Q source.C0 source.germ (q, z) +
          ((n : ℝ) ^ 2)⁻¹ • chart.remainder n z) := by
  rw [← chart.rescaledReturn_eq_euler_add_remainder hz]
  exact (chart.return_reconstruct_coordinates n z hz).symm

/-- The localized uniform C1 obligation.  Besides the analytic estimate it
records that one fixed coordinate neighborhood is eventually contained in
the exact regular domain, which is precisely what iteration needs. -/
def TwoRestartLocalCoordinateReconstruction.HasUniformC1RemainderOn
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (chart : TwoRestartLocalCoordinateReconstruction source q)
    (N : ℕ) (V : Set (TwoRestartState r)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    (∀ z ∈ V, z ∈ chart.domain n) ∧
    ContDiffOn ℝ 1 (chart.remainder n) V ∧
    ∀ z ∈ V, ‖chart.remainder n z‖ ≤ C ∧
      ‖fderiv ℝ (chart.remainder n) z‖ ≤ C

/-- The regular physical-weight tube required by the shadowing construction-to-realization
boundary. The six regularity fields align with the even/odd hypotheses of
`SpectralPostHopfExactWeightShadow`. The final field is the asymptotic visible-coordinate law.

For the nonlinear factor chart the pivot weight is not *exactly* its
fixed-sheet phase-`P` value away from the sheet: it also depends on the
incoming monic phase polynomial and on the remaining core mass. scaling makes that defect `O(1/n)`, which is precisely the strength needed in the reconstruction of the weights. -/
structure TwoRestartLocalCoordinateReconstruction.HasRegularWeightTubeOn
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (chart : TwoRestartLocalCoordinateReconstruction source q)
    (N : ℕ) (V : Set (TwoRestartState r)) : Prop where
  reconstructed_weight_pos : ∀ n, N ≤ n → ∀ z ∈ V, ∀ i,
    0 < chart.reconstruct n z i
  reconstructed_weight_sum : ∀ n, N ≤ n → ∀ z ∈ V,
    ∑ i, chart.reconstruct n z i = 1
  reconstructed_monic_zero_ne : ∀ n, N ≤ n → ∀ z ∈ V,
    (canonicalMonicPolynomial r (source.spectrumAt q)
      (chart.reconstruct n z)).eval 0 ≠ 0
  reconstructed_factor_ne : ∀ n, N ≤ n → ∀ z ∈ V, ∀ i,
    (canonicalResidualPolynomial r (source.spectrumAt q)
      (chart.reconstruct n z)).eval (source.spectrumAt q i) ≠ 0
  returned_monic_zero_ne : ∀ n, N ≤ n → ∀ z ∈ V,
    (canonicalMonicPolynomial r (source.spectrumAt q)
      (generalSquaredWeightMap r (source.spectrumAt q)
        (chart.reconstruct n z))).eval 0 ≠ 0
  returned_factor_ne : ∀ n, N ≤ n → ∀ z ∈ V, ∀ i,
    (canonicalResidualPolynomial r (source.spectrumAt q)
      (generalSquaredWeightMap r (source.spectrumAt q)
        (chart.reconstruct n z))).eval (source.spectrumAt q i) ≠ 0
  reconstructed_visible_weight_error : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n, N ≤ n → ∀ z ∈ V,
      |chart.reconstruct n z
          (spectralCoreSpectrumIndex (0 : Fin (r + 2))) -
        scalarHopfPhaseWeightP source.Q source.germ.coreRoot q
          (scalarHopfStateA z) 0| ≤ C * (n : ℝ)⁻¹

/-- The minimal local package needed by shadowing. Constructing this
for the source's nonlinear factor chart is the remaining jet theorem;
exact covariance itself is already supplied by the local chart laws. -/
structure TwoRestartLocalRescalingCompatibility
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) where
  chart : TwoRestartLocalCoordinateReconstruction source
    periodic.orbitParameter
  initialIndex : ℕ
  initialIndex_pos : 1 ≤ initialIndex
  neighborhood : Set (TwoRestartState r)
  neighborhood_isOpen : IsOpen neighborhood
  neighborhood_convex : Convex ℝ neighborhood
  orbitTubeRadius : ℝ
  orbitTubeRadius_pos : 0 < orbitTubeRadius
  orbit_tube_mem : ∀ t : ℝ, ∀ x : TwoRestartState r,
    ‖x‖ ≤ orbitTubeRadius →
      periodic.physicalOrbitProfile t + x ∈ neighborhood
  periodic_orbit_mem : ∀ t : ℝ,
    source.germ.equilibrium source.restart_ge_two periodic.orbitParameter +
        periodicUnitCurveExtension
          (periodic.branch.picardProfile periodic.amplitude) t ∈ neighborhood
  uniform_remainder :
    chart.HasUniformC1RemainderOn initialIndex neighborhood
  regular_weight_tube :
    chart.HasRegularWeightTubeOn initialIndex neighborhood

/-- A completed local compatibility package gives exact physical covariance
at every sufficiently large index throughout its one fixed neighborhood. -/
theorem TwoRestartLocalRescalingCompatibility.exact_covariance_on_neighborhood
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {periodic : SpectralNonconstantCenteredPeriodicProfile source}
    (compat : TwoRestartLocalRescalingCompatibility periodic)
    {n : ℕ} (hn : compat.initialIndex ≤ n)
    {z : TwoRestartState r} (hz : z ∈ compat.neighborhood) :
    spectralExactSquaredWeightReturn source periodic.orbitParameter
        (compat.chart.reconstruct n z) =
      compat.chart.reconstruct (n + 1)
        (z + (n : ℝ)⁻¹ •
            scalarHopfLeadingField source.restart_ge_two
              source.P source.Q source.C0 source.germ
                (periodic.orbitParameter, z) +
          ((n : ℝ) ^ 2)⁻¹ • compat.chart.remainder n z) := by
  rcases compat.uniform_remainder with ⟨C, hC, hall⟩
  exact compat.chart.exactReturn_reconstruct_eq ((hall n hn).1 z hz)

/-- The exact scaling of the affine normal and external coordinates. -/
def twoRestartScaleState {r : ℕ} (hr : 2 ≤ r)
    (n : ℕ) (z : TwoRestartState r) : TwoRestartState r :=
  scalarHopfStateJoin hr (scalarHopfStateA z)
    ((n : ℝ)⁻¹ * scalarHopfStateU z)
    (fun j ↦ (n : ℝ)⁻¹ * scalarHopfStateB z j)
    (fun g ↦ (n : ℝ)⁻¹ ^ 2 * scalarHopfStatePhi z g)

/-- Inverse scaling on a nonzero physical tail index. -/
def twoRestartUnscaleState {r : ℕ} (hr : 2 ≤ r)
    (n : ℕ) (z : TwoRestartState r) : TwoRestartState r :=
  scalarHopfStateJoin hr (scalarHopfStateA z)
    ((n : ℝ) * scalarHopfStateU z)
    (fun j ↦ (n : ℝ) * scalarHopfStateB z j)
    (fun g ↦ (n : ℝ) ^ 2 * scalarHopfStatePhi z g)

theorem twoRestartUnscaleState_scaleState
    {r : ℕ} (hr : 2 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (z : TwoRestartState r) :
    twoRestartUnscaleState hr n
      (twoRestartScaleState hr n z) = z := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  apply scalarHopfState_ext hr
  · simp [twoRestartUnscaleState, twoRestartScaleState]
  · simp [twoRestartUnscaleState, twoRestartScaleState, hn0]
  · funext j
    simp [twoRestartUnscaleState, twoRestartScaleState, hn0]
  · funext g
    simp [twoRestartUnscaleState, twoRestartScaleState, hn0]

theorem twoRestartScaleState_unscaleState
    {r : ℕ} (hr : 2 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (z : TwoRestartState r) :
    twoRestartScaleState hr n
      (twoRestartUnscaleState hr n z) = z := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  apply scalarHopfState_ext hr
  · simp [twoRestartUnscaleState, twoRestartScaleState]
  · simp [twoRestartUnscaleState, twoRestartScaleState, hn0]
  · funext j
    simp [twoRestartUnscaleState, twoRestartScaleState, hn0]
  · funext g
    simp [twoRestartUnscaleState, twoRestartScaleState, hn0]

/-- The precise regular domain on which the ordinary affine reconstruction
has exact two-block covariance. -/
def twoRestartAffineRegularDomain
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (n : ℕ) : Set (TwoRestartState r) :=
  {z | 1 ≤ n ∧
    canonicalResidualEnergy r (source.spectrumAt q)
      (generalSquaredWeightMap r (source.spectrumAt q)
        (twoRestartAffineChartToWeight source q
          (twoRestartScaleState source.restart_ge_two n z))) ≠ 0}

/-- The localized, exactly scaled affine reconstruction. -/
def twoRestartLocalAffineReconstruction
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) :
    TwoRestartLocalCoordinateReconstruction source q where
  reconstruct := fun n z ↦ twoRestartAffineChartToWeight source q
    (twoRestartScaleState source.restart_ge_two n z)
  coordinates := fun n w ↦ twoRestartUnscaleState source.restart_ge_two n
    (twoRestartAffineWeightToChart source q w)
  domain := twoRestartAffineRegularDomain source q
  index_pos := by intro n z hz; exact hz.1
  coordinates_reconstruct := by
    intro n z hz
    rw [twoRestartAffineWeightToChart_chartToWeight source hq]
    exact twoRestartUnscaleState_scaleState source.restart_ge_two hz.1 z
  return_reconstruct_coordinates := by
    intro n z hz
    let w := spectralExactSquaredWeightReturn source q
      (twoRestartAffineChartToWeight source q
        (twoRestartScaleState source.restart_ge_two n z))
    have hn1 : 1 ≤ n + 1 := by omega
    have hw : ∑ i, w i = 1 := by
      exact generalSquaredWeightMap_sum hz.2
    change twoRestartAffineChartToWeight source q
      (twoRestartScaleState source.restart_ge_two (n + 1)
        (twoRestartUnscaleState source.restart_ge_two (n + 1)
          (twoRestartAffineWeightToChart source q w))) = w
    rw [twoRestartScaleState_unscaleState source.restart_ge_two hn1]
    exact twoRestartAffineChartToWeight_weightToChart source hq hw

/-- The pivot core weight is a visible coordinate of the affine
reconstruction. It is independent of the tail index because the scaling fixes the recovery coordinate `A`. -/
theorem twoRestartLocalAffineReconstruction_visible_weight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (n : ℕ) (z : TwoRestartState r) :
    (twoRestartLocalAffineReconstruction source hq).reconstruct n z
        (spectralCoreSpectrumIndex (0 : Fin (r + 2))) =
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot q
        (scalarHopfStateA z) 0 := by
  change twoRestartAffineChartToUncastWeight source q
      (twoRestartScaleState source.restart_ge_two n z)
        (Fin.castAdd 2 (0 : Fin (r + 2))) = _
  change twoRestartAffineCoreWeight source q
      (twoRestartScaleState source.restart_ge_two n z) 0 = _
  rw [twoRestartAffineCoreWeight_zero]
  simp [twoRestartScaleState, twoRestartPhasePWeight]

/-- Caller-ready exact covariance for the ordinary affine chart on its
concrete nonsingular domain. -/
theorem twoRestartLocalAffineReconstruction_exact_covariance
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {n : ℕ} {z : TwoRestartState r}
    (hz : z ∈ twoRestartAffineRegularDomain source q n) :
    spectralExactSquaredWeightReturn source q
        ((twoRestartLocalAffineReconstruction source hq).reconstruct n z) =
      (twoRestartLocalAffineReconstruction source hq).reconstruct (n + 1)
        (z + (n : ℝ)⁻¹ •
            scalarHopfLeadingField source.restart_ge_two
              source.P source.Q source.C0 source.germ (q, z) +
          ((n : ℝ) ^ 2)⁻¹ •
            (twoRestartLocalAffineReconstruction source hq).remainder n z) :=
  (twoRestartLocalAffineReconstruction source hq).exactReturn_reconstruct_eq hz

end

end ProofProject
