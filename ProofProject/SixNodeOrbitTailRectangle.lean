module

public import ProofProject.EventualClusterNeighborhood
public import ProofProject.SixNodeSignedCycleRootRectangle
public import ProofProject.SixNodeSmoothRecoveredCoordinates

@[expose] public section


/-!
# Eventual six-node signs and root rectangles along an orbit

An orbit whose coordinates are nonzero at every finite time can nevertheless
approach a proper face of the simplex.  Accordingly, finite-time regularity
does not imply that an omega point has six active coordinates.

The precise extra hypothesis used here is only the existence of one fully
active *even* sequential cluster point.  This is enough: cubic coefficients
converge on the whole even parity, so every even cluster point has the same
canonical cubic.  The fully active reference cluster and its signed omega
two-cycle determine the strict fixed-sheet signs of that cubic.  Continuity
at all omega points and `EventualClusterNeighborhood` then put the entire
even tail in the strict sign region.  At finite times, the all-nonzero orbit
hypothesis makes the explicit canonical recovery positive, yielding strict
second-kind root rectangles.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set Polynomial

/-- Every even sequential cluster point has nonsingular degree-three moment
Gram matrix. -/
theorem threeStepOrbit_evenCluster_det_ne_zero
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {u : Fin 6 → ℝ}
    (huCluster : u ∈ sequentialClusterSet (fun n ↦ y (2 * n))) :
    (finiteMomentGram 3 lam (spectralWeight u)).det ≠ 0 := by
  rcases huCluster with ⟨phi, hphi, hu⟩
  have hphiEven : StrictMono (fun n ↦ 2 * phi n) :=
    hphi.const_mul (by omega : 0 < 2)
  have huUnit : ∑ i, u i ^ 2 = 1 := by
    apply sum_sq_eq_one_of_tendsto (z := fun n ↦ y (2 * phi n))
    · intro n
      exact isThreeStepSpectralBlock_source_unit (hblock (2 * phi n))
    · exact hu
  have huNot := threeStepOrbit_cluster_not_atMostThree hblock hphiEven hu
  exact finiteMomentGram_three_det_ne_zero_of_not_atMostThree huUnit huNot

/-- The global even coefficient limit is also the canonical coefficient
vector at each even sequential cluster point. -/
theorem threeStepOrbit_evenCluster_coefficients_eq_limit
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven : Fin 3 → ℝ}
    (hcEven : Tendsto
      (fun n ↦ threeStepCoefficients lam (y (2 * n)))
      atTop (nhds cEven))
    {u : Fin 6 → ℝ}
    (huCluster : u ∈ sequentialClusterSet (fun n ↦ y (2 * n))) :
    threeStepCoefficients lam u = cEven := by
  rcases huCluster with ⟨phi, hphi, hu⟩
  have huDet : (finiteMomentGram 3 lam (spectralWeight u)).det ≠ 0 :=
    threeStepOrbit_evenCluster_det_ne_zero hblock ⟨phi, hphi, hu⟩
  have huCoeff : Tendsto
      (fun n ↦ threeStepCoefficients lam (y (2 * phi n)))
      atTop (nhds (threeStepCoefficients lam u)) := by
    simpa [threeStepCoefficients, Function.comp_def] using
      ((continuousAt_generalMonicCoefficients_spectralWeight 3 lam huDet).tendsto.comp hu)
  exact tendsto_nhds_unique huCoeff (hcEven.comp hphi.tendsto_atTop)

/-- A fully active even omega point has the strict fixed-sheet cubic signs.
The positive product orientation is obtained from the two signed omega-cycle
equations, not from the squared-weight return. -/
theorem threeStepOrbit_fullActiveEvenCluster_cubicSigns
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {u : Fin 6 → ℝ}
    (huCluster : u ∈ sequentialClusterSet (fun n ↦ y (2 * n)))
    (huActive : ∀ i : Fin 6, u i ≠ 0) :
    SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (spectralWeight u)) := by
  rcases huCluster with ⟨phi, hphi, hu⟩
  have hphiEven : StrictMono (fun n ↦ 2 * phi n) :=
    hphi.const_mul (by omega : 0 < 2)
  let z := threeStepSignedMap lam u
  have hcycle :
      Tendsto (fun n ↦ y (2 * phi n + 1)) atTop (nhds z) ∧
        threeStepSignedMap lam z = u := by
    simpa [z] using threeStepOrbit_cluster_is_twoCycle hblock hphiEven hu
  have hzActive : ∀ i : Fin 6, z i ≠ 0 := by
    intro i hzi
    have hi := congrFun hcycle.2 i
    change -(threeStepEval lam z (lam i) * z i) /
      Real.sqrt (threeStepEnergy lam z) = u i at hi
    rw [hzi] at hi
    simp at hi
    exact huActive i hi.symm
  have hwu : ∀ i : Fin 6, 0 < spectralWeight u i := by
    intro i
    exact sq_pos_of_ne_zero (huActive i)
  have hwz : ∀ i : Fin 6, 0 < spectralWeight z i := by
    intro i
    exact sq_pos_of_ne_zero (hzActive i)
  have huH : 0 < threeStepEnergy lam u := by
    simpa using
      (sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hwu)
  have hzH : 0 < threeStepEnergy lam z := by
    simpa using
      (sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hwz)
  obtain ⟨phaseU, hphaseU⟩ :=
    exists_sixNodeCanonicalFactorPhase hord.injective hwu
  obtain ⟨phaseZ, hphaseZ⟩ :=
    exists_sixNodeCanonicalFactorPhase hord.injective hwz
  let C := Real.sqrt (threeStepEnergy lam u) *
    Real.sqrt (threeStepEnergy lam z)
  have hC : 0 < C := mul_pos (Real.sqrt_pos.2 huH) (Real.sqrt_pos.2 hzH)
  have hprod : ∀ i : Fin 6,
      phaseU.cubic.eval (lam i) * phaseZ.cubic.eval (lam i) = C := by
    intro i
    rw [hphaseU.cubic_eq, hphaseZ.cubic_eq,
      sixNodeCanonicalCubic_eval, sixNodeCanonicalCubic_eval,
      threeStepWeightEval_spectralWeight, threeStepWeightEval_spectralWeight]
    exact threeStepSignedMap_twoCycle_product_eq_on_active
      huH hzH rfl hcycle.2.symm (huActive i)
  have hsigns :=
    positiveCanonicalSixNodeFixedPair_cubicSigns_of_product_at_nodes
      hord hwu hwz hphaseU hphaseZ hC hprod
  simpa [hphaseU.cubic_eq] using hsigns.1

/-- One fully active even cluster point forces the same strict cubic signs at
every even cluster point, because the even cubic coefficients have one
global limit. -/
theorem threeStepOrbit_evenCluster_cubicSigns_of_exists_fullActive
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hfull : ∃ u ∈ sequentialClusterSet (fun n ↦ y (2 * n)),
      ∀ i : Fin 6, u i ≠ 0) :
    ∀ u ∈ sequentialClusterSet (fun n ↦ y (2 * n)),
      SixNodeFixedSheetCubicSigns lam
        (sixNodeCanonicalCubic lam (spectralWeight u)) := by
  obtain ⟨cEven, cOdd, hcEven, hcOdd⟩ :=
    threeStepOrbit_coefficients_converge_by_parity hblock
  obtain ⟨uRef, huRefCluster, huRefActive⟩ := hfull
  have huRefSigns := threeStepOrbit_fullActiveEvenCluster_cubicSigns
    hord hblock huRefCluster huRefActive
  have huRefCoeff := threeStepOrbit_evenCluster_coefficients_eq_limit
    hblock hcEven huRefCluster
  intro u huCluster
  have huCoeff := threeStepOrbit_evenCluster_coefficients_eq_limit
    hblock hcEven huCluster
  have hcoeff : generalMonicCoefficients 3 lam (spectralWeight u) =
      generalMonicCoefficients 3 lam (spectralWeight uRef) := by
    simpa [threeStepCoefficients] using huCoeff.trans huRefCoeff.symm
  have hcubic : sixNodeCanonicalCubic lam (spectralWeight u) =
      sixNodeCanonicalCubic lam (spectralWeight uRef) := by
    unfold sixNodeCanonicalCubic
    rw [hcoeff]
  rw [hcubic]
  exact huRefSigns

/-- If every even cluster cubic has strict fixed-sheet signs, then the whole
even tail eventually has those signs.  The proof goes through
the interior of the sign set and `EventualClusterNeighborhood`; canonical
cubic evaluation need only be continuous at the nonsingular omega points. -/
theorem threeStepOrbit_even_eventually_cubicSigns_of_clusterSigns
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hclusterSigns : ∀ u ∈
      sequentialClusterSet (fun n ↦ y (2 * n)),
        SixNodeFixedSheetCubicSigns lam
          (sixNodeCanonicalCubic lam (spectralWeight u))) :
    ∀ᶠ n in atTop, SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (spectralWeight (y (2 * n)))) := by
  let SignStates : Set (Fin 6 → ℝ) :=
    {u | SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (spectralWeight u))}
  have hunitEven : ∀ n, ∑ i, y (2 * n) i ^ 2 = 1 := by
    intro n
    exact isThreeStepSpectralBlock_source_unit (hblock (2 * n))
  have hclusterInterior :
      sequentialClusterSet (fun n ↦ y (2 * n)) ⊆ interior SignStates := by
    intro u huCluster
    have huSigns := hclusterSigns u huCluster
    rcases huSigns with ⟨hu0, hu1, hu2, hu3, hu4, hu5⟩
    have huDet : (finiteMomentGram 3 lam (spectralWeight u)).det ≠ 0 :=
      threeStepOrbit_evenCluster_det_ne_zero hblock huCluster
    have h0 : ∀ᶠ v in nhds u, threeStepEval lam v (lam 0) < 0 :=
      (continuousAt_threeStepEval lam huDet (lam 0)).eventually_lt
        continuousAt_const (by simpa using hu0)
    have h1 : ∀ᶠ v in nhds u, 0 < threeStepEval lam v (lam 1) :=
      continuousAt_const.eventually_lt
        (continuousAt_threeStepEval lam huDet (lam 1)) (by simpa using hu1)
    have h2 : ∀ᶠ v in nhds u, 0 < threeStepEval lam v (lam 2) :=
      continuousAt_const.eventually_lt
        (continuousAt_threeStepEval lam huDet (lam 2)) (by simpa using hu2)
    have h3 : ∀ᶠ v in nhds u, threeStepEval lam v (lam 3) < 0 :=
      (continuousAt_threeStepEval lam huDet (lam 3)).eventually_lt
        continuousAt_const (by simpa using hu3)
    have h4 : ∀ᶠ v in nhds u, threeStepEval lam v (lam 4) < 0 :=
      (continuousAt_threeStepEval lam huDet (lam 4)).eventually_lt
        continuousAt_const (by simpa using hu4)
    have h5 : ∀ᶠ v in nhds u, 0 < threeStepEval lam v (lam 5) :=
      continuousAt_const.eventually_lt
        (continuousAt_threeStepEval lam huDet (lam 5)) (by simpa using hu5)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h0, h1, h2, h3, h4, h5] with v hv0 hv1 hv2 hv3 hv4 hv5
    change SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (spectralWeight v))
    simpa [SixNodeFixedSheetCubicSigns] using
      (⟨hv0, hv1, hv2, hv3, hv4, hv5⟩ :
      threeStepEval lam v (lam 0) < 0 ∧
        0 < threeStepEval lam v (lam 1) ∧
        0 < threeStepEval lam v (lam 2) ∧
        threeStepEval lam v (lam 3) < 0 ∧
        threeStepEval lam v (lam 4) < 0 ∧
        0 < threeStepEval lam v (lam 5))
  have hevent := unitSequence_eventually_mem_of_clusterSet_subset_interior
    hunitEven hclusterInterior
  simpa [SignStates] using hevent

/-- For a six-node orbit with all coordinates nonzero and a fully active limit
point of the even subsequence, the even cubics eventually have strict
fixed-sheet signs, and the *explicit* recovered quadratics have labelled
roots in the two separated open intervals. -/
theorem threeStepOrbit_even_eventually_strict_rootRectangles
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k, ∀ i : Fin 6, y k i ≠ 0)
    (hfull : ∃ u ∈ sequentialClusterSet (fun n ↦ y (2 * n)),
      ∀ i : Fin 6, u i ≠ 0) :
    ∀ᶠ n in atTop,
      SixNodeFixedSheetCubicSigns lam
          (sixNodeCanonicalCubic lam (spectralWeight (y (2 * n)))) ∧
        ∃ rho ∈ Ioo (lam 1) (lam 2),
          ∃ sigma ∈ Ioo (lam 3) (lam 4),
            sixNodeExplicitRecoveredQuadratic lam
                (spectralWeight (y (2 * n))) =
              (X - Polynomial.C rho) * (X - Polynomial.C sigma) := by
  have hclusterSigns :=
    threeStepOrbit_evenCluster_cubicSigns_of_exists_fullActive
      hord hblock hfull
  have hsignLate :=
    threeStepOrbit_even_eventually_cubicSigns_of_clusterSigns
      hblock hclusterSigns
  filter_upwards [hsignLate] with n hsign
  have hw : ∀ i : Fin 6, 0 < spectralWeight (y (2 * n)) i := by
    intro i
    exact sq_pos_of_ne_zero (hnonzero (2 * n) i)
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase hord.injective hw
  have hphaseSigns : SixNodeFixedSheetCubicSigns lam phase.cubic := by
    rw [hphase.cubic_eq]
    exact hsign
  obtain ⟨rho, hrho, sigma, hsigma, hfactor⟩ :=
    hphase.exists_secondKind_rootRectangle hord hw hphaseSigns
  refine ⟨hsign, rho, hrho, sigma, hsigma, ?_⟩
  calc
    sixNodeExplicitRecoveredQuadratic lam (spectralWeight (y (2 * n))) =
        phase.secondKind :=
      sixNodeExplicitRecoveredQuadratic_eq_secondKind hord.injective hphase
    _ = (X - Polynomial.C rho) * (X - Polynomial.C sigma) := hfactor

/-- Closed-rectangle corollary matching the endpoint convention of the collision identities.
Under the present finite-time positivity hypotheses the stronger open
interval conclusion above is available. -/
theorem threeStepOrbit_even_eventually_closed_rootRectangles
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k, ∀ i : Fin 6, y k i ≠ 0)
    (hfull : ∃ u ∈ sequentialClusterSet (fun n ↦ y (2 * n)),
      ∀ i : Fin 6, u i ≠ 0) :
    ∀ᶠ n in atTop,
      SixNodeFixedSheetCubicSigns lam
          (sixNodeCanonicalCubic lam (spectralWeight (y (2 * n)))) ∧
        ∃ rho ∈ Icc (lam 1) (lam 2),
          ∃ sigma ∈ Icc (lam 3) (lam 4),
            sixNodeExplicitRecoveredQuadratic lam
                (spectralWeight (y (2 * n))) =
              (X - Polynomial.C rho) * (X - Polynomial.C sigma) := by
  filter_upwards [threeStepOrbit_even_eventually_strict_rootRectangles
      hord hblock hnonzero hfull] with n hn
  rcases hn with ⟨hsign, rho, hrho, sigma, hsigma, hfactor⟩
  exact ⟨hsign, rho, ⟨hrho.1.le, hrho.2.le⟩,
    sigma, ⟨hsigma.1.le, hsigma.2.le⟩, hfactor⟩

end

end ProofProject
