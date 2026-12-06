module

public import RestartedCG.SupportedWeightReturnStatement
public import RestartedCG.DistinctSpectralBridge
public import ProofProject.CanonicalTranslation
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

private theorem supportedWeightPhaseRegularity {ι : Type*} [Fintype ι]
    (s : ℕ) (lam w : ι → ℝ) (hs : 0 < s) (hlam : Function.Injective lam)
    (hpos : ∀ i, 0 < lam i) (hw : ∀ i, 0 ≤ w i)
    (e : Fin (s + 1) ↪ ι) (he : ∀ j, 0 < w (e j)) :
    SupportedWeightPhaseRegularity s lam w := by
  let node (j : Fin s) := e (Fin.castSucc j)
  have hGram : (finiteMomentGram s lam w).PosDef :=
    finiteMomentGram_posDef_of_positive_subsystem lam w node
      (hlam.comp (e.injective.comp (Fin.castSucc_injective s))) hw (fun j ↦ he (Fin.castSucc j))
  have hdet := hGram.det_pos
  let P := canonicalMonicPolynomial s lam w
  have hP : IsMonicOfDegree P s :=
    generalMonicPolynomial_isMonicOfDegree hs (generalMonicCoefficients s lam w)
  have horth (j : Fin s) : (∑ i, w i * P.eval (lam i) * lam i ^ (j : ℕ)) = 0 := by
    simpa only [P, canonicalMonicPolynomial_eval] using
      generalMonicCoefficients_orthogonal s lam w hdet.ne' j
  have hEval : ∃ j, P.eval (lam (e j)) ≠ 0 := by
    by_contra! hz
    exact hP.ne_zero (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      P (hlam.comp e.injective) hz (by rw [hP.natDegree_eq]; simp))
  obtain ⟨j, hj⟩ := hEval
  have hH : 0 < canonicalMonicEnergy s lam w := by
    unfold canonicalMonicEnergy
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))
      ⟨e j, Finset.mem_univ _, mul_pos (he j) (sq_pos_of_ne_zero hj)⟩
  have hsign := positiveNodeMonicSign s lam w P hP.monic hP.natDegree_eq hpos hw horth hH
  have hzero : P.eval 0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsign
    exact (lt_irrefl 0) hsign
  have hR : (canonicalResidualPolynomial s lam w).eval (lam (e j)) ≠ 0 := by
    rw [canonicalResidualPolynomial_eval, ← canonicalMonicPolynomial_eval]
    exact mul_ne_zero (inv_ne_zero hzero) hj
  have hE : 0 < canonicalResidualEnergy s lam w := by
    unfold canonicalResidualEnergy
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))
      ⟨e j, Finset.mem_univ _, mul_pos (he j) (sq_pos_of_ne_zero hR)⟩
  exact ⟨hGram, hdet, hP.monic, hP.natDegree_eq, hsign, hH, hE,
    generalSquaredWeightMap_eq_generalMonicSquaredWeightMap s lam w hzero,
    analyticAt_canonicalMonicEnergy s lam hdet.ne',
    analyticAt_generalSquaredWeightMap s lam hdet.ne' hzero hE.ne'⟩

theorem supportedWeightReturnRegularity.{u} : SupportedWeightReturnRegularity.{u} := by
  intro ι _ s lam w hs hlam hlamPos hw _ hwSupport T hTSupp
  obtain ⟨e, he⟩ := hwSupport
  obtain ⟨e', he'⟩ := hTSupp
  have hPhase := supportedWeightPhaseRegularity s lam w hs hlam hlamPos hw e he
  have hT := generalSquaredWeightMap_nonneg hw hPhase.residual_energy_pos.le
  have hPhase' := supportedWeightPhaseRegularity s lam (T w) hs hlam hlamPos hT e' he'
  have hTT := generalSquaredWeightMap_nonneg hT hPhase'.residual_energy_pos.le
  have hAnalytic : AnalyticAt ℝ (T ∘ T) w :=
    hPhase'.map_analytic.comp hPhase.map_analytic
  refine ⟨hPhase, hPhase', hT, generalSquaredWeightMap_sum hPhase.residual_energy_pos.ne',
    hTT, generalSquaredWeightMap_sum hPhase'.residual_energy_pos.ne',
    hAnalytic, hAnalytic.contDiffAt, ?_⟩
  let H := canonicalMonicEnergy s lam
  let ε := min (H w) (H (T w)) / 2
  have hmin : 0 < min (H w) (H (T w)) :=
    lt_min hPhase.monic_energy_pos hPhase'.monic_energy_pos
  have hε : 0 < ε := half_pos hmin
  have hlt : ε < min (H w) (H (T w)) := half_lt_self hmin
  have hcont : ContinuousAt H w := hPhase.monic_energy_analytic.continuousAt
  have hcont' : ContinuousAt (H ∘ T) w :=
    hPhase'.monic_energy_analytic.continuousAt.comp hPhase.map_analytic.continuousAt
  have hnear : ∀ᶠ v in 𝓝 w, ε < H v :=
    hcont.eventually (Ioi_mem_nhds (hlt.trans_le (min_le_left _ _)))
  have hnear' : ∀ᶠ v in 𝓝 w, ε < H (T v) :=
    hcont'.eventually (Ioi_mem_nhds (hlt.trans_le (min_le_right _ _)))
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hnear, hnear'] with v hv hv'
  exact ⟨hv.le, hv'.le⟩

/-- Regularity at one phase follows from its own positive support. -/
theorem canonicalSupportedSinglePhase {ι : Type*} [Fintype ι]
    (s : ℕ) (lam w : ι → ℝ) (hs : 0 < s) (hlam : Function.Injective lam)
    (hpos : ∀ i, 0 < lam i) (hw : ∀ i, 0 ≤ w i)
    (e : Fin (s + 1) ↪ ι) (he : ∀ j, 0 < w (e j)) :
    SupportedWeightPhaseRegularity s lam w :=
  supportedWeightPhaseRegularity s lam w hs hlam hpos hw e he

end RestartedCG
