module

public import ProofProject.SixNodeFiveNodeMovingConormalSignTransfer
public import ProofProject.SixNodeCompletionClusterRecovery
public import ProofProject.SixNodeCompletionIntermediateRoots
public import ProofProject.FiveNodeActualFaceDrift

@[expose] public section


/-!
# Canonical fixed-pair data at a six-node completion cluster

At most the two recovered-quadratic root coordinates can vanish at a
six-node completion cluster. Four positive support coordinates therefore
remain, which is enough to keep both consecutive cubic moment systems
regular. This module gives the exact limiting cubics, energy, root pair,
and fixed-sheet identity needed by the endpoint incidence.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A six-node completion cluster remains in the closed probability
simplex. -/
theorem sixNodeCompletion_cluster_mem_stdSimplex
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {w : Fin 6 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    w ∈ stdSimplex ℝ (Fin 6) := by
  obtain ⟨phi, _hphi, hwSub⟩ := hw.tendsto_subseq
  apply (isCompact_stdSimplex ℝ (Fin 6)).isClosed.mem_of_tendsto hwSub
  exact Eventually.of_forall fun n ↦
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) (phi n)

/-- Three positive coordinates `0`, `5`, and one of `1,2` keep the cubic
moment system nonsingular. -/
theorem finiteMomentGram_three_det_ne_zero_of_sixNode_endpointPattern
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 ≤ w i)
    (h0 : w 0 ≠ 0) (h5 : w 5 ≠ 0)
    (hlower : w 1 ≠ 0 ∨ w 2 ≠ 0) :
    (finiteMomentGram 3 lam w).det ≠ 0 := by
  have hpos (i : Fin 6) (hi : w i ≠ 0) : 0 < w i :=
    lt_of_le_of_ne (hw i) (Ne.symm hi)
  rcases hlower with h1 | h2
  · let node : Fin 3 → Fin 6 := ![0, 1, 5]
    apply finiteMomentGram_det_ne_zero_of_positive_subsystem lam w node
    · apply hlam.comp
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [node] at hij ⊢
    · exact hw
    · intro j
      fin_cases j
      · exact hpos 0 h0
      · exact hpos 1 h1
      · exact hpos 5 h5
  · let node : Fin 3 → Fin 6 := ![0, 2, 5]
    apply finiteMomentGram_det_ne_zero_of_positive_subsystem lam w node
    · apply hlam.comp
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [node] at hij ⊢
    · exact hw
    · intro j
      fin_cases j
      · exact hpos 0 h0
      · exact hpos 2 h2
      · exact hpos 5 h5

/-- Algebraic regularity and exact limiting data at a completion cluster. -/
structure SixNodeCompletionClusterFixedPairData
    (mu w : Fin 6 → ℝ) (P Q : ℝ[X]) (H : ℝ) : Type where
  lowerRoot : ℝ
  upperRoot : ℝ
  lowerRoot_mem : lowerRoot ∈ Icc (mu 1) (mu 2)
  upperRoot_mem : upperRoot ∈ Icc (mu 3) (mu 4)
  zero_iff : ∀ i, w i = 0 ↔ mu i = lowerRoot ∨ mu i = upperRoot
  weight_nonneg : ∀ i, 0 ≤ w i
  weight_sum : ∑ i, w i = 1
  det_ne : (finiteMomentGram 3 mu w).det ≠ 0
  cubic_eq : sixNodeCanonicalCubic mu w = P
  energy_eq : threeStepWeightEnergy mu w = H
  raw_det_ne :
    (finiteMomentGram 3 mu
      (threeStepUnnormalizedNextWeight mu w)).det ≠ 0
  next_det_ne :
    (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0
  next_cubic_eq :
    sixNodeCanonicalCubic mu (threeStepWeightMap mu w) = Q
  next_energy_pos :
    0 < threeStepWeightEnergy mu (threeStepWeightMap mu w)
  recovered_eq :
    sixNodeExplicitRecoveredQuadratic mu w =
      (X - C lowerRoot) * (X - C upperRoot)
  fixedSheet :
    sixNodeCanonicalCubic mu w *
        sixNodeCanonicalCubic mu (threeStepWeightMap mu w) =
      sixNodeNodalPolynomial mu + C (threeStepWeightEnergy mu w)

/-- The raw squared-weight partner and its normalized version have the same
canonical monic cubic under the exact denominator hypotheses. -/
theorem threeStepWeightPolynomial_unnormalizedNext_eq_normalized_of_regular
    {lam w : Fin 6 → ℝ}
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam w)).det ≠ 0) :
    threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w) := by
  let raw := threeStepUnnormalizedNextWeight lam w
  let next := threeStepWeightMap lam w
  let H := threeStepWeightEnergy lam w
  have hscale (i : Fin 6) : raw i = H * next i := by
    dsimp [raw, next, H, threeStepUnnormalizedNextWeight,
      threeStepWeightMap]
    rw [threeStepWeightPolynomial_eval]
    change w i * threeStepWeightEval lam w (lam i) ^ 2 =
      threeStepWeightEnergy lam w *
        (w i * threeStepWeightEval lam w (lam i) ^ 2 /
          threeStepWeightEnergy lam w)
    rw [mul_comm (threeStepWeightEnergy lam w),
      div_mul_cancel₀ _ hH]
  have horth (j : Fin 3) :
      ∑ i : Fin 6, raw i *
          generalMonicEval 3 (generalMonicCoefficients 3 lam next) (lam i) *
            lam i ^ (j : ℕ) = 0 := by
    calc
      _ = H * ∑ i : Fin 6, next i *
          generalMonicEval 3 (generalMonicCoefficients 3 lam next) (lam i) *
            lam i ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hscale]
        ring
      _ = 0 := by
        rw [generalMonicCoefficients_orthogonal 3 lam next hdetNext j]
        ring
  have hcoeff : generalMonicCoefficients 3 lam raw =
      generalMonicCoefficients 3 lam next :=
    (generalMonicCoefficients_eq_of_orthogonal hdetRaw horth).symm
  simpa [raw, next, threeStepWeightPolynomial,
    threeStepLimitPolynomial, sixNodeCanonicalCubic, hcoeff]

/-- Every six-node completion cluster supplies the preceding exact regular
fixed-pair package. -/
theorem sixNodeCompletion_cluster_fixedPairRegularData
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {w : Fin 6 → ℝ}
    (hwCluster : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    Nonempty (SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam data hcard) w
      (threeStepLimitPolynomial data.cEven)
      (threeStepLimitPolynomial data.cOdd) data.energy) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  let H := data.energy
  let raw := threeStepUnnormalizedNextWeight mu w
  let next := threeStepWeightMap mu w
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hsimplex := sixNodeCompletion_cluster_mem_stdSimplex
    hlam hnonzero data hcard hwCluster
  obtain ⟨kcoef, hrecover, rho, hrho, sigma, hsigma, hkfactor⟩ :=
    data.ordered_sixNode_cluster_quadratic_recovery
      hlam hblock hnonzero hcard hwCluster
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have h01 : mu 0 < mu 1 := hstrict (by decide)
  have h12 : mu 1 < mu 2 := hstrict (by decide)
  have h23 : mu 2 < mu 3 := hstrict (by decide)
  have h34 : mu 3 < mu 4 := hstrict (by decide)
  have h45 : mu 4 < mu 5 := hstrict (by decide)
  have hPeven (i : Fin 6) :
      threeStepLimitEval data.cEven (mu i) ≠ 0 := by
    simpa [mu] using data.ordered_even_eval_ne_zero hlam hcard i
  have hzero : ∀ i : Fin 6,
      w i = 0 ↔ mu i = rho ∨ mu i = sigma := by
    intro i
    constructor
    · intro hwi
      have hi := hrecover i
      rw [hwi, zero_mul] at hi
      have hquadratic : generalMonicEval 2 kcoef (mu i) = 0 := by
        apply (mul_eq_zero.mp hi.symm).resolve_left
        exact mul_ne_zero data.energy_pos.ne'
          (sixNode_nodalWeight_ne_zero hmu i)
      have heval := congrArg (fun R : ℝ[X] ↦ R.eval (mu i)) hkfactor
      simp only [sixNodeRecoveredQuadratic_eval, eval_mul, eval_sub,
        eval_X, eval_C] at heval
      rw [hquadratic] at heval
      rcases mul_eq_zero.mp heval.symm with hleft | hright
      · exact Or.inl (sub_eq_zero.mp hleft)
      · exact Or.inr (sub_eq_zero.mp hright)
    · intro hroot
      have hquadratic : generalMonicEval 2 kcoef (mu i) = 0 := by
        have heval := congrArg (fun R : ℝ[X] ↦ R.eval (mu i)) hkfactor
        simp only [sixNodeRecoveredQuadratic_eval, eval_mul, eval_sub,
          eval_X, eval_C] at heval
        rcases hroot with hleft | hright
        · calc
            generalMonicEval 2 kcoef (mu i) =
                (mu i - rho) * (mu i - sigma) := heval
            _ = 0 := by rw [hleft, sub_self, zero_mul]
        · calc
            generalMonicEval 2 kcoef (mu i) =
                (mu i - rho) * (mu i - sigma) := heval
            _ = 0 := by rw [hright, sub_self, mul_zero]
      have hi := hrecover i
      rw [hquadratic, mul_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_right (hPeven i)
  have h0ne : w 0 ≠ 0 := by
    intro hw0
    rcases (hzero 0).mp hw0 with h0rho | h0sigma
    · exact (h01.trans_le hrho.1).ne h0rho
    · exact (h01.trans (h12.trans (h23.trans_le hsigma.1))).ne h0sigma
  have h5ne : w 5 ≠ 0 := by
    intro hw5
    rcases (hzero 5).mp hw5 with h5rho | h5sigma
    · exact (hrho.2.trans_lt (h23.trans (h34.trans h45))).ne' h5rho
    · exact (hsigma.2.trans_lt h45).ne' h5sigma
  have hlower : w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_cases h1 : w 1 = 0
    · right
      intro h2
      rcases (hzero 1).mp h1 with h1rho | h1sigma
      · rcases (hzero 2).mp h2 with h2rho | h2sigma
        · exact h12.ne (h1rho.trans h2rho.symm)
        · exact (h23.trans_le hsigma.1).ne h2sigma
      · exact (h12.trans (h23.trans_le hsigma.1)).ne h1sigma
    · exact Or.inl h1
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_sixNode_endpointPattern
      hmu hsimplex.1 h0ne h5ne hlower
  obtain ⟨phi, hphi, hwSub⟩ := hwCluster.tendsto_subseq
  have hcoeffAt : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu
        ((orderedCompletionRetraction hlam data hcard) (phi n))) atTop
      (nhds (generalMonicCoefficients 3 mu w)) := by
    exact (contDiffAt_generalMonicCoefficients_three mu hdet).continuousAt.tendsto.comp
      hwSub
  have hcoeffLim : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu
        ((orderedCompletionRetraction hlam data hcard) (phi n))) atTop
      (nhds data.cEven) := by
    simpa [Function.comp_def] using
      (data.ordered_retraction_coefficients_tendsto_even
        hlam hblock hcard).comp hphi.tendsto_atTop
  have hcoeff : generalMonicCoefficients 3 mu w = data.cEven :=
    tendsto_nhds_unique hcoeffAt hcoeffLim
  have hcubic : sixNodeCanonicalCubic mu w = P := by
    simp [sixNodeCanonicalCubic, threeStepWeightPolynomial,
      P, threeStepLimitPolynomial, hcoeff]
  have henergyAt : Tendsto
      (fun n ↦ threeStepWeightEnergy mu
        ((orderedCompletionRetraction hlam data hcard) (phi n))) atTop
      (nhds (threeStepWeightEnergy mu w)) := by
    exact (contDiffAt_threeStepWeightEnergy mu hdet).continuousAt.tendsto.comp
      hwSub
  have henergyLim : Tendsto
      (fun n ↦ threeStepWeightEnergy mu
        ((orderedCompletionRetraction hlam data hcard) (phi n))) atTop
      (nhds data.energy) := by
    simpa [Function.comp_def] using
      (data.ordered_retraction_weightEnergy_tendsto
        hlam hblock hcard).comp hphi.tendsto_atTop
  have henergy : threeStepWeightEnergy mu w = H := by
    simpa [H] using tendsto_nhds_unique henergyAt henergyLim
  have hHpos : 0 < threeStepWeightEnergy mu w := by
    rw [henergy]
    exact data.energy_pos
  have hPeval (i : Fin 6) : threeStepWeightEval mu w (mu i) ≠ 0 := by
    rw [← sixNodeCanonicalCubic_eval, hcubic]
    simpa [P, threeStepLimitPolynomial_eval] using
      data.ordered_even_eval_ne_zero hlam hcard i
  have hrawNonneg (i : Fin 6) : 0 ≤ raw i := by
    dsimp [raw, threeStepUnnormalizedNextWeight]
    exact mul_nonneg (hsimplex.1 i) (sq_nonneg _)
  have hrawPos (i : Fin 6) (hi : w i ≠ 0) : 0 < raw i := by
    dsimp [raw, threeStepUnnormalizedNextWeight]
    exact mul_pos (lt_of_le_of_ne (hsimplex.1 i) (Ne.symm hi))
      (sq_pos_of_ne_zero (by
        simpa [threeStepWeightPolynomial_eval] using hPeval i))
  have hrawDet : (finiteMomentGram 3 mu raw).det ≠ 0 := by
    apply finiteMomentGram_three_det_ne_zero_of_sixNode_endpointPattern
      hmu hrawNonneg (ne_of_gt (hrawPos 0 h0ne))
        (ne_of_gt (hrawPos 5 h5ne))
    rcases hlower with h1 | h2
    · exact Or.inl (ne_of_gt (hrawPos 1 h1))
    · exact Or.inr (ne_of_gt (hrawPos 2 h2))
  have hnextNonneg (i : Fin 6) : 0 ≤ next i := by
    dsimp [next, threeStepWeightMap]
    exact div_nonneg (mul_nonneg (hsimplex.1 i) (sq_nonneg _)) hHpos.le
  have hnextPos (i : Fin 6) (hi : w i ≠ 0) : 0 < next i := by
    exact threeStepWeightMap_pos
      (lt_of_le_of_ne (hsimplex.1 i) (Ne.symm hi)) (hPeval i) hHpos
  have hnextDet : (finiteMomentGram 3 mu next).det ≠ 0 := by
    apply finiteMomentGram_three_det_ne_zero_of_sixNode_endpointPattern
      hmu hnextNonneg (ne_of_gt (hnextPos 0 h0ne))
        (ne_of_gt (hnextPos 5 h5ne))
    rcases hlower with h1 | h2
    · exact Or.inl (ne_of_gt (hnextPos 1 h1))
    · exact Or.inr (ne_of_gt (hnextPos 2 h2))
  have hmapSub : Tendsto
      (fun n ↦ threeStepWeightMap mu
        ((orderedCompletionRetraction hlam data hcard) (phi n))) atTop
      (nhds next) := by
    change Tendsto
      ((fun v ↦ threeStepWeightMap mu v) ∘
        ((orderedCompletionRetraction hlam data hcard) ∘ phi))
      atTop (nhds (threeStepWeightMap mu w))
    exact
      (contDiffAt_threeStepWeightMap mu hdet hHpos.ne').continuousAt.tendsto.comp
        hwSub
  have hnextCoeffAt : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu
        (threeStepWeightMap mu
          ((orderedCompletionRetraction hlam data hcard) (phi n)))) atTop
      (nhds (generalMonicCoefficients 3 mu next)) := by
    exact (contDiffAt_generalMonicCoefficients_three mu hnextDet).continuousAt.tendsto.comp
      hmapSub
  have hnextCoeffLim : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu
        (threeStepWeightMap mu
          ((orderedCompletionRetraction hlam data hcard) (phi n)))) atTop
      (nhds data.cOdd) := by
    simpa [Function.comp_def] using
      (data.ordered_retraction_map_coefficients_tendsto_odd
        hlam hblock hcard).comp hphi.tendsto_atTop
  have hnextCoeff : generalMonicCoefficients 3 mu next = data.cOdd :=
    tendsto_nhds_unique hnextCoeffAt hnextCoeffLim
  have hnextCubic : sixNodeCanonicalCubic mu next = Q := by
    simp [sixNodeCanonicalCubic, threeStepWeightPolynomial,
      Q, threeStepLimitPolynomial, hnextCoeff]
  have hQeval (i : Fin 6) : threeStepWeightEval mu next (mu i) ≠ 0 := by
    rw [← sixNodeCanonicalCubic_eval, hnextCubic]
    simpa [Q, threeStepLimitPolynomial_eval] using
      data.ordered_odd_eval_ne_zero hlam hcard i
  have hnextEnergy : 0 < threeStepWeightEnergy mu next := by
    unfold threeStepWeightEnergy cubicMonicEnergy
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (hnextNonneg i) (sq_nonneg _)
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      exact mul_pos (hnextPos 0 h0ne) (sq_pos_of_ne_zero (hQeval 0))
  let phase : SixNodeFactorPhase mu := {
    weight := w
    cubic := P
    secondKind := sixNodeRecoveredQuadratic kcoef
    energy := H
    cubic_monic := threeStepLimitPolynomial_isMonicOfDegree data.cEven
    secondKind_monic := sixNodeRecoveredQuadratic_isMonicOfDegree kcoef
    energy_ne := data.energy_pos.ne'
    recovery := by
      intro i
      simpa [P, H, threeStepLimitPolynomial_eval] using hrecover i }
  have hphase : IsSixNodeCanonicalFactorPhase mu w phase := by
    exact ⟨rfl, by simpa [phase] using hcubic.symm,
      by simpa [phase] using henergy.symm⟩
  have hK : sixNodeExplicitRecoveredQuadratic mu w =
      (X - C rho) * (X - C sigma) := by
    rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind hmu hphase]
    simpa [phase] using hkfactor
  have hfixedLimit : P * Q = sixNodeNodalPolynomial mu + C H := by
    apply sixNode_fixedSheet_of_product_at_nodes hmu
      (threeStepLimitPolynomial_isMonicOfDegree data.cEven)
      (threeStepLimitPolynomial_isMonicOfDegree data.cOdd)
    intro i
    simpa [P, Q, H, mu, threeStepLimitPolynomial_eval] using
      data.ordered_completion_equation hlam hcard i
  have hfixed : sixNodeCanonicalCubic mu w *
        sixNodeCanonicalCubic mu next =
      sixNodeNodalPolynomial mu + C (threeStepWeightEnergy mu w) := by
    simpa [hcubic, hnextCubic, henergy] using hfixedLimit
  exact ⟨{
    lowerRoot := rho
    upperRoot := sigma
    lowerRoot_mem := by simpa [mu] using hrho
    upperRoot_mem := by simpa [mu] using hsigma
    zero_iff := hzero
    weight_nonneg := hsimplex.1
    weight_sum := hsimplex.2
    det_ne := hdet
    cubic_eq := hcubic
    energy_eq := henergy
    raw_det_ne := by simpa [raw] using hrawDet
    next_det_ne := by simpa [next] using hnextDet
    next_cubic_eq := by simpa [next] using hnextCubic
    next_energy_pos := by simpa [next] using hnextEnergy
    recovered_eq := hK
    fixedSheet := by simpa [next] using hfixed }⟩

end

end ProofProject
