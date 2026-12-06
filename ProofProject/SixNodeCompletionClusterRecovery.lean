module

public import ProofProject.SixNodeCompletionLimitSigns

@[expose] public section


/-!
# Boundary-safe quadratic recovery at a six-node completion cluster

The completion retraction may approach the boundary of the probability
simplex.  At every cluster point, however, the limiting cubic moments still
recover a monic quadratic.  The fixed-sheet signs put its two roots in the
closed root rectangle.  This packages the endpoint information needed by the
neutral-cocycle corner exclusions without introducing a root chart along the
whole orbit.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A cluster point of a six-node completion retraction has an exact recovered
quadratic, and that quadratic factors in the endpoint-inclusive root
rectangle. -/
theorem ThreeStepCompletionData.ordered_sixNode_cluster_quadratic_recovery
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {w : Fin 6 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    ∃ k : Fin 2 → ℝ,
      (∀ i : Fin 6,
        w i * threeStepLimitEval data.cEven
            (orderedCompletionSpectrum hlam data hcard i) =
          data.energy *
            sixNodeNodalWeight
              (orderedCompletionSpectrum hlam data hcard) i *
            generalMonicEval 2 k
              (orderedCompletionSpectrum hlam data hcard i)) ∧
      ∃ rho ∈ Icc
          (orderedCompletionSpectrum hlam data hcard 1)
          (orderedCompletionSpectrum hlam data hcard 2),
        ∃ sigma ∈ Icc
          (orderedCompletionSpectrum hlam data hcard 3)
          (orderedCompletionSpectrum hlam data hcard 4),
          sixNodeRecoveredQuadratic k =
            (X - C rho) * (X - C sigma) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let r : ℕ → Fin 6 → ℝ := orderedCompletionRetraction hlam data hcard
  have hwSimplex : w ∈ stdSimplex ℝ (Fin 6) := by
    obtain ⟨phi, _hphi, hwSub⟩ := hw.tendsto_subseq
    apply (isCompact_stdSimplex ℝ (Fin 6)).isClosed.mem_of_tendsto hwSub
    exact Eventually.of_forall fun n ↦
      orderedCompletionRetraction_mem_stdSimplex_of_nonzero
        hlam hnonzero data hcard (by omega) (phi n)
  obtain ⟨psi, hpsi, hwFull⟩ :=
    orderedCompletionRetraction_mapClusterPt_fullWeight
      hlam hblock data hcard hw
  let wFull : ι → ℝ := orderedCompletionExtension hlam data hcard w
  have hc : Tendsto
      (fun n ↦ threeStepCoefficients lam (y (2 * psi n))) atTop
      (nhds data.cEven) := by
    simpa [Function.comp_def] using
      data.even_coefficients.comp hpsi.tendsto_atTop
  have horthFull : ∀ j : Fin 3,
      ∑ i : ι, wFull i * threeStepLimitEval data.cEven (lam i) *
        lam i ^ (j : ℕ) = 0 := by
    intro j
    let s : ℕ → ℝ := fun n ↦
      ∑ i : ι, spectralWeight (y (2 * psi n)) i *
        generalMonicEval 3
          (threeStepCoefficients lam (y (2 * psi n))) (lam i) *
        lam i ^ (j : ℕ)
    have hs : Tendsto s atTop
        (nhds (∑ i : ι, wFull i *
          threeStepLimitEval data.cEven (lam i) *
          lam i ^ (j : ℕ))) := by
      dsimp [s]
      apply tendsto_finsetSum
      intro i _
      exact ((tendsto_pi_nhds.1 hwFull i).mul
        (tendsto_threeStepLimitEval_of_coefficients hc (lam i))).mul
          tendsto_const_nhds
    have hsZero : Tendsto s atTop (nhds 0) := by
      have heq : s = fun _ ↦ 0 := by
        funext n
        exact isThreeStepSpectralBlock_orthogonal
          (hblock (2 * psi n)) j
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hs hsZero
  have henergyFull :
      ∑ i : ι, wFull i *
        threeStepLimitEval data.cEven (lam i) ^ 2 = data.energy := by
    let s : ℕ → ℝ := fun n ↦
      ∑ i : ι, spectralWeight (y (2 * psi n)) i *
        generalMonicEval 3
          (threeStepCoefficients lam (y (2 * psi n))) (lam i) ^ 2
    have hs : Tendsto s atTop
        (nhds (∑ i : ι, wFull i *
          threeStepLimitEval data.cEven (lam i) ^ 2)) := by
      dsimp [s]
      apply tendsto_finsetSum
      intro i _
      exact (tendsto_pi_nhds.1 hwFull i).mul
        ((tendsto_threeStepLimitEval_of_coefficients hc (lam i)).pow 2)
    have hsEnergy : Tendsto s atTop (nhds data.energy) := by
      have hdata := data.energy_tendsto.comp
        (hpsi.const_mul (by omega : 0 < 2)).tendsto_atTop
      have heq : s = fun n ↦ threeStepOrbitEnergy lam y (2 * psi n) := by
        funext n
        rfl
      rw [heq]
      change Tendsto (fun n ↦ threeStepOrbitEnergy lam y (2 * psi n))
        atTop (nhds data.energy) at hdata
      exact hdata
    exact tendsto_nhds_unique hs hsEnergy
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono hlam data hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 6, w i * generalMonicEval 3 data.cEven (mu i) *
        mu i ^ (j : ℕ) = 0 := by
    intro j
    have hsum := sum_orderedCompletionExtension_mul
      hlam data hcard w
      (fun i ↦ threeStepLimitEval data.cEven (lam i) *
        lam i ^ (j : ℕ))
    calc
      ∑ i : Fin 6, w i * generalMonicEval 3 data.cEven (mu i) *
          mu i ^ (j : ℕ) =
          ∑ i : Fin 6, w i *
            (threeStepLimitEval data.cEven (mu i) * mu i ^ (j : ℕ)) := by
              simp only [threeStepLimitEval, mul_assoc]
      _ = ∑ i : ι, wFull i *
          threeStepLimitEval data.cEven (lam i) * lam i ^ (j : ℕ) := by
            simpa only [mu, orderedCompletionSpectrum, wFull, mul_assoc]
              using hsum
      _ = 0 := horthFull j
  have henergy :
      generalMonicEnergy 3 mu w data.cEven = data.energy := by
    unfold generalMonicEnergy
    have hsum := sum_orderedCompletionExtension_mul
      hlam data hcard w
      (fun i ↦ threeStepLimitEval data.cEven (lam i) ^ 2)
    have hh := henergyFull
    rw [← hsum] at hh
    simpa only [mu, orderedCompletionSpectrum, threeStepLimitEval, wFull]
      using hh
  have henergyPos : 0 < generalMonicEnergy 3 mu w data.cEven := by
    rw [henergy]
    exact data.energy_pos
  obtain ⟨k, hrecover⟩ :=
    sixNode_cubic_recovery_exists hord.injective horth henergyPos.ne'
  let phase : SixNodeFactorPhase mu := {
    weight := w
    cubic := threeStepLimitPolynomial data.cEven
    secondKind := sixNodeRecoveredQuadratic k
    energy := generalMonicEnergy 3 mu w data.cEven
    cubic_monic := threeStepLimitPolynomial_isMonicOfDegree data.cEven
    secondKind_monic := sixNodeRecoveredQuadratic_isMonicOfDegree k
    energy_ne := henergyPos.ne'
    recovery := by
      intro i
      simpa [threeStepLimitEval] using hrecover i }
  have hfixedSigns : SixNodeFixedSheetCubicSigns
      mu (threeStepLimitPolynomial data.cEven) := by
    simpa [mu] using data.ordered_sixNode_limit_fixedSheetSigns
      hlam hblock hnonzero hcard
  obtain ⟨rho, hrho, sigma, hsigma, hfactor⟩ :=
    phase.exists_secondKind_rootRectangle_of_nonnegative
      hord hwSimplex.1 henergyPos hfixedSigns
  refine ⟨k, ?_, rho, ?_, sigma, ?_, ?_⟩
  · intro i
    have hi := hrecover i
    rw [henergy] at hi
    simpa [mu, threeStepLimitEval] using hi
  · simpa [mu] using hrho
  · simpa [mu] using hsigma
  · simpa [phase] using hfactor

/-- At a six-node completion cluster, the zero weights are exactly the nodal
roots of the recovered quadratic.  Thus there are no accidental extra zero
coordinates at an endpoint or corner. -/
theorem ThreeStepCompletionData.exists_ordered_sixNode_cluster_rootPair_and_zero_iff
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {w : Fin 6 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    ∃ rho ∈ Icc
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2),
      ∃ sigma ∈ Icc
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 4),
        ∀ i : Fin 6,
          w i = 0 ↔
            orderedCompletionSpectrum hlam data hcard i = rho ∨
              orderedCompletionSpectrum hlam data hcard i = sigma := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  obtain ⟨k, hrecover, rho, hrho, sigma, hsigma, hfactor⟩ :=
    data.ordered_sixNode_cluster_quadratic_recovery
      hlam hblock hnonzero hcard hw
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hfixedSigns : SixNodeFixedSheetCubicSigns
      mu (threeStepLimitPolynomial data.cEven) := by
    simpa [mu] using data.ordered_sixNode_limit_fixedSheetSigns
      hlam hblock hnonzero hcard
  have hcubic (i : Fin 6) :
      threeStepLimitEval data.cEven (mu i) ≠ 0 := by
    rcases hfixedSigns with ⟨h0, h1, h2, h3, h4, h5⟩
    fin_cases i
    · simpa [threeStepLimitPolynomial_eval] using h0.ne
    · simpa [threeStepLimitPolynomial_eval] using h1.ne'
    · simpa [threeStepLimitPolynomial_eval] using h2.ne'
    · simpa [threeStepLimitPolynomial_eval] using h3.ne
    · simpa [threeStepLimitPolynomial_eval] using h4.ne
    · simpa [threeStepLimitPolynomial_eval] using h5.ne'
  refine ⟨rho, ?_, sigma, ?_, ?_⟩
  · simpa [mu] using hrho
  · simpa [mu] using hsigma
  · intro i
    constructor
    · intro hwi
      have hi := hrecover i
      rw [hwi, zero_mul] at hi
      have hquadratic : generalMonicEval 2 k (mu i) = 0 := by
        apply (mul_eq_zero.mp hi.symm).resolve_left
        exact mul_ne_zero data.energy_pos.ne'
          (sixNode_nodalWeight_ne_zero hmu i)
      have heval := congrArg (fun P : ℝ[X] ↦ P.eval (mu i)) hfactor
      simp only [sixNodeRecoveredQuadratic_eval, eval_mul, eval_sub,
        eval_X, eval_C] at heval
      rw [hquadratic] at heval
      rcases mul_eq_zero.mp heval.symm with hleft | hright
      · exact Or.inl (sub_eq_zero.mp hleft)
      · exact Or.inr (sub_eq_zero.mp hright)
    · intro hroot
      have hquadratic : generalMonicEval 2 k (mu i) = 0 := by
        have heval := congrArg (fun P : ℝ[X] ↦ P.eval (mu i)) hfactor
        simp only [sixNodeRecoveredQuadratic_eval, eval_mul, eval_sub,
          eval_X, eval_C] at heval
        rcases hroot with hleft | hright
        · have hleft' : mu i = rho := by simpa [mu] using hleft
          calc
            generalMonicEval 2 k (mu i) =
                (mu i - rho) * (mu i - sigma) := heval
            _ = 0 := by rw [hleft', sub_self, zero_mul]
        · have hright' : mu i = sigma := by simpa [mu] using hright
          calc
            generalMonicEval 2 k (mu i) =
                (mu i - rho) * (mu i - sigma) := heval
            _ = 0 := by rw [hright', sub_self, mul_zero]
      have hi := hrecover i
      rw [hquadratic, mul_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_right (hcubic i)

/-- Endpoint-labelled form of cluster recovery.  The four possible inner
zero coordinates are precisely the four closed-rectangle root endpoints;
the two outermost weights never vanish. -/
theorem ThreeStepCompletionData.exists_ordered_sixNode_cluster_rootPair_endpoint_iff
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {w : Fin 6 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    ∃ rho ∈ Icc
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2),
      ∃ sigma ∈ Icc
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 4),
        w 0 ≠ 0 ∧
        (w 1 = 0 ↔ rho = orderedCompletionSpectrum hlam data hcard 1) ∧
        (w 2 = 0 ↔ rho = orderedCompletionSpectrum hlam data hcard 2) ∧
        (w 3 = 0 ↔ sigma = orderedCompletionSpectrum hlam data hcard 3) ∧
        (w 4 = 0 ↔ sigma = orderedCompletionSpectrum hlam data hcard 4) ∧
        w 5 ≠ 0 := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  obtain ⟨rho, hrho, sigma, hsigma, hzero⟩ :=
    data.exists_ordered_sixNode_cluster_rootPair_and_zero_iff
      hlam hblock hnonzero hcard hw
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have h01 : mu 0 < mu 1 := hstrict (by decide)
  have h12 : mu 1 < mu 2 := hstrict (by decide)
  have h23 : mu 2 < mu 3 := hstrict (by decide)
  have h34 : mu 3 < mu 4 := hstrict (by decide)
  have h45 : mu 4 < mu 5 := hstrict (by decide)
  have hrhoLower : mu 1 ≤ rho := by simpa [mu] using hrho.1
  have hrhoUpper : rho ≤ mu 2 := by simpa [mu] using hrho.2
  have hsigmaLower : mu 3 ≤ sigma := by simpa [mu] using hsigma.1
  have hsigmaUpper : sigma ≤ mu 4 := by simpa [mu] using hsigma.2
  have h0 : w 0 ≠ 0 := by
    intro hw0
    rcases (hzero 0).mp hw0 with h0rho | h0sigma
    · have : mu 0 < rho := lt_of_lt_of_le h01 hrhoLower
      exact this.ne h0rho
    · have : mu 0 < sigma :=
        lt_of_lt_of_le (lt_trans (lt_trans h01 h12) h23) hsigmaLower
      exact this.ne h0sigma
  have h1 : w 1 = 0 ↔ rho = mu 1 := by
    rw [hzero]
    constructor
    · intro h
      rcases h with h1rho | h1sigma
      · exact h1rho.symm
      · have : mu 1 < sigma :=
          lt_of_lt_of_le (lt_trans h12 h23) hsigmaLower
        exact False.elim (this.ne h1sigma)
    · intro h
      exact Or.inl h.symm
  have h2 : w 2 = 0 ↔ rho = mu 2 := by
    rw [hzero]
    constructor
    · intro h
      rcases h with h2rho | h2sigma
      · exact h2rho.symm
      · have : mu 2 < sigma := lt_of_lt_of_le h23 hsigmaLower
        exact False.elim (this.ne h2sigma)
    · intro h
      exact Or.inl h.symm
  have h3 : w 3 = 0 ↔ sigma = mu 3 := by
    rw [hzero]
    constructor
    · intro h
      rcases h with h3rho | h3sigma
      · have : rho < mu 3 := lt_of_le_of_lt hrhoUpper h23
        exact False.elim (this.ne' h3rho)
      · exact h3sigma.symm
    · intro h
      exact Or.inr h.symm
  have h4 : w 4 = 0 ↔ sigma = mu 4 := by
    rw [hzero]
    constructor
    · intro h
      rcases h with h4rho | h4sigma
      · have : rho < mu 4 :=
          lt_trans (lt_of_le_of_lt hrhoUpper h23) h34
        exact False.elim (this.ne' h4rho)
      · exact h4sigma.symm
    · intro h
      exact Or.inr h.symm
  have h5 : w 5 ≠ 0 := by
    intro hw5
    rcases (hzero 5).mp hw5 with h5rho | h5sigma
    · have : rho < mu 5 :=
        lt_trans (lt_trans (lt_of_le_of_lt hrhoUpper h23) h34) h45
      exact this.ne' h5rho
    · have : sigma < mu 5 := lt_of_le_of_lt hsigmaUpper h45
      exact this.ne' h5sigma
  refine ⟨rho, ?_, sigma, ?_, h0, ?_, ?_, ?_, ?_, h5⟩
  · simpa [mu] using hrho
  · simpa [mu] using hsigma
  · simpa [mu] using h1
  · simpa [mu] using h2
  · simpa [mu] using h3
  · simpa [mu] using h4

end

end ProofProject
