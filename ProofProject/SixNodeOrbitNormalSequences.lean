module

public import ProofProject.SixNodeOrbitRootSequences
public import ProofProject.SixNodeSignedRootIncrement
public import ProofProject.SixNodeRootDynamicsConvergence
public import ProofProject.SixNodeAbstractConvergence
public import ProofProject.SixNodeRootNormalBudget

@[expose] public section


/-!
# Actual factor-normal sequences on a shifted six-node orbit tail

This module converts the existential labelled roots on the strict even tail
into the exact phase-by-phase data used by the abstract root-dynamics
theorem.  It makes no summability or Taylor-barrier assertion.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Filter Set Polynomial

/-- Canonical weight phases along an actual signed orbit agree with the
successive squared spectral weights. -/
theorem sixNodeCanonicalWeightOrbit_spectralWeight_eq
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (k n : ℕ) :
    sixNodeCanonicalWeightOrbit lam (spectralWeight (y k)) n =
      spectralWeight (y (k + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sixNodeCanonicalWeightOrbit_succ, ih,
        ← spectralWeight_eq_threeStepWeightMap (hblock (k + n))]
      congr 2

/-- A nonzero signed orbit has no nodal zero of its canonical cubic at a
finite phase: such a zero would force the corresponding next coordinate to
vanish. -/
theorem threeStepEval_ne_zero_of_orbit_nonzero
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k, ∀ i : Fin 6, y k i ≠ 0)
    (k : ℕ) (i : Fin 6) :
    threeStepEval lam (y k) (lam i) ≠ 0 := by
  intro heval
  have hnext := isThreeStepSpectralBlock_eq (hblock k) i
  rw [heval] at hnext
  norm_num at hnext
  exact hnonzero (k + 1) i hnext

/-- The odd phases inherit the same eventual strict root rectangle.  The
fully active odd omega point is the signed image of the supplied fully
active even omega point. -/
theorem threeStepOrbit_odd_eventually_strict_rootRectangles
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k, ∀ i : Fin 6, y k i ≠ 0)
    (hfull : ∃ u ∈ sequentialClusterSet (fun n ↦ y (2 * n)),
      ∀ i : Fin 6, u i ≠ 0) :
    ∀ᶠ n in atTop,
      SixNodeFixedSheetCubicSigns lam
          (sixNodeCanonicalCubic lam (spectralWeight (y (2 * n + 1)))) ∧
        ∃ rho ∈ Ioo (lam 1) (lam 2),
          ∃ sigma ∈ Ioo (lam 3) (lam 4),
            sixNodeExplicitRecoveredQuadratic lam
                (spectralWeight (y (2 * n + 1))) =
              (X - Polynomial.C rho) * (X - Polynomial.C sigma) := by
  obtain ⟨u, ⟨phi, hphi, hu⟩, huActive⟩ := hfull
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
  let yOdd : ℕ → Fin 6 → ℝ := fun k ↦ y (k + 1)
  have hblockOdd : ∀ k,
      IsThreeStepSpectralBlock lam (yOdd k) (yOdd (k + 1)) := by
    intro k
    simpa [yOdd, Nat.add_assoc] using hblock (k + 1)
  have hnonzeroOdd : ∀ k, ∀ i : Fin 6, yOdd k i ≠ 0 := by
    intro k i
    exact hnonzero (k + 1) i
  have hfullOdd :
      ∃ v ∈ sequentialClusterSet (fun n ↦ yOdd (2 * n)),
        ∀ i : Fin 6, v i ≠ 0 := by
    refine ⟨z, ⟨phi, hphi, ?_⟩, hzActive⟩
    simpa [yOdd] using hcycle.1
  simpa [yOdd] using
    (threeStepOrbit_even_eventually_strict_rootRectangles
      hord hblockOdd hnonzeroOdd hfullOdd)

/-- One chosen canonical three-update factor chain based at a positive
probability weight. -/
structure SixNodeCanonicalThreeStepData
    (lam w : Fin 6 → ℝ) where
  phase0 : SixNodeFactorPhase lam
  phase1 : SixNodeFactorPhase lam
  phase2 : SixNodeFactorPhase lam
  phase3 : SixNodeFactorPhase lam
  normal0 : Polynomial ℝ
  normal1 : Polynomial ℝ
  normal2 : Polynomial ℝ
  phase0_canonical : IsSixNodeCanonicalFactorPhase lam
    (sixNodeCanonicalWeightOrbit lam w 0) phase0
  phase1_canonical : IsSixNodeCanonicalFactorPhase lam
    (sixNodeCanonicalWeightOrbit lam w 1) phase1
  phase2_canonical : IsSixNodeCanonicalFactorPhase lam
    (sixNodeCanonicalWeightOrbit lam w 2) phase2
  phase3_canonical : IsSixNodeCanonicalFactorPhase lam
    (sixNodeCanonicalWeightOrbit lam w 3) phase3
  weight_positive : ∀ n : Fin 4, ∀ i : Fin 6,
    0 < sixNodeCanonicalWeightOrbit lam w (n : ℕ) i
  weight_sum : ∀ n : Fin 4,
    ∑ i : Fin 6, sixNodeCanonicalWeightOrbit lam w (n : ℕ) i = 1
  chain : IsSixNodeTwoBlockFactorChain
    phase0 phase1 phase2 phase3 normal0 normal1 normal2

/-- The canonical factor-chain existence theorem, repackaged as data. -/
theorem nonempty_sixNodeCanonicalThreeStepData
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hregular : ∀ n : Fin 3, ∀ i : Fin 6,
      threeStepWeightEval lam
        (sixNodeCanonicalWeightOrbit lam w (n : ℕ)) (lam i) ≠ 0) :
    Nonempty (SixNodeCanonicalThreeStepData lam w) := by
  obtain ⟨phase0, phase1, phase2, phase3, U₀, U₁, U₂,
      hphase0, hphase1, hphase2, hphase3, hpositive, hsumPhase,
      _hstep01, _hstep12, _hstep23, hchain⟩ :=
    exists_canonical_sixNodeTwoBlockFactorChain
      hlam hw hsum hregular
  exact ⟨{
    phase0 := phase0
    phase1 := phase1
    phase2 := phase2
    phase3 := phase3
    normal0 := U₀
    normal1 := U₁
    normal2 := U₂
    phase0_canonical := hphase0
    phase1_canonical := hphase1
    phase2_canonical := hphase2
    phase3_canonical := hphase3
    weight_positive := hpositive
    weight_sum := hsumPhase
    chain := hchain }⟩

/-- Canonical factor phases over the same weight are equal.  The only field
not fixed definitionally by `IsSixNodeCanonicalFactorPhase` is the recovered
quadratic, and explicit recovery fixes that field as well. -/
theorem IsSixNodeCanonicalFactorPhase.eq_of_sameWeight
    {lam w : Fin 6 → ℝ} {a b : SixNodeFactorPhase lam}
    (hlam : Function.Injective lam)
    (ha : IsSixNodeCanonicalFactorPhase lam w a)
    (hb : IsSixNodeCanonicalFactorPhase lam w b) : a = b := by
  have hw : a.weight = b.weight := ha.weight_eq.trans hb.weight_eq.symm
  have hc : a.cubic = b.cubic := ha.cubic_eq.trans hb.cubic_eq.symm
  have hk : a.secondKind = b.secondKind := by
    rw [← sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam ha,
      ← sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hb]
  have he : a.energy = b.energy := ha.energy_eq.trans hb.energy_eq.symm
  cases a with
  | mk aw ac ak ae acm akm ane ar =>
    cases b with
    | mk bw bc bk be bcm bkm bne br =>
      change aw = bw at hw
      change ac = bc at hc
      change ak = bk at hk
      change ae = be at he
      subst bw
      subst bc
      subst bk
      subst be
      rfl

/-- A displayed separated factorization gives the relational interior root
pair used by the signed-increment theorem. -/
theorem isSixNodeInteriorRootPair_of_factorization
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {K : Polynomial ℝ} {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hfactor : K =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma)) :
    IsSixNodeInteriorRootPair lam K rho sigma := by
  refine ⟨⟨?_, ?_, ?_⟩, hrho, hsigma⟩
  · change K.eval rho = 0
    rw [hfactor]
    simp
  · change K.eval sigma = 0
    rw [hfactor]
    simp
  · exact ne_of_lt (hrho.2.trans (hord.2.2.1.trans hsigma.1))

/-- The exact scalar multiplying a lower-root normal in one factor phase. -/
def sixNodeLowerRootIncrementCoefficient
    (lam : Fin 6 → ℝ) (next : SixNodeFactorPhase lam)
    (rho sigmaNext : ℝ) : ℝ :=
  (sixNodeNodalPolynomial lam).eval rho /
    (next.energy * (rho - sigmaNext))

/-- The exact scalar multiplying an upper-root normal in one factor phase. -/
def sixNodeUpperRootIncrementCoefficient
    (lam : Fin 6 → ℝ) (next : SixNodeFactorPhase lam)
    (sigma rhoNext : ℝ) : ℝ :=
  (sixNodeNodalPolynomial lam).eval sigma /
    (next.energy * (sigma - rhoNext))

/-- Explicit-coefficient form of the signed one-phase root increments. In
particular, Taylor algebra can use the coefficient formula rather
than an opaque existential witness. -/
theorem IsSixNodeFactorNormalStep.signedRootIncrements_explicit
    {lam : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    {rho sigma rhoNext sigmaNext : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hstep : IsSixNodeFactorNormalStep current next U)
    (henergy : 0 < next.energy)
    (hcurrent :
      IsSixNodeInteriorRootPair lam current.secondKind rho sigma)
    (hnext :
      IsSixNodeInteriorRootPair lam next.secondKind rhoNext sigmaNext) :
    sixNodeLowerRootIncrementCoefficient lam next rho sigmaNext < 0 ∧
      0 < sixNodeUpperRootIncrementCoefficient lam next sigma rhoNext ∧
      rhoNext - rho =
        sixNodeLowerRootIncrementCoefficient lam next rho sigmaNext *
          U.eval rho ∧
      sigmaNext - sigma =
        sixNodeUpperRootIncrementCoefficient lam next sigma rhoNext *
          U.eval sigma := by
  rcases hcurrent with ⟨hroots, hrho, hsigma⟩
  rcases hnext with ⟨hrootsNext, hrhoNext, hsigmaNext⟩
  have hrhoSigmaNext : rho < sigmaNext :=
    lt_trans hrho.2 (lt_trans hord.2.2.1 hsigmaNext.1)
  have hrhoNextSigma : rhoNext < sigma :=
    lt_trans hrhoNext.2 (lt_trans hord.2.2.1 hsigma.1)
  have hDrho : 0 < (sixNodeNodalPolynomial lam).eval rho :=
    sixNodeNodalPolynomial_pos_on_one_two hord hrho
  have hDsigma : 0 < (sixNodeNodalPolynomial lam).eval sigma :=
    sixNodeNodalPolynomial_pos_on_three_four hord hsigma
  have hdenRho : next.energy * (rho - sigmaNext) < 0 :=
    mul_neg_of_pos_of_neg henergy (sub_neg.mpr hrhoSigmaNext)
  have hdenSigma : 0 < next.energy * (sigma - rhoNext) :=
    mul_pos henergy (sub_pos.mpr hrhoNextSigma)
  have hrootRho := hstep.firstRoot_increment_of_graph hroots hrootsNext
    (ne_of_lt hrhoSigmaNext)
  have hrootSigma := hstep.secondRoot_increment_of_graph hroots hrootsNext
    (ne_of_gt hrhoNextSigma)
  refine ⟨div_neg_of_pos_of_neg hDrho hdenRho,
    div_pos hDsigma hdenSigma, ?_, ?_⟩
  · calc
      rhoNext - rho =
          (sixNodeNodalPolynomial lam).eval rho * U.eval rho /
            (next.energy * (rho - sigmaNext)) := hrootRho
      _ = sixNodeLowerRootIncrementCoefficient lam next rho sigmaNext *
          U.eval rho := by
        simp only [sixNodeLowerRootIncrementCoefficient]
        ring
  · calc
      sigmaNext - sigma =
          (sixNodeNodalPolynomial lam).eval sigma * U.eval sigma /
            (next.energy * (sigma - rhoNext)) := hrootSigma
      _ = sixNodeUpperRootIncrementCoefficient lam next sigma rhoNext *
          U.eval sigma := by
        simp only [sixNodeUpperRootIncrementCoefficient]
        ring

/-- All exact data needed to express the two-phase signed root increments
for two labelled even-parity root sequences. -/
structure SixNodeOrbitNormalSequenceData
    (lam : Fin 6 → ℝ) (weight : ℕ → Fin 6 → ℝ)
    (rho sigma : ℕ → ℝ) where
  phase0 : ℕ → SixNodeFactorPhase lam
  phase1 : ℕ → SixNodeFactorPhase lam
  phase2 : ℕ → SixNodeFactorPhase lam
  phase3 : ℕ → SixNodeFactorPhase lam
  normal0 : ℕ → Polynomial ℝ
  normal1 : ℕ → Polynomial ℝ
  normal2 : ℕ → Polynomial ℝ
  rhoIntermediate : ℕ → ℝ
  sigmaIntermediate : ℕ → ℝ
  coefficientRho0 : ℕ → ℝ
  coefficientRho1 : ℕ → ℝ
  coefficientSigma0 : ℕ → ℝ
  coefficientSigma1 : ℕ → ℝ
  phase0_canonical : ∀ n,
    IsSixNodeCanonicalFactorPhase lam (weight (2 * n)) (phase0 n)
  phase1_canonical : ∀ n,
    IsSixNodeCanonicalFactorPhase lam (weight (2 * n + 1)) (phase1 n)
  phase2_canonical : ∀ n,
    IsSixNodeCanonicalFactorPhase lam (weight (2 * n + 2)) (phase2 n)
  phase3_canonical : ∀ n,
    IsSixNodeCanonicalFactorPhase lam (weight (2 * n + 3)) (phase3 n)
  chain : ∀ n, IsSixNodeTwoBlockFactorChain
    (phase0 n) (phase1 n) (phase2 n) (phase3 n)
    (normal0 n) (normal1 n) (normal2 n)
  phase2_eq_next_phase0 : ∀ n, phase2 n = phase0 (n + 1)
  phase3_eq_next_phase1 : ∀ n, phase3 n = phase1 (n + 1)
  normal2_eq_next_normal0 : ∀ n, normal2 n = normal0 (n + 1)
  root0 : ∀ n, IsSixNodeInteriorRootPair lam
    (phase0 n).secondKind (rho n) (sigma n)
  root1 : ∀ n, IsSixNodeInteriorRootPair lam
    (phase1 n).secondKind (rhoIntermediate n) (sigmaIntermediate n)
  root2 : ∀ n, IsSixNodeInteriorRootPair lam
    (phase2 n).secondKind (rho (n + 1)) (sigma (n + 1))
  coefficientRho0_eq : ∀ n, coefficientRho0 n =
    sixNodeLowerRootIncrementCoefficient lam (phase1 n)
      (rho n) (sigmaIntermediate n)
  coefficientRho1_eq : ∀ n, coefficientRho1 n =
    sixNodeLowerRootIncrementCoefficient lam (phase2 n)
      (rhoIntermediate n) (sigma (n + 1))
  coefficientSigma0_eq : ∀ n, coefficientSigma0 n =
    sixNodeUpperRootIncrementCoefficient lam (phase1 n)
      (sigma n) (rhoIntermediate n)
  coefficientSigma1_eq : ∀ n, coefficientSigma1 n =
    sixNodeUpperRootIncrementCoefficient lam (phase2 n)
      (sigmaIntermediate n) (rho (n + 1))
  coefficientRho0_neg : ∀ n, coefficientRho0 n < 0
  coefficientRho1_neg : ∀ n, coefficientRho1 n < 0
  coefficientSigma0_pos : ∀ n, 0 < coefficientSigma0 n
  coefficientSigma1_pos : ∀ n, 0 < coefficientSigma1 n
  rho_phase0_increment : ∀ n, rhoIntermediate n - rho n =
    coefficientRho0 n * (normal0 n).eval (rho n)
  rho_phase1_increment : ∀ n, rho (n + 1) - rhoIntermediate n =
    coefficientRho1 n * (normal1 n).eval (rhoIntermediate n)
  sigma_phase0_increment : ∀ n, sigmaIntermediate n - sigma n =
    coefficientSigma0 n * (normal0 n).eval (sigma n)
  sigma_phase1_increment : ∀ n, sigma (n + 1) - sigmaIntermediate n =
    coefficientSigma1 n * (normal1 n).eval (sigmaIntermediate n)
  rho_increment : ∀ n, rho (n + 1) - rho n =
    coefficientRho0 n * (normal0 n).eval (rho n) +
      coefficientRho1 n * (normal1 n).eval (rhoIntermediate n)
  sigma_increment : ∀ n, sigma (n + 1) - sigma n =
    coefficientSigma0 n * (normal0 n).eval (sigma n) +
      coefficientSigma1 n * (normal1 n).eval (sigmaIntermediate n)

/-- Starting with labelled roots on a shifted strict even tail, pass to one
further tail on which the intervening odd phases also have labelled strict
roots.  At every parity index this chooses the actual canonical four-phase
factor data and records both exact one-phase increments, hence also their
combined two-phase increment. -/
theorem threeStepOrbit_shiftedRootSequences_exists_normalSequenceData
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k, ∀ i : Fin 6, y k i ≠ 0)
    (hfull : ∃ u ∈ sequentialClusterSet (fun n ↦ y (2 * n)),
      ∀ i : Fin 6, u i ≠ 0)
    {shift : ℕ} {rho sigma : ℕ → ℝ}
    (hrho : ∀ n, rho n ∈ Ioo (lam 1) (lam 2))
    (hsigma : ∀ n, sigma n ∈ Ioo (lam 3) (lam 4))
    (hfactor : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam
          (spectralWeight (y (2 * (shift + n)))) =
        (X - Polynomial.C (rho n)) *
          (X - Polynomial.C (sigma n))) :
    ∃ tail : ℕ,
      Nonempty (SixNodeOrbitNormalSequenceData lam
        (fun k ↦ spectralWeight (y (2 * (shift + tail) + k)))
        (fun n ↦ rho (tail + n))
        (fun n ↦ sigma (tail + n))) := by
  obtain ⟨oddTail, hoddTail⟩ := eventually_atTop.mp
    (threeStepOrbit_odd_eventually_strict_rootRectangles
      hord hblock hnonzero hfull)
  let weightTail : ℕ → Fin 6 → ℝ := fun k ↦
    spectralWeight (y (2 * (shift + oddTail) + k))
  let rhoTail : ℕ → ℝ := fun n ↦ rho (oddTail + n)
  let sigmaTail : ℕ → ℝ := fun n ↦ sigma (oddTail + n)
  have hoddRoots (n : ℕ) :
      ∃ r ∈ Ioo (lam 1) (lam 2),
        ∃ s ∈ Ioo (lam 3) (lam 4),
          sixNodeExplicitRecoveredQuadratic lam (weightTail (2 * n + 1)) =
            (X - Polynomial.C r) * (X - Polynomial.C s) := by
    have h := (hoddTail (shift + oddTail + n) (by omega)).2
    dsimp [weightTail]
    rw [show 2 * (shift + oddTail) + (2 * n + 1) =
      2 * (shift + oddTail + n) + 1 by omega]
    exact h
  choose rhoIntermediate hrhoIntermediate sigmaIntermediate
    hsigmaIntermediate hfactorIntermediate using hoddRoots
  have horbit (n j : ℕ) :
      sixNodeCanonicalWeightOrbit lam (weightTail (2 * n)) j =
        weightTail (2 * n + j) := by
    dsimp [weightTail]
    rw [sixNodeCanonicalWeightOrbit_spectralWeight_eq hblock]
    rw [show (2 * (shift + oddTail) + 2 * n) + j =
      2 * (shift + oddTail) + (2 * n + j) by omega]
  have hcanonicalData (n : ℕ) :
      Nonempty (SixNodeCanonicalThreeStepData lam (weightTail (2 * n))) := by
    apply nonempty_sixNodeCanonicalThreeStepData hord.injective
    · intro i
      dsimp [weightTail, spectralWeight]
      exact sq_pos_of_ne_zero
        (hnonzero (2 * (shift + oddTail) + 2 * n) i)
    · dsimp [weightTail, spectralWeight]
      exact isThreeStepSpectralBlock_source_unit
        (hblock (2 * (shift + oddTail) + 2 * n))
    · intro j i
      rw [horbit n (j : ℕ)]
      dsimp [weightTail]
      apply threeStepEval_ne_zero_of_orbit_nonzero hblock hnonzero
  let blockData (n : ℕ) :
      SixNodeCanonicalThreeStepData lam (weightTail (2 * n)) :=
    Classical.choice (hcanonicalData n)
  have hphase0 (n : ℕ) :
      IsSixNodeCanonicalFactorPhase lam (weightTail (2 * n))
        (blockData n).phase0 := by
    simpa using (blockData n).phase0_canonical
  have hphase1 (n : ℕ) :
      IsSixNodeCanonicalFactorPhase lam (weightTail (2 * n + 1))
        (blockData n).phase1 := by
    have h := (blockData n).phase1_canonical
    rw [horbit n 1] at h
    exact h
  have hphase2 (n : ℕ) :
      IsSixNodeCanonicalFactorPhase lam (weightTail (2 * n + 2))
        (blockData n).phase2 := by
    have h := (blockData n).phase2_canonical
    rw [horbit n 2] at h
    exact h
  have hphase3 (n : ℕ) :
      IsSixNodeCanonicalFactorPhase lam (weightTail (2 * n + 3))
        (blockData n).phase3 := by
    have h := (blockData n).phase3_canonical
    rw [horbit n 3] at h
    exact h
  have hphase20 (n : ℕ) :
      (blockData n).phase2 = (blockData (n + 1)).phase0 := by
    have hnext : IsSixNodeCanonicalFactorPhase lam
        (weightTail (2 * n + 2)) (blockData (n + 1)).phase0 := by
      simpa [Nat.mul_add, Nat.add_assoc] using hphase0 (n + 1)
    exact (hphase2 n).eq_of_sameWeight hord.injective hnext
  have hphase31 (n : ℕ) :
      (blockData n).phase3 = (blockData (n + 1)).phase1 := by
    have hnext : IsSixNodeCanonicalFactorPhase lam
        (weightTail (2 * n + 3)) (blockData (n + 1)).phase1 := by
      simpa [Nat.mul_add, Nat.add_assoc] using hphase1 (n + 1)
    exact (hphase3 n).eq_of_sameWeight hord.injective hnext
  have hnormal20 (n : ℕ) :
      (blockData n).normal2 = (blockData (n + 1)).normal0 := by
    have hreturned := (blockData n).chain.2.2
    rw [hphase20 n, hphase31 n] at hreturned
    exact hreturned.unique (blockData (n + 1)).chain.1
  have hfactor0 (n : ℕ) :
      (blockData n).phase0.secondKind =
        (X - Polynomial.C (rhoTail n)) *
          (X - Polynomial.C (sigmaTail n)) := by
    rw [← sixNodeExplicitRecoveredQuadratic_eq_secondKind
      hord.injective (hphase0 n)]
    dsimp [weightTail, rhoTail, sigmaTail]
    rw [show 2 * (shift + oddTail) + 2 * n =
      2 * (shift + (oddTail + n)) by omega]
    exact hfactor (oddTail + n)
  have hfactor1 (n : ℕ) :
      (blockData n).phase1.secondKind =
        (X - Polynomial.C (rhoIntermediate n)) *
          (X - Polynomial.C (sigmaIntermediate n)) := by
    rw [← sixNodeExplicitRecoveredQuadratic_eq_secondKind
      hord.injective (hphase1 n)]
    exact hfactorIntermediate n
  have hfactor2 (n : ℕ) :
      (blockData n).phase2.secondKind =
        (X - Polynomial.C (rhoTail (n + 1))) *
          (X - Polynomial.C (sigmaTail (n + 1))) := by
    rw [← sixNodeExplicitRecoveredQuadratic_eq_secondKind
      hord.injective (hphase2 n)]
    dsimp [weightTail, rhoTail, sigmaTail]
    rw [show 2 * (shift + oddTail) + (2 * n + 2) =
      2 * (shift + (oddTail + (n + 1))) by omega]
    exact hfactor (oddTail + (n + 1))
  have hroot0 (n : ℕ) : IsSixNodeInteriorRootPair lam
      (blockData n).phase0.secondKind (rhoTail n) (sigmaTail n) :=
    isSixNodeInteriorRootPair_of_factorization hord
      (hrho (oddTail + n)) (hsigma (oddTail + n)) (hfactor0 n)
  have hroot1 (n : ℕ) : IsSixNodeInteriorRootPair lam
      (blockData n).phase1.secondKind
        (rhoIntermediate n) (sigmaIntermediate n) :=
    isSixNodeInteriorRootPair_of_factorization hord
      (hrhoIntermediate n) (hsigmaIntermediate n) (hfactor1 n)
  have hroot2 (n : ℕ) : IsSixNodeInteriorRootPair lam
      (blockData n).phase2.secondKind
        (rhoTail (n + 1)) (sigmaTail (n + 1)) :=
    isSixNodeInteriorRootPair_of_factorization hord
      (hrho (oddTail + (n + 1))) (hsigma (oddTail + (n + 1)))
      (hfactor2 n)
  have henergy1 (n : ℕ) : 0 < (blockData n).phase1.energy := by
    rw [(blockData n).phase1_canonical.energy_eq]
    exact sixNode_threeStepWeightEnergy_pos_of_positive hord.injective
      ((blockData n).weight_positive (1 : Fin 4))
  have henergy2 (n : ℕ) : 0 < (blockData n).phase2.energy := by
    rw [(blockData n).phase2_canonical.energy_eq]
    exact sixNode_threeStepWeightEnergy_pos_of_positive hord.injective
      ((blockData n).weight_positive (2 : Fin 4))
  have hinc0 (n : ℕ) :=
    (blockData n).chain.1.signedRootIncrements_explicit
      hord (henergy1 n) (hroot0 n) (hroot1 n)
  have hinc1 (n : ℕ) :=
    (blockData n).chain.2.1.signedRootIncrements_explicit
      hord (henergy2 n) (hroot1 n) (hroot2 n)
  let a0 : ℕ → ℝ := fun n ↦
    sixNodeLowerRootIncrementCoefficient lam (blockData n).phase1
      (rhoTail n) (sigmaIntermediate n)
  let a1 : ℕ → ℝ := fun n ↦
    sixNodeLowerRootIncrementCoefficient lam (blockData n).phase2
      (rhoIntermediate n) (sigmaTail (n + 1))
  let b0 : ℕ → ℝ := fun n ↦
    sixNodeUpperRootIncrementCoefficient lam (blockData n).phase1
      (sigmaTail n) (rhoIntermediate n)
  let b1 : ℕ → ℝ := fun n ↦
    sixNodeUpperRootIncrementCoefficient lam (blockData n).phase2
      (sigmaIntermediate n) (rhoTail (n + 1))
  refine ⟨oddTail, ⟨?_⟩⟩
  exact {
    phase0 := fun n ↦ (blockData n).phase0
    phase1 := fun n ↦ (blockData n).phase1
    phase2 := fun n ↦ (blockData n).phase2
    phase3 := fun n ↦ (blockData n).phase3
    normal0 := fun n ↦ (blockData n).normal0
    normal1 := fun n ↦ (blockData n).normal1
    normal2 := fun n ↦ (blockData n).normal2
    rhoIntermediate := rhoIntermediate
    sigmaIntermediate := sigmaIntermediate
    coefficientRho0 := a0
    coefficientRho1 := a1
    coefficientSigma0 := b0
    coefficientSigma1 := b1
    phase0_canonical := hphase0
    phase1_canonical := hphase1
    phase2_canonical := hphase2
    phase3_canonical := hphase3
    chain := fun n ↦ (blockData n).chain
    phase2_eq_next_phase0 := hphase20
    phase3_eq_next_phase1 := hphase31
    normal2_eq_next_normal0 := hnormal20
    root0 := hroot0
    root1 := hroot1
    root2 := hroot2
    coefficientRho0_eq := fun _ ↦ rfl
    coefficientRho1_eq := fun _ ↦ rfl
    coefficientSigma0_eq := fun _ ↦ rfl
    coefficientSigma1_eq := fun _ ↦ rfl
    coefficientRho0_neg := fun n ↦ (hinc0 n).1
    coefficientRho1_neg := fun n ↦ (hinc1 n).1
    coefficientSigma0_pos := fun n ↦ (hinc0 n).2.1
    coefficientSigma1_pos := fun n ↦ (hinc1 n).2.1
    rho_phase0_increment := fun n ↦ (hinc0 n).2.2.1
    rho_phase1_increment := fun n ↦ (hinc1 n).2.2.1
    sigma_phase0_increment := fun n ↦ (hinc0 n).2.2.2
    sigma_phase1_increment := fun n ↦ (hinc1 n).2.2.2
    rho_increment := by
      intro n
      have h0 := (hinc0 n).2.2.1
      have h1 := (hinc1 n).2.2.1
      dsimp [a0, a1] at h0 h1 ⊢
      linarith
    sigma_increment := by
      intro n
      have h0 := (hinc0 n).2.2.2
      have h1 := (hinc1 n).2.2.2
      dsimp [b0, b1] at h0 h1 ⊢
      linarith }

/-- Choice wrapper: the strict root sequences selected in
`SixNodeOrbitRootSequences` can be shifted once more so that all actual
intermediate phases, affine normals, and explicit signed coefficients are
simultaneously available. -/
theorem threeStepOrbit_exists_shifted_normalSequenceData
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k, ∀ i : Fin 6, y k i ≠ 0)
    (hfull : ∃ u ∈ sequentialClusterSet (fun n ↦ y (2 * n)),
      ∀ i : Fin 6, u i ≠ 0) :
    ∃ shift : ℕ, ∃ rho sigma : ℕ → ℝ,
      Nonempty (SixNodeOrbitNormalSequenceData lam
        (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma) := by
  obtain ⟨shift, rho, sigma, _hsign, hrho, hsigma, hfactor⟩ :=
    threeStepOrbit_exists_shifted_strict_rootSequences
      hord hblock hnonzero hfull
  obtain ⟨tail, hdata⟩ :=
    threeStepOrbit_shiftedRootSequences_exists_normalSequenceData
      hord hblock hnonzero hfull hrho hsigma hfactor
  exact ⟨shift + tail, (fun n ↦ rho (tail + n)),
    (fun n ↦ sigma (tail + n)), hdata⟩

namespace SixNodeOrbitNormalSequenceData

/-- The phase-zero relational root pair recovers the explicit quadratic at
the corresponding shifted even orbit state. -/
theorem explicitRecoveredQuadratic_factorization
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hord : SixNodeStrictOrder lam)
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (n : ℕ) :
    sixNodeExplicitRecoveredQuadratic lam
        (spectralWeight (y (2 * (shift + n)))) =
      (X - Polynomial.C (rho n)) *
        (X - Polynomial.C (sigma n)) := by
  have hphase := data.phase0_canonical n
  have hindex : 2 * shift + 2 * n = 2 * (shift + n) := by omega
  change IsSixNodeCanonicalFactorPhase lam
    (spectralWeight (y (2 * shift + 2 * n))) (data.phase0 n) at hphase
  rw [hindex] at hphase
  rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind
    hord.injective hphase]
  exact monicQuadratic_eq_of_returnedRootPair
    (data.phase0 n).secondKind_monic (data.root0 n).1

def lowerIncomingNormal
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) : ℝ := (data.normal0 n).eval (rho n)

def lowerIntermediateNormal
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) : ℝ :=
  (data.normal1 n).eval (data.rhoIntermediate n)

def upperIncomingNormal
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) : ℝ := (data.normal0 n).eval (sigma n)

def upperIntermediateNormal
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
  (n : ℕ) : ℝ :=
  (data.normal1 n).eval (data.sigmaIntermediate n)

/-- Exact parity recurrence for the affine incoming normal, obtained by
identifying the returned phase and normal with the next chosen block. -/
theorem incomingNormal_difference
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) :
    sixNodeNodalPolynomial lam * (data.normal0 (n + 1) - data.normal0 n) =
      (data.phase2 n).secondKind * (data.phase2 n).cubic *
          (data.phase3 n).cubic -
        (data.phase0 n).secondKind * (data.phase0 n).cubic *
          (data.phase1 n).cubic -
        sixNodeNodalPolynomial lam *
          ((data.phase2 n).secondKind - (data.phase0 n).secondKind) -
        Polynomial.C (data.phase3 n).energy * (data.phase3 n).secondKind +
        Polynomial.C (data.phase1 n).energy * (data.phase1 n).secondKind := by
  have h := (data.chain n).returnedNormal_difference
  rw [data.normal2_eq_next_normal0 n] at h
  exact h

theorem lowerIncomingNormal_succ_eq_returned_eval
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) :
    data.lowerIncomingNormal (n + 1) =
      (data.normal2 n).eval (rho (n + 1)) := by
  rw [lowerIncomingNormal, data.normal2_eq_next_normal0 n]

theorem upperIncomingNormal_succ_eq_returned_eval
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) :
    data.upperIncomingNormal (n + 1) =
      (data.normal2 n).eval (sigma (n + 1)) := by
  rw [upperIncomingNormal, data.normal2_eq_next_normal0 n]

/-- The complete lower-root contribution of the two consecutive factor
phases. This is the expression in which the cancellation must be
proved; neither summand is singled out as an error. -/
def lowerCombinedNormalContribution
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) : ℝ :=
  data.coefficientRho0 n * data.lowerIncomingNormal n +
    data.coefficientRho1 n * data.lowerIntermediateNormal n

/-- The complete upper-root contribution of the two consecutive factor
phases. -/
def upperCombinedNormalContribution
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) : ℝ :=
  data.coefficientSigma0 n * data.upperIncomingNormal n +
    data.coefficientSigma1 n * data.upperIntermediateNormal n

/-- Raw exact lower-root two-phase expression before the analytic
division and cancellation. -/
theorem lowerCombinedNormalContribution_explicit
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) :
    data.lowerCombinedNormalContribution n =
      sixNodeLowerRootIncrementCoefficient lam (data.phase1 n)
          (rho n) (data.sigmaIntermediate n) *
        (data.normal0 n).eval (rho n) +
      sixNodeLowerRootIncrementCoefficient lam (data.phase2 n)
          (data.rhoIntermediate n) (sigma (n + 1)) *
        (data.normal1 n).eval (data.rhoIntermediate n) := by
  rw [lowerCombinedNormalContribution, lowerIncomingNormal,
    lowerIntermediateNormal, data.coefficientRho0_eq n,
    data.coefficientRho1_eq n]

/-- Raw exact upper-root two-phase expression before the analytic
division and cancellation. -/
theorem upperCombinedNormalContribution_explicit
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) :
    data.upperCombinedNormalContribution n =
      sixNodeUpperRootIncrementCoefficient lam (data.phase1 n)
          (sigma n) (data.rhoIntermediate n) *
        (data.normal0 n).eval (sigma n) +
      sixNodeUpperRootIncrementCoefficient lam (data.phase2 n)
          (data.sigmaIntermediate n) (rho (n + 1)) *
        (data.normal1 n).eval (data.sigmaIntermediate n) := by
  rw [upperCombinedNormalContribution, upperIncomingNormal,
    upperIntermediateNormal, data.coefficientSigma0_eq n,
    data.coefficientSigma1_eq n]

theorem lowerCombinedNormalContribution_eq_increment
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) :
    data.lowerCombinedNormalContribution n = rho (n + 1) - rho n := by
  simpa [lowerCombinedNormalContribution, lowerIncomingNormal,
    lowerIntermediateNormal] using (data.rho_increment n).symm

theorem upperCombinedNormalContribution_eq_increment
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) :
    data.upperCombinedNormalContribution n = sigma (n + 1) - sigma n := by
  simpa [upperCombinedNormalContribution, upperIncomingNormal,
    upperIntermediateNormal] using (data.sigma_increment n).symm

/-- Orbit form of the root increment estimates. The two exact root increments
are treated as combined parity increments. Chord coercivity supplies the
two weighted-square budgets automatically; no phasewise summability is
assumed. Thus the remaining local analytic inputs are precisely the
positive one-crossing normal recurrence, the two displayed combined normal
forms, coefficient signs/bounds, and the uniform chord coercivity. -/
theorem roots_tendsto_of_positive_rootNormalForm_and_chordCoercive
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    {multiplierRho multiplierSigma forcingCoeffRho forcingCoeffSigma
      coefficientRho coefficientSigma crossCoeffRho crossCoeffSigma :
        ℕ → ℝ}
    {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hMultiplierRho : ∀ n, 0 ≤ multiplierRho n)
    (hMultiplierSigma : ∀ n, 0 ≤ multiplierSigma n)
    (hForcingCoeffRho : ∀ n, 0 ≤ forcingCoeffRho n)
    (hForcingCoeffSigma : ∀ n, 0 ≤ forcingCoeffSigma n)
    (hrecRho : ∀ n, data.lowerIncomingNormal (n + 1) =
      multiplierRho n * data.lowerIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * forcingCoeffRho n)
    (hrecSigma : ∀ n, data.upperIncomingNormal (n + 1) =
      multiplierSigma n * data.upperIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * forcingCoeffSigma n)
    (hCoefficientRho : ∀ n, coefficientRho n ≤ 0)
    (hCoefficientSigma : ∀ n, 0 ≤ coefficientSigma n)
    (hCrossCoeffRho : ∀ n,
      |sixNodeLowerRootGapWeight lam (rho n) * crossCoeffRho n| ≤ C)
    (hCrossCoeffSigma : ∀ n,
      |sixNodeUpperRootGapWeight lam (sigma n) * crossCoeffSigma n| ≤ C)
    (hcombinedRho : ∀ n, data.lowerCombinedNormalContribution n =
      sixNodeLowerRootGapWeight lam (rho n) * coefficientRho n *
          data.lowerIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * crossCoeffRho n)
    (hcombinedSigma : ∀ n, data.upperCombinedNormalContribution n =
      sixNodeUpperRootGapWeight lam (sigma n) * coefficientSigma n *
          data.upperIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * crossCoeffSigma n)
    (hcoercive : ∀ n,
      c * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
        (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
          threeStepSameParityChordSq
            (fun k ↦ y (2 * shift + k)) (2 * n)) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Icc (lam 3) (lam 4) ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  let yTail : ℕ → Fin 6 → ℝ := fun k ↦ y (2 * shift + k)
  let dRho : ℕ → ℝ := fun n ↦
    sixNodeLowerRootGapWeight lam (rho n)
  let dSigma : ℕ → ℝ := fun n ↦
    sixNodeUpperRootGapWeight lam (sigma n)
  have hrhoClosed (n : ℕ) : rho n ∈ Icc (lam 1) (lam 2) :=
    ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  have hsigmaClosed (n : ℕ) : sigma n ∈ Icc (lam 3) (lam 4) :=
    ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  have hdRho (n : ℕ) : 0 ≤ dRho n :=
    sixNodeLowerRootGapWeight_nonneg (hrhoClosed n)
  have hdSigma (n : ℕ) : 0 ≤ dSigma n :=
    sixNodeUpperRootGapWeight_nonneg (hsigmaClosed n)
  have hblockTail : ∀ k,
      IsThreeStepSpectralBlock lam (yTail k) (yTail (k + 1)) := by
    intro k
    simpa [yTail, Nat.add_assoc] using hblock (2 * shift + k)
  have hweighted :
      Summable (fun n ↦ dRho n * data.lowerIncomingNormal n ^ 2) ∧
        Summable (fun n ↦ dSigma n * data.upperIncomingNormal n ^ 2) := by
    apply threeStepOrbit_even_sixNode_weightedRootNormals_summable
      hblockTail hc hdRho hdSigma
    intro n
    simpa [yTail, dRho, dSigma, sixNodeWeightedRootNormalSq] using
      hcoercive n
  have hrhoBelow : BddBelow (Set.range rho) := by
    refine ⟨lam 1, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hrhoClosed n).1
  have hrhoAbove : BddAbove (Set.range rho) := by
    refine ⟨lam 2, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hrhoClosed n).2
  have hsigmaBelow : BddBelow (Set.range sigma) := by
    refine ⟨lam 3, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hsigmaClosed n).1
  have hsigmaAbove : BddAbove (Set.range sigma) := by
    refine ⟨lam 4, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hsigmaClosed n).2
  obtain ⟨hrhoVariation, hsigmaVariation,
      ⟨rhoStar, hrhoTendsto⟩, sigmaStar, hsigmaTendsto⟩ :=
    sixNode_twoRoot_tendsto_of_positive_normal_form
      (rho := rho) (sigma := sigma)
      (zRho := data.lowerIncomingNormal)
      (zSigma := data.upperIncomingNormal)
      (dRho := dRho) (dSigma := dSigma)
      (multiplierRho := multiplierRho)
      (multiplierSigma := multiplierSigma)
      (forcingCoeffRho := forcingCoeffRho)
      (forcingCoeffSigma := forcingCoeffSigma)
      (coefficientRho := coefficientRho)
      (coefficientSigma := coefficientSigma)
      (crossCoeffRho := crossCoeffRho)
      (crossCoeffSigma := crossCoeffSigma)
      hC hrhoBelow hrhoAbove hsigmaBelow hsigmaAbove
      hdRho hdSigma hMultiplierRho hMultiplierSigma
      hForcingCoeffRho hForcingCoeffSigma
      (by simpa [dSigma] using hrecRho)
      (by simpa [dRho] using hrecSigma)
      hweighted.1 hweighted.2 hCoefficientRho hCoefficientSigma
      (by simpa [dRho] using hCrossCoeffRho)
      (by simpa [dSigma] using hCrossCoeffSigma)
      (by
        intro n
        rw [← data.lowerCombinedNormalContribution_eq_increment n]
        simpa [dRho, dSigma] using hcombinedRho n)
      (by
        intro n
        rw [← data.upperCombinedNormalContribution_eq_increment n]
        simpa [dRho, dSigma] using hcombinedSigma n)
  have hrhoStar : rhoStar ∈ Icc (lam 1) (lam 2) :=
    isClosed_Icc.mem_of_tendsto hrhoTendsto
      (Eventually.of_forall hrhoClosed)
  have hsigmaStar : sigmaStar ∈ Icc (lam 3) (lam 4) :=
    isClosed_Icc.mem_of_tendsto hsigmaTendsto
      (Eventually.of_forall hsigmaClosed)
  exact ⟨rhoStar, sigmaStar, hrhoStar, hsigmaStar,
    hrhoTendsto, hsigmaTendsto, hrhoVariation, hsigmaVariation⟩

/-- Convergence from the intended combined-increment normal form.  The
Taylor/cancellation layer should identify a signed principal coefficient and
an absolutely summable *combined remainder*; it need not prove that the
entire intermediate-phase summand is summable. -/
theorem roots_tendsto_of_oneCrossing_summable_combinedRemainder
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    {multiplierRho multiplierSigma forcingRho forcingSigma xiRho xiSigma
      principalCoefficientRho principalCoefficientSigma
      combinedRemainderRho combinedRemainderSigma : ℕ → ℝ}
    {N : ℕ}
    (hrecRho : ∀ n, data.lowerIncomingNormal (n + 1) =
      multiplierRho n * data.lowerIncomingNormal n +
        forcingRho n + xiRho n)
    (hrecSigma : ∀ n, data.upperIncomingNormal (n + 1) =
      multiplierSigma n * data.upperIncomingNormal n +
        forcingSigma n + xiSigma n)
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ data.lowerIncomingNormal n →
      -(multiplierRho n * data.lowerIncomingNormal n + forcingRho n) ≤
        xiRho n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ data.upperIncomingNormal n →
      -(multiplierSigma n * data.upperIncomingNormal n + forcingSigma n) ≤
        xiSigma n)
    (hprincipalRho : ∀ n, N ≤ n → principalCoefficientRho n ≤ 0)
    (hprincipalSigma : ∀ n, N ≤ n → 0 ≤ principalCoefficientSigma n)
    (hcombinedRho : ∀ n, data.lowerCombinedNormalContribution n =
      principalCoefficientRho n * data.lowerIncomingNormal n +
        combinedRemainderRho n)
    (hcombinedSigma : ∀ n, data.upperCombinedNormalContribution n =
      principalCoefficientSigma n * data.upperIncomingNormal n +
        combinedRemainderSigma n)
    (hremainderRho : Summable (fun n ↦ |combinedRemainderRho n|))
    (hremainderSigma : Summable (fun n ↦ |combinedRemainderSigma n|)) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Icc (lam 3) (lam 4) ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  apply twoRoot_tendsto_in_rectangles_of_oneCrossing_summable_perturbation
      (zRho := data.lowerIncomingNormal)
      (zSigma := data.upperIncomingNormal)
      (coefficientRho := principalCoefficientRho)
      (coefficientSigma := principalCoefficientSigma)
      (perturbationRho := combinedRemainderRho)
      (perturbationSigma := combinedRemainderSigma)
      (N := N)
  · intro n
    exact ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  · intro n
    exact ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  · exact hrecRho
  · exact hrecSigma
  · exact hbarrierRho
  · exact hbarrierSigma
  · exact hprincipalRho
  · exact hprincipalSigma
  · exact hremainderRho
  · exact hremainderSigma
  · intro n
    rw [← data.lowerCombinedNormalContribution_eq_increment n,
      hcombinedRho n]
  · intro n
    rw [← data.upperCombinedNormalContribution_eq_increment n,
      hcombinedSigma n]

/-- Combined-normal-form endpoint for the actual signed orbit. This is the
direct bridge: once the recurrence/barrier and the combined remainder estimate are supplied, it gives finite root variation
and convergence of both unshifted orbit parities. -/
theorem even_odd_tendsto_of_oneCrossing_summable_combinedRemainder
    {lam : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completionData : ThreeStepCompletionData lam y)
    (hcard : completionData.completion.card = 6)
    {shift : ℕ} {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    {multiplierRho multiplierSigma forcingRho forcingSigma xiRho xiSigma
      principalCoefficientRho principalCoefficientSigma
      combinedRemainderRho combinedRemainderSigma : ℕ → ℝ}
    {N : ℕ}
    (hrecRho : ∀ n, data.lowerIncomingNormal (n + 1) =
      multiplierRho n * data.lowerIncomingNormal n +
        forcingRho n + xiRho n)
    (hrecSigma : ∀ n, data.upperIncomingNormal (n + 1) =
      multiplierSigma n * data.upperIncomingNormal n +
        forcingSigma n + xiSigma n)
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ data.lowerIncomingNormal n →
      -(multiplierRho n * data.lowerIncomingNormal n + forcingRho n) ≤
        xiRho n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ data.upperIncomingNormal n →
      -(multiplierSigma n * data.upperIncomingNormal n + forcingSigma n) ≤
        xiSigma n)
    (hprincipalRho : ∀ n, N ≤ n → principalCoefficientRho n ≤ 0)
    (hprincipalSigma : ∀ n, N ≤ n → 0 ≤ principalCoefficientSigma n)
    (hcombinedRho : ∀ n, data.lowerCombinedNormalContribution n =
      principalCoefficientRho n * data.lowerIncomingNormal n +
        combinedRemainderRho n)
    (hcombinedSigma : ∀ n, data.upperCombinedNormalContribution n =
      principalCoefficientSigma n * data.upperIncomingNormal n +
        combinedRemainderSigma n)
    (hremainderRho : Summable (fun n ↦ |combinedRemainderRho n|))
    (hremainderSigma : Summable (fun n ↦ |combinedRemainderSigma n|)) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Icc (lam 3) (lam 4) ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      ∃ u v : Fin 6 → ℝ,
        Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
        Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  obtain ⟨rhoStar, sigmaStar, hrhoStar, hsigmaStar,
      hrhoTendsto, hsigmaTendsto, hrhoVariation, hsigmaVariation⟩ :=
    data.roots_tendsto_of_oneCrossing_summable_combinedRemainder
      hrecRho hrecSigma hbarrierRho hbarrierSigma
      hprincipalRho hprincipalSigma hcombinedRho hcombinedSigma
      hremainderRho hremainderSigma
  obtain ⟨u, v, hu, hv⟩ :=
    sixNodeOrbit_even_odd_tendsto_of_shifted_recoveredRoots_tendsto
      hord hblock hnonzero completionData hcard
      (fun n ↦ data.explicitRecoveredQuadratic_factorization hord n)
      hrhoTendsto hsigmaTendsto
  exact ⟨rhoStar, sigmaStar, hrhoStar, hsigmaStar,
    hrhoTendsto, hsigmaTendsto, hrhoVariation, hsigmaVariation,
    u, v, hu, hv⟩

/-- A stronger sufficient corollary in which the whole intermediate phase is
assumed summable. This is convenient abstractly, but it is not the intended
six-node Taylor target: root increment estimates instead supplies cancellation inside the
combined contributions above. -/
theorem roots_tendsto_of_oneCrossing_summable_intermediate
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    {multiplierRho multiplierSigma forcingRho forcingSigma xiRho xiSigma :
      ℕ → ℝ}
    {N : ℕ}
    (hrecRho : ∀ n, data.lowerIncomingNormal (n + 1) =
      multiplierRho n * data.lowerIncomingNormal n +
        forcingRho n + xiRho n)
    (hrecSigma : ∀ n, data.upperIncomingNormal (n + 1) =
      multiplierSigma n * data.upperIncomingNormal n +
        forcingSigma n + xiSigma n)
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ data.lowerIncomingNormal n →
      -(multiplierRho n * data.lowerIncomingNormal n + forcingRho n) ≤
        xiRho n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ data.upperIncomingNormal n →
      -(multiplierSigma n * data.upperIncomingNormal n + forcingSigma n) ≤
        xiSigma n)
    (hintermediateRho : Summable (fun n ↦
      |data.coefficientRho1 n * data.lowerIntermediateNormal n|))
    (hintermediateSigma : Summable (fun n ↦
      |data.coefficientSigma1 n * data.upperIntermediateNormal n|)) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Icc (lam 3) (lam 4) ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  apply twoRoot_tendsto_in_rectangles_of_twoPhase_signed_normal
      (zRho₀ := data.lowerIncomingNormal)
      (zRho₁ := data.lowerIntermediateNormal)
      (zSigma₀ := data.upperIncomingNormal)
      (zSigma₁ := data.upperIntermediateNormal)
      (coefficientRho₀ := data.coefficientRho0)
      (coefficientRho₁ := data.coefficientRho1)
      (coefficientSigma₀ := data.coefficientSigma0)
      (coefficientSigma₁ := data.coefficientSigma1)
      (N := N)
  · intro n
    exact ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  · intro n
    exact ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  · exact hrecRho
  · exact hrecSigma
  · exact hbarrierRho
  · exact hbarrierSigma
  · intro n _hn
    exact (data.coefficientRho0_neg n).le
  · intro n _hn
    exact (data.coefficientSigma0_pos n).le
  · exact hintermediateRho
  · exact hintermediateSigma
  · simpa [lowerIncomingNormal, lowerIntermediateNormal] using
      data.rho_increment
  · simpa [upperIncomingNormal, upperIntermediateNormal] using
      data.sigma_increment

end SixNodeOrbitNormalSequenceData

end

end ProofProject
