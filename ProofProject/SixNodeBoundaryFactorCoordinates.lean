module

public import ProofProject.SixNodeSignedEndpointWeightChart
public import ProofProject.SixNodeLocalFactorChart

@[expose] public section


/-!
# Boundary-regular six-node factor coordinates

The positive-chart construction of a canonical factor phase uses positivity
only to obtain a nonsingular moment Gram matrix and a nonzero cubic energy.
This module gives the corresponding construction under those two exact
regularity hypotheses. It is the algebraic input for a signed-amplitude
chart through a four-node zero section: zero weights are allowed, while all
factor identities remain valid on the surrounding regular open set.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

set_option maxHeartbeats 1200000

/-- A nonsingular degree-three moment system with nonzero cubic energy has a
canonical recovered factor phase; no sign hypothesis on the weights is
needed. -/
theorem exists_sixNodeCanonicalFactorPhase_of_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0) :
    ∃ phase : SixNodeFactorPhase lam,
      IsSixNodeCanonicalFactorPhase lam w phase := by
  let a := generalMonicCoefficients 3 lam w
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0 := by
    intro j
    exact generalMonicCoefficients_orthogonal 3 lam w hdet j
  have hHgeneral : generalMonicEnergy 3 lam w a ≠ 0 := by
    simpa [a, threeStepWeightEnergy, cubicMonicEnergy,
      generalMonicEnergy] using henergy
  obtain ⟨k, hrecover⟩ :=
    sixNode_cubic_recovery_exists hlam horth hHgeneral
  let phase : SixNodeFactorPhase lam := {
    weight := w
    cubic := sixNodeCanonicalCubic lam w
    secondKind := sixNodeRecoveredQuadratic k
    energy := threeStepWeightEnergy lam w
    cubic_monic := sixNodeCanonicalCubic_isMonicOfDegree lam w
    secondKind_monic := sixNodeRecoveredQuadratic_isMonicOfDegree k
    energy_ne := henergy
    recovery := by
      intro i
      simpa [a, threeStepWeightEval, threeStepWeightEnergy,
        cubicMonicEnergy, generalMonicEnergy] using hrecover i }
  exact ⟨phase, ⟨rfl, rfl, rfl⟩⟩

/-- The explicit interpolated quadratic is the monic recovered quadratic on
the whole regular locus, including zero-weight faces. -/
theorem sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0) :
    Polynomial.IsMonicOfDegree
      (sixNodeExplicitRecoveredQuadratic lam w) 2 := by
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular hlam hdet henergy
  rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
  exact phase.secondKind_monic

/-- Canonical recovery in explicit coordinates on the boundary-regular
locus. -/
theorem sixNode_explicit_recovery_identity_of_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (i : Fin 6) :
    w i * (sixNodeCanonicalCubic lam w).eval (lam i) =
      threeStepWeightEnergy lam w * sixNodeNodalWeight lam i *
        (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) := by
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular hlam hdet henergy
  rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
  simpa [hphase.weight_eq, hphase.cubic_eq, hphase.energy_eq] using
    phase.recovery i

/-- The explicit affine factor normal remains affine on the boundary-regular
transition locus. -/
theorem sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 := by
  obtain ⟨current, hcurrent⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular hlam hdet henergy
  obtain ⟨next, hnext⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular
      hlam hdetNext henergyNext
  have hweightStep : IsSixNodeRecoveredWeightStep current next :=
    hcurrent.weightStep hnext
  obtain ⟨U, hU⟩ :=
    exists_sixNodeFactorNormalStep hlam current next hweightStep
  exact sixNodeExplicitFactorNormal_natDegree_le_one
    hlam hcurrent hnext hU

/-- The exact explicit factor identity holds without positivity whenever
the two consecutive canonical moment systems are regular. -/
theorem sixNode_explicit_factor_identity_of_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    sixNodeExplicitRecoveredQuadratic lam w *
          sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam *
          (sixNodeExplicitRecoveredQuadratic lam w +
            sixNodeExplicitFactorNormal lam w) +
        Polynomial.C
            (threeStepWeightEnergy lam (threeStepWeightMap lam w)) *
          sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightMap lam w) := by
  obtain ⟨current, hcurrent⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular hlam hdet henergy
  obtain ⟨next, hnext⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular
      hlam hdetNext henergyNext
  have hweightStep : IsSixNodeRecoveredWeightStep current next :=
    hcurrent.weightStep hnext
  obtain ⟨U, hU⟩ :=
    exists_sixNodeFactorNormalStep hlam current next hweightStep
  have hK := sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hcurrent
  have hKnext :=
    sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hnext
  have hUnormal := sixNodeExplicitFactorNormal_eq
    hlam hcurrent hnext hU
  rw [hK, hKnext, hUnormal, ← hcurrent.cubic_eq,
    ← hnext.cubic_eq, ← hnext.energy_eq]
  exact hU.2

/-- Smoothness of all five explicit factor coordinates under the exact four
denominator hypotheses, with no positivity assumption. -/
theorem contDiffAt_sixNodeExplicitFactorCoordinates_of_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (_henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    ContDiffAt ℝ ⊤ (sixNodeExplicitFactorCoordinates lam) w := by
  have hEnergy : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦ threeStepWeightEnergy lam v) w :=
    contDiffAt_threeStepWeightEnergy lam hdet
  have hK : ContDiffAt ℝ ⊤
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) w := by
    rw [contDiffAt_pi]
    intro j
    exact contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet henergy j
  have hU : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorNormalCoefficients lam) w := by
    rw [contDiffAt_pi]
    intro j
    exact contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
  change ContDiffAt ℝ ⊤
    (fun v : Fin 6 → ℝ ↦
      (threeStepWeightEnergy lam v,
        sixNodeExplicitRecoveredQuadraticCoefficients lam v,
        sixNodeExplicitFactorNormalCoefficients lam v)) w
  exact hEnergy.prodMk (hK.prodMk hU)

/-- Two zero weights force the explicit recovered monic quadratic to have
the corresponding two distinct spectral nodes as its exact roots. -/
theorem sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    {gamma beta : Fin 6} (hgb : gamma ≠ beta)
    (hgamma : w gamma = 0) (hbeta : w beta = 0) :
    sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C (lam gamma)) *
        (Polynomial.X - Polynomial.C (lam beta)) := by
  have hroot (i : Fin 6) (hi : w i = 0) :
      (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) = 0 := by
    have hrec := sixNode_explicit_recovery_identity_of_regular
      hlam hdet henergy i
    rw [hi, zero_mul] at hrec
    have hcoeff : threeStepWeightEnergy lam w *
        sixNodeNodalWeight lam i ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam i)
    exact (mul_eq_zero.mp (by simpa [mul_assoc] using hrec.symm)).resolve_left
      hcoeff
  apply monicQuadratic_eq_of_returnedRootPair
    (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy)
  exact ⟨hroot gamma hgamma, hroot beta hbeta, hlam.ne hgb⟩

/-- Boundary-regular fixed-sheet base coordinates.  The proof is the same
degree-separation argument as on the positive chart, but its hypotheses are
only the four denominators used by the explicit formulas. -/
theorem sixNode_explicit_fixedSheet_base_coordinates_of_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    threeStepWeightEnergy lam (threeStepWeightMap lam w) =
        threeStepWeightEnergy lam w ∧
      sixNodeExplicitRecoveredQuadratic lam (threeStepWeightMap lam w) =
        sixNodeExplicitRecoveredQuadratic lam w ∧
      sixNodeExplicitFactorNormal lam w = 0 := by
  let H := threeStepWeightEnergy lam w
  let H₁ := threeStepWeightEnergy lam (threeStepWeightMap lam w)
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let K₁ := sixNodeExplicitRecoveredQuadratic lam
    (threeStepWeightMap lam w)
  let U := sixNodeExplicitFactorNormal lam w
  let D := sixNodeNodalPolynomial lam
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  have hK : Polynomial.IsMonicOfDegree K 2 := by
    simpa [K] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdet henergy
  have hK₁ : Polynomial.IsMonicOfDegree K₁ 2 := by
    simpa [K₁] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdetNext henergyNext
  have hUdeg : U.natDegree ≤ 1 := by
    simpa [U] using
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hdet henergy hdetNext henergyNext
  have hfactor : K * P * Q =
      D * (K + U) + Polynomial.C H₁ * K₁ := by
    simpa [K, P, Q, D, U, H₁] using
      sixNode_explicit_factor_identity_of_regular
        hlam hdet henergy hdetNext henergyNext
  have hfixed' : P * Q = D + Polynomial.C H := by
    simpa [P, Q, D, H] using hfixed
  have hDU : D * U = Polynomial.C H * K - Polynomial.C H₁ * K₁ := by
    calc
      D * U = D * (K + U) - D * K := by ring
      _ = K * P * Q - Polynomial.C H₁ * K₁ - D * K := by
        rw [hfactor]
        ring
      _ = K * (P * Q) - Polynomial.C H₁ * K₁ - D * K := by ring
      _ = K * (D + Polynomial.C H) - Polynomial.C H₁ * K₁ - D * K := by
        rw [hfixed']
      _ = Polynomial.C H * K - Polynomial.C H₁ * K₁ := by ring
  have hUzero : U = 0 := by
    by_contra hUne
    have hDne : D ≠ 0 :=
      (sixNodeNodalPolynomial_isMonicOfDegree lam).monic.ne_zero
    have hDUdegree : (D * U).natDegree = D.natDegree + U.natDegree :=
      Polynomial.natDegree_mul hDne hUne
    have hrightDegree :
        (Polynomial.C H * K - Polynomial.C H₁ * K₁).natDegree ≤ 2 := by
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le
      · exact (Polynomial.natDegree_C_mul_le H K).trans
          hK.natDegree_eq.le
      · exact (Polynomial.natDegree_C_mul_le H₁ K₁).trans
          hK₁.natDegree_eq.le
    have hge : 6 ≤ (D * U).natDegree := by
      rw [hDUdegree,
        (sixNodeNodalPolynomial_isMonicOfDegree lam).natDegree_eq]
      omega
    rw [hDU] at hge
    omega
  have hscaled : Polynomial.C H * K = Polynomial.C H₁ * K₁ := by
    rw [hUzero, mul_zero] at hDU
    exact sub_eq_zero.mp hDU.symm
  have hHeq : H₁ = H := by
    have hcoeff := congrArg (fun F : Polynomial ℝ ↦ F.coeff 2) hscaled
    have hKcoeff : K.coeff 2 = 1 := by
      rw [← hK.natDegree_eq]
      exact hK.monic.coeff_natDegree
    have hK₁coeff : K₁.coeff 2 = 1 := by
      rw [← hK₁.natDegree_eq]
      exact hK₁.monic.coeff_natDegree
    simpa [Polynomial.coeff_C_mul, hKcoeff, hK₁coeff] using hcoeff.symm
  have hKeq : K₁ = K := by
    rw [hHeq] at hscaled
    exact (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr henergy)
      hscaled).symm
  exact ⟨by simpa [H, H₁] using hHeq,
    by simpa [K, K₁] using hKeq,
    by simpa [U] using hUzero⟩

/-- All four denominator conditions persist along every affine weight line
through a boundary-regular point. -/
theorem eventually_sixNodeAffineWeightLine_regular_denominators
    {lam w z : Fin 6 → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 lam
          (sixNodeAffineWeightLine w z s)).det ≠ 0 ∧
      threeStepWeightEnergy lam
          (sixNodeAffineWeightLine w z s) ≠ 0 ∧
      (finiteMomentGram 3 lam
          (threeStepWeightMap lam
            (sixNodeAffineWeightLine w z s))).det ≠ 0 ∧
      threeStepWeightEnergy lam
          (threeStepWeightMap lam
            (sixNodeAffineWeightLine w z s)) ≠ 0 := by
  have hline : Filter.Tendsto (sixNodeAffineWeightLine w z)
      (nhds 0) (nhds w) := by
    simpa using (hasDerivAt_sixNodeAffineWeightLine w z).continuousAt.tendsto
  have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap lam) w :=
    contDiffAt_threeStepWeightMap lam hdet henergy
  have hdetT : Filter.Tendsto
      (fun s ↦ (finiteMomentGram 3 lam
        (sixNodeAffineWeightLine w z s)).det)
      (nhds 0) (nhds (finiteMomentGram 3 lam w).det) :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hline
  have henergyT : Filter.Tendsto
      (fun s ↦ threeStepWeightEnergy lam
        (sixNodeAffineWeightLine w z s))
      (nhds 0) (nhds (threeStepWeightEnergy lam w)) :=
    (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp hline
  have hnextT : Filter.Tendsto
      (fun s ↦ threeStepWeightMap lam
        (sixNodeAffineWeightLine w z s))
      (nhds 0) (nhds (threeStepWeightMap lam w)) :=
    hmap.continuousAt.tendsto.comp hline
  have hdetNextT : Filter.Tendsto
      (fun s ↦ (finiteMomentGram 3 lam
        (threeStepWeightMap lam
          (sixNodeAffineWeightLine w z s))).det)
      (nhds 0)
      (nhds (finiteMomentGram 3 lam
        (threeStepWeightMap lam w)).det) :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hnextT
  have henergyNextT : Filter.Tendsto
      (fun s ↦ threeStepWeightEnergy lam
        (threeStepWeightMap lam
          (sixNodeAffineWeightLine w z s)))
      (nhds 0)
      (nhds (threeStepWeightEnergy lam
        (threeStepWeightMap lam w))) :=
    (contDiffAt_threeStepWeightEnergy lam hdetNext).continuousAt.tendsto.comp
      hnextT
  filter_upwards
    [hdetT.eventually (eventually_ne_nhds hdet),
      henergyT.eventually (eventually_ne_nhds henergy),
      hdetNextT.eventually (eventually_ne_nhds hdetNext),
      henergyNextT.eventually (eventually_ne_nhds henergyNext)] with
      s hsdet hsenergy hsdetNext hsenergyNext
  exact ⟨hsdet, hsenergy, hsdetNext, hsenergyNext⟩

/-- Boundary-regular differentiation of the exact recovery equation. -/
theorem sixNode_explicit_recovery_directional_identity_of_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (i : Fin 6) :
    z i * (sixNodeCanonicalCubic lam w).eval (lam i) +
        w i *
          (sixNodeCubicDirectionalVariation
            (sixNodeCanonicalCubic lam) w z).eval (lam i) =
      (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z *
          sixNodeNodalWeight lam i *
          (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) +
        threeStepWeightEnergy lam w * sixNodeNodalWeight lam i *
          (sixNodeMonicQuadraticDirectionalVariation
            (sixNodeExplicitRecoveredQuadratic lam) w z).eval (lam i) := by
  have hregular : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (sixNodeAffineWeightLine w z s)).det ≠ 0 ∧
      threeStepWeightEnergy lam (sixNodeAffineWeightLine w z s) ≠ 0 := by
    have hline : Filter.Tendsto (sixNodeAffineWeightLine w z)
        (nhds 0) (nhds w) := by
      simpa using
        (hasDerivAt_sixNodeAffineWeightLine w z).continuousAt.tendsto
    have hdetT :=
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hline
    have henergyT :=
      (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp hline
    filter_upwards
      [hdetT.eventually (eventually_ne_nhds hdet),
        henergyT.eventually (eventually_ne_nhds henergy)] with
        s hsdet hsenergy
    exact ⟨hsdet, hsenergy⟩
  have hPmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree
        (sixNodeCanonicalCubic lam (sixNodeAffineWeightLine w z s)) 3 :=
    Filter.Eventually.of_forall fun s ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam _
  have hKmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree
        (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeAffineWeightLine w z s)) 2 := by
    filter_upwards [hregular] with s hs
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hs.1 hs.2
  have hPdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt (by simp)
  have hKdiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦
        (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet henergy j).differentiableAt (by simp)
  have hPline := hasDerivAt_monicCubicFamily_eval_alongLine
    hPmono hPdiff (lam i)
  have hKline := hasDerivAt_monicQuadraticFamily_eval_alongLine
    hKmono hKdiff (lam i)
  have hHdiff : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v) w :=
    (contDiffAt_threeStepWeightEnergy lam hdet).differentiableAt (by simp)
  have hHline :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hHdiff
  have hleft :=
    (hasDerivAt_sixNodeAffineWeightLine_apply w z i).mul hPline
  have hright :=
    (hHline.mul_const (sixNodeNodalWeight lam i)).mul hKline
  have heq :
      (fun s ↦ sixNodeAffineWeightLine w z s i *
        (sixNodeCanonicalCubic lam
          (sixNodeAffineWeightLine w z s)).eval (lam i)) =ᶠ[nhds 0]
      (fun s ↦ threeStepWeightEnergy lam
          (sixNodeAffineWeightLine w z s) * sixNodeNodalWeight lam i *
        (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeAffineWeightLine w z s)).eval (lam i)) := by
    filter_upwards [hregular] with s hs
    exact sixNode_explicit_recovery_identity_of_regular
      hlam hs.1 hs.2 i
  have hderiv := hleft.unique (hright.congr_of_eventuallyEq heq)
  simpa [sixNodeAffineWeightLine_zero] using hderiv

/-- Boundary-regular differentiation of the exact canonical factor
identity. -/
theorem sixNode_explicit_factor_directional_identity_of_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (t : ℝ) :
    (sixNodeMonicQuadraticDirectionalVariation
          (sixNodeExplicitRecoveredQuadratic lam) w z).eval t *
          (sixNodeCanonicalCubic lam w).eval t *
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval t +
        (sixNodeExplicitRecoveredQuadratic lam w).eval t *
          (sixNodeCubicDirectionalVariation
            (sixNodeCanonicalCubic lam) w z).eval t *
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval t +
        (sixNodeExplicitRecoveredQuadratic lam w).eval t *
          (sixNodeCanonicalCubic lam w).eval t *
          (sixNodeCubicDirectionalVariation
            (fun v ↦ sixNodeCanonicalCubic lam
              (threeStepWeightMap lam v)) w z).eval t =
      (sixNodeNodalPolynomial lam).eval t *
        ((sixNodeMonicQuadraticDirectionalVariation
            (sixNodeExplicitRecoveredQuadratic lam) w z).eval t +
          (sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) w z).eval t) +
        (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
          (threeStepWeightMap lam v)) w) z *
          (sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightMap lam w)).eval t +
        threeStepWeightEnergy lam (threeStepWeightMap lam w) *
          (sixNodeMonicQuadraticDirectionalVariation
            (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
              (threeStepWeightMap lam v)) w z).eval t := by
  let line := sixNodeAffineWeightLine w z
  let w₁ := threeStepWeightMap lam w
  let P : (Fin 6 → ℝ) → Polynomial ℝ := sixNodeCanonicalCubic lam
  let Q : (Fin 6 → ℝ) → Polynomial ℝ :=
    fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v)
  let K : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitRecoveredQuadratic lam
  let K₁ : (Fin 6 → ℝ) → Polynomial ℝ :=
    fun v ↦ sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam v)
  let U : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitFactorNormal lam
  let H₁ : (Fin 6 → ℝ) → ℝ :=
    fun v ↦ threeStepWeightEnergy lam (threeStepWeightMap lam v)
  have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap lam) w :=
    contDiffAt_threeStepWeightMap lam hdet henergy
  have hregular :=
    eventually_sixNodeAffineWeightLine_regular_denominators
      (z := z) hdet henergy hdetNext henergyNext
  have hPmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (P (line s)) 3 :=
    Filter.Eventually.of_forall fun s ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam _
  have hQmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (Q (line s)) 3 :=
    Filter.Eventually.of_forall fun s ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam _
  have hKmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (K (line s)) 2 := by
    filter_upwards [hregular] with s hs
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hs.1 hs.2.1
  have hK₁mono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (K₁ (line s)) 2 := by
    filter_upwards [hregular] with s hs
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hs.2.2.1 hs.2.2.2
  have hUaffine : ∀ᶠ s in nhds (0 : ℝ),
      (U (line s)).natDegree ≤ 1 := by
    filter_upwards [hregular] with s hs
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hPdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (P v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt (by simp)
  have hQdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (Q v).coeff (j : ℕ)) w := by
    change DifferentiableAt ℝ
      ((fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) ∘
        threeStepWeightMap lam) w
    exact ContDiffAt.differentiableAt
      ((contDiffAt_sixNodeCanonicalCubic_coeff hdetNext j).comp w hmap)
      (by simp)
  have hKdiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (K v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet henergy j).differentiableAt (by simp)
  have hK₁diff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (K₁ v).coeff (j : ℕ)) w := by
    change DifferentiableAt ℝ
      ((fun v ↦
        (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) ∘
          threeStepWeightMap lam) w
    exact ContDiffAt.differentiableAt
      ((contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
        hlam hdetNext henergyNext j).comp w hmap) (by simp)
  have hUdiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (U v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j).differentiableAt (by simp)
  have hH₁diff : DifferentiableAt ℝ H₁ w := by
    change DifferentiableAt ℝ
      ((fun v ↦ threeStepWeightEnergy lam v) ∘
        threeStepWeightMap lam) w
    exact ContDiffAt.differentiableAt
      ((contDiffAt_threeStepWeightEnergy lam hdetNext).comp w hmap)
      (by simp)
  have hPline := hasDerivAt_monicCubicFamily_eval_alongLine
    hPmono hPdiff t
  have hQline := hasDerivAt_monicCubicFamily_eval_alongLine
    hQmono hQdiff t
  have hKline := hasDerivAt_monicQuadraticFamily_eval_alongLine
    hKmono hKdiff t
  have hK₁line := hasDerivAt_monicQuadraticFamily_eval_alongLine
    hK₁mono hK₁diff t
  have hUline := hasDerivAt_affinePolynomialFamily_eval_alongLine
    hUaffine hUdiff t
  have hH₁line :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hH₁diff
  have hleft := (hKline.mul hPline).mul hQline
  have hright :=
    ((hasDerivAt_const (x := (0 : ℝ))
        ((sixNodeNodalPolynomial lam).eval t)).mul (hKline.add hUline)).add
      (hH₁line.mul hK₁line)
  have heq :
      (fun s ↦ (K (line s)).eval t * (P (line s)).eval t *
        (Q (line s)).eval t) =ᶠ[nhds 0]
      (fun s ↦ (sixNodeNodalPolynomial lam).eval t *
          ((K (line s)).eval t + (U (line s)).eval t) +
        H₁ (line s) * (K₁ (line s)).eval t) := by
    filter_upwards [hregular] with s hs
    have hfactor := sixNode_explicit_factor_identity_of_regular
      hlam hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    have ht := congrArg (fun F : Polynomial ℝ ↦ F.eval t) hfactor
    simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      P, Q, K, K₁, U, H₁, line] using ht
  have hderiv := hleft.unique (hright.congr_of_eventuallyEq heq)
  dsimp [P, Q, K, K₁, U, H₁, line] at hderiv
  simp only [sixNodeAffineWeightLine_zero] at hderiv
  convert hderiv using 1 <;> ring

/-- Probability normalization in boundary-regular recovered fixed-sheet
coordinates. -/
theorem sixNode_explicit_fixedSheet_mass_of_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    ∑ i : Fin 6, sixNodeNodalWeight lam i *
        (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) *
        (sixNodeCanonicalCubic lam
          (threeStepWeightMap lam w)).eval (lam i) = 1 := by
  calc
    (∑ i : Fin 6, sixNodeNodalWeight lam i *
        (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) *
        (sixNodeCanonicalCubic lam
          (threeStepWeightMap lam w)).eval (lam i)) =
        ∑ i : Fin 6, w i := by
      apply Finset.sum_congr rfl
      intro i _
      have hrec := sixNode_explicit_recovery_identity_of_regular
        hlam hdet henergy i
      have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
      apply mul_left_cancel₀ henergy
      calc
        threeStepWeightEnergy lam w *
            (sixNodeNodalWeight lam i *
              (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) *
              (sixNodeCanonicalCubic lam
                (threeStepWeightMap lam w)).eval (lam i)) =
            (threeStepWeightEnergy lam w * sixNodeNodalWeight lam i *
              (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i)) *
              (sixNodeCanonicalCubic lam
                (threeStepWeightMap lam w)).eval (lam i) := by ring
        _ = (w i * (sixNodeCanonicalCubic lam w).eval (lam i)) *
              (sixNodeCanonicalCubic lam
                (threeStepWeightMap lam w)).eval (lam i) := by rw [← hrec]
        _ = w i * ((sixNodeCanonicalCubic lam w).eval (lam i) *
              (sixNodeCanonicalCubic lam
                (threeStepWeightMap lam w)).eval (lam i)) := by ring
        _ = w i * threeStepWeightEnergy lam w := by rw [hprod]
        _ = threeStepWeightEnergy lam w * w i := by ring
    _ = 1 := hsum

/-- Componentwise interpretation of a vanishing explicit coordinate
derivative on the boundary-regular locus. -/
theorem sixNodeExplicitFactorCoordinates_fderiv_kernel_components_of_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hker : (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) z = 0) :
    (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z = 0 ∧
      (∀ j : Fin 2,
        (fderiv ℝ (fun v ↦
          (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w) z = 0) ∧
      (∀ j : Fin 2,
        (fderiv ℝ (fun v ↦
          (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z = 0) := by
  let H : (Fin 6 → ℝ) → ℝ := fun v ↦ threeStepWeightEnergy lam v
  let KC : (Fin 6 → ℝ) → Fin 2 → ℝ :=
    sixNodeExplicitRecoveredQuadraticCoefficients lam
  let UC : (Fin 6 → ℝ) → Fin 2 → ℝ :=
    sixNodeExplicitFactorNormalCoefficients lam
  have hcoord : DifferentiableAt ℝ
      (sixNodeExplicitFactorCoordinates lam) w :=
    (contDiffAt_sixNodeExplicitFactorCoordinates_of_regular
      hlam hdet henergy hdetNext henergyNext).differentiableAt (by simp)
  have hcoord' : DifferentiableAt ℝ (fun v ↦ (H v, KC v, UC v)) w := by
    change DifferentiableAt ℝ (sixNodeExplicitFactorCoordinates lam) w
    exact hcoord
  have hHdiff : DifferentiableAt ℝ H w := hcoord'.fst
  have hKCdiff : DifferentiableAt ℝ KC w := hcoord'.snd.fst
  have hUCdiff : DifferentiableAt ℝ UC w := hcoord'.snd.snd
  have hfderiv :
      fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w =
        (fderiv ℝ H w).prod
          ((fderiv ℝ KC w).prod (fderiv ℝ UC w)) := by
    have hKU := hKCdiff.fderiv_prodMk hUCdiff
    have hfull := hHdiff.fderiv_prodMk (hKCdiff.prodMk hUCdiff)
    rw [hKU] at hfull
    rw [show sixNodeExplicitFactorCoordinates lam =
        (fun v ↦ (H v, KC v, UC v)) by
      funext v
      rfl]
    exact hfull
  rw [hfderiv] at hker
  have hH : (fderiv ℝ H w) z = 0 := congrArg Prod.fst hker
  have hKC : (fderiv ℝ KC w) z = 0 :=
    congrArg (fun x ↦ x.2.1) hker
  have hUC : (fderiv ℝ UC w) z = 0 :=
    congrArg (fun x ↦ x.2.2) hker
  refine ⟨by simpa [H] using hH, ?_, ?_⟩
  · intro j
    have hj := congrFun hKC j
    calc
      (fderiv ℝ (fun v ↦
          (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w) z =
          ((ContinuousLinearMap.proj j).comp (fderiv ℝ KC w)) z := by
        exact congrArg (fun L ↦ L z) (fderiv_apply hKCdiff j)
      _ = (fderiv ℝ KC w) z j := rfl
      _ = 0 := by simpa using hj
  · intro j
    have hj := congrFun hUC j
    calc
      (fderiv ℝ (fun v ↦
          (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z =
          ((ContinuousLinearMap.proj j).comp (fderiv ℝ UC w)) z := by
        exact congrArg (fun L ↦ L z) (fderiv_apply hUCdiff j)
      _ = (fderiv ℝ UC w) z j := rfl
      _ = 0 := by simpa using hj

/-- The full explicit factor-coordinate differential remains injective at a
clean boundary fixed-sheet point.  Positivity is replaced by the exact
regularity of the current and next moment systems. -/
theorem sixNodeExplicitFactorCoordinateTangentFDeriv_ker_eq_zero_of_regular_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (z : SixNodeProbabilityTangent)
    (hker : sixNodeExplicitFactorCoordinateTangentFDeriv lam w z = 0) :
    z = 0 := by
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let p := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) w z.1
  let q := sixNodeCubicDirectionalVariation
    (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v)) w z.1
  let k₁ := sixNodeMonicQuadraticDirectionalVariation
    (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam v)) w z.1
  let eta := (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
    (threeStepWeightMap lam v)) w) z.1
  have hker' :
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) z.1 = 0 := by
    simpa [sixNodeExplicitFactorCoordinateTangentFDeriv] using hker
  obtain ⟨hdH, hdK, hdU⟩ :=
    sixNodeExplicitFactorCoordinates_fderiv_kernel_components_of_regular
      hlam hdet henergy hdetNext henergyNext hker'
  have hkzero : sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) w z.1 = 0 :=
    sixNodeMonicQuadraticDirectionalVariation_eq_zero hdK
  have huzero : sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w z.1 = 0 :=
    sixNodeAffinePolynomialDirectionalVariation_eq_zero hdU
  obtain ⟨hHnext, hKnext, _hUbase⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed
  have hPne (i : Fin 6) : P.eval (lam i) ≠ 0 := by
    have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
    intro hzero
    rw [show (sixNodeCanonicalCubic lam w).eval (lam i) =
        P.eval (lam i) by rfl, hzero, zero_mul] at hprod
    exact henergy hprod.symm
  have hrecDir (i : Fin 6) :
      z.1 i * P.eval (lam i) + w i * p.eval (lam i) = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := z.1) hlam hdet henergy i
    rw [hdH, hkzero] at hi
    simpa [P, p] using hi
  have hzsum : ∑ i : Fin 6, z.1 i = 0 := z.2
  have hmassTangent :
      ∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
        p.eval (lam i) / P.eval (lam i) ^ 2 = 0 := by
    have hterm (i : Fin 6) :
        sixNodeNodalWeight lam i * K.eval (lam i) * p.eval (lam i) /
            P.eval (lam i) ^ 2 =
          -(z.1 i) / threeStepWeightEnergy lam w := by
      have hrec := sixNode_explicit_recovery_identity_of_regular
        hlam hdet henergy i
      change w i * P.eval (lam i) =
        threeStepWeightEnergy lam w * sixNodeNodalWeight lam i *
          K.eval (lam i) at hrec
      field_simp [hPne i, henergy]
      linear_combination -(p.eval (lam i)) * hrec +
        P.eval (lam i) * hrecDir i
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_neg_distrib, hzsum]
    simp
  have hmass :
      ∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
        Q.eval (lam i) = 1 := by
    simpa [K, Q] using sixNode_explicit_fixedSheet_mass_of_regular
      hlam hdet henergy hsum hfixed
  have hfactor : K * (Q * p + P * q) =
      Polynomial.C eta * K +
        Polynomial.C (threeStepWeightEnergy lam w) * k₁ := by
    apply Polynomial.funext
    intro t
    have ht := sixNode_explicit_factor_directional_identity_of_regular
      (z := z.1) hlam hdet henergy hdetNext henergyNext t
    rw [hkzero, huzero, hHnext, hKnext] at ht
    simp only [Polynomial.eval_zero, zero_mul, zero_add] at ht
    dsimp [P, Q, K, p, q, k₁, eta]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    convert ht using 1 <;> ring
  have hkernel := sixNode_cleanFixedSheet_coordinateKernel hlam
    (sixNodeCanonicalCubic_isMonicOfDegree lam w)
    (sixNodeCanonicalCubic_isMonicOfDegree lam (threeStepWeightMap lam w))
    hcoprime
    (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy)
    (sixNodeCubicDirectionalVariation_natDegree_le_two _ _ _)
    (sixNodeCubicDirectionalVariation_natDegree_le_two _ _ _)
    (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
    henergy hfixed hmass hmassTangent hfactor
  have hpzero : p = 0 := hkernel.1
  apply Subtype.ext
  funext i
  have hi := hrecDir i
  rw [hpzero] at hi
  simpa using
    (mul_eq_zero.mp (by simpa using hi)).resolve_right (hPne i)

/-- Injectivity form of the preceding boundary differential theorem. -/
theorem sixNodeExplicitFactorCoordinateTangentFDeriv_injective_of_regular_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    Function.Injective
      (sixNodeExplicitFactorCoordinateTangentFDeriv lam w) := by
  intro x y hxy
  have hsub :
      sixNodeExplicitFactorCoordinateTangentFDeriv lam w (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hzero :=
    sixNodeExplicitFactorCoordinateTangentFDeriv_ker_eq_zero_of_regular_cleanFixedSheet
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
      (x - y) hsub
  exact sub_eq_zero.mp hzero

/-- Boundary version of the full five-dimensional factor-coordinate linear
equivalence. -/
noncomputable def sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    SixNodeProbabilityTangent ≃L[ℝ] SixNodeFactorCoordinateSpace :=
  (sixNode_coordinateLinearEquivOfInjective
    (sixNodeExplicitFactorCoordinateTangentFDeriv lam w).toLinearMap
    (sixNodeExplicitFactorCoordinateTangentFDeriv_injective_of_regular_cleanFixedSheet
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime)).toContinuousLinearEquiv

/-! ## Three retained coordinates at a two-face zero section -/

/-- One passive energy coordinate and the two values of the affine normal. -/
abbrev SixNodeBoundaryPassiveNormalSpace := ℝ × (Fin 2 → ℝ)

/-- Linear projection from the five factor coordinates to energy and the
normal evaluated at two fixed spectral nodes. -/
def sixNodeBoundaryFactorProjectionLinear
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) :
    SixNodeFactorCoordinateSpace →ₗ[ℝ] SixNodeBoundaryPassiveNormalSpace where
  toFun c :=
    (c.1, ![c.2.2 1 * lam gamma + c.2.2 0,
      c.2.2 1 * lam beta + c.2.2 0])
  map_add' a b := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> simp <;> ring
  map_smul' a b := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> simp [smul_eq_mul] <;> ring

/-- Continuous version of the fixed-node boundary projection. -/
noncomputable def sixNodeBoundaryFactorProjection
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) :
    SixNodeFactorCoordinateSpace →L[ℝ] SixNodeBoundaryPassiveNormalSpace :=
  (sixNodeBoundaryFactorProjectionLinear lam gamma beta).toContinuousLinearMap

@[simp]
theorem sixNodeBoundaryFactorProjection_apply
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (c : SixNodeFactorCoordinateSpace) :
    sixNodeBoundaryFactorProjection lam gamma beta c =
      (c.1, ![c.2.2 1 * lam gamma + c.2.2 0,
        c.2.2 1 * lam beta + c.2.2 0]) := rfl

/-- Root values converted to affine coefficients are a right inverse of the
fixed-node projection. -/
theorem sixNodeBoundaryFactorProjection_rootValues
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {gamma beta : Fin 6} (hgb : gamma ≠ beta)
    (H : ℝ) (z : Fin 2 → ℝ) :
    sixNodeBoundaryFactorProjection lam gamma beta
        (H, 0,
          sixNodeRootValuesToAffineCoefficients
            (lam gamma) (lam beta) z) =
      (H, z) := by
  have hne : lam gamma ≠ lam beta := hlam.ne hgb
  apply Prod.ext
  · rfl
  · funext j
    fin_cases j
    · change
        (sixNodeAffineFromRootValues (lam gamma) (lam beta) z).coeff 1 *
              lam gamma +
            (sixNodeAffineFromRootValues (lam gamma) (lam beta) z).coeff 0 =
          z 0
      rw [← affinePolynomial_eval_eq_coefficients
        (sixNodeAffineFromRootValues_natDegree_le_one _ _ _) (lam gamma)]
      exact sixNodeAffineFromRootValues_eval_rho hne z
    · change
        (sixNodeAffineFromRootValues (lam gamma) (lam beta) z).coeff 1 *
              lam beta +
            (sixNodeAffineFromRootValues (lam gamma) (lam beta) z).coeff 0 =
          z 1
      rw [← affinePolynomial_eval_eq_coefficients
        (sixNodeAffineFromRootValues_natDegree_le_one _ _ _) (lam beta)]
      exact sixNodeAffineFromRootValues_eval_sigma hne z

/-- Explicit tuple formula for the derivative of all five factor
coordinates on the regular locus. -/
theorem sixNodeExplicitFactorCoordinates_fderiv_apply_eq_of_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) z =
      ((fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z,
        (fun j : Fin 2 ↦
          (fderiv ℝ (fun v ↦
            (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w) z),
        (fun j : Fin 2 ↦
          (fderiv ℝ (fun v ↦
            (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z)) := by
  let H : (Fin 6 → ℝ) → ℝ := fun v ↦ threeStepWeightEnergy lam v
  let KC : (Fin 6 → ℝ) → Fin 2 → ℝ :=
    sixNodeExplicitRecoveredQuadraticCoefficients lam
  let UC : (Fin 6 → ℝ) → Fin 2 → ℝ :=
    sixNodeExplicitFactorNormalCoefficients lam
  have hcoord : DifferentiableAt ℝ
      (sixNodeExplicitFactorCoordinates lam) w :=
    (contDiffAt_sixNodeExplicitFactorCoordinates_of_regular
      hlam hdet henergy hdetNext henergyNext).differentiableAt (by simp)
  have hcoord' : DifferentiableAt ℝ (fun v ↦ (H v, KC v, UC v)) w := by
    exact hcoord
  have hHdiff : DifferentiableAt ℝ H w := hcoord'.fst
  have hKCdiff : DifferentiableAt ℝ KC w := hcoord'.snd.fst
  have hUCdiff : DifferentiableAt ℝ UC w := hcoord'.snd.snd
  have hKU := hKCdiff.fderiv_prodMk hUCdiff
  have hfull := hHdiff.fderiv_prodMk (hKCdiff.prodMk hUCdiff)
  rw [hKU] at hfull
  have hfull' : fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w =
      (fderiv ℝ H w).prod
        ((fderiv ℝ KC w).prod (fderiv ℝ UC w)) := by
    exact hfull
  rw [hfull']
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext j
      change (fderiv ℝ KC w) z j =
        (fderiv ℝ (fun v ↦ KC v j) w) z
      exact (congrArg (fun L ↦ L z) (fderiv_apply hKCdiff j)).symm
    · funext j
      change (fderiv ℝ UC w) z j =
        (fderiv ℝ (fun v ↦ UC v j) w) z
      exact (congrArg (fun L ↦ L z) (fderiv_apply hUCdiff j)).symm

/-- Retained affine weights at the zero-amplitude face. -/
def sixNodeBoundaryRetainedWeight
    (base : Fin 6 → ℝ) {gamma beta : Fin 6}
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) : Fin 6 → ℝ :=
  base + v.1

@[simp]
theorem sixNodeBoundaryRetainedWeight_zero
    (base : Fin 6 → ℝ) (gamma beta : Fin 6) :
    sixNodeBoundaryRetainedWeight base
      (0 : sixNodeSignedEndpointRetainedTangent gamma beta) = base := by
  simp [sixNodeBoundaryRetainedWeight]

/-- The three retained factor coordinates at a two-face zero section. -/
def sixNodeBoundaryRetainedCoordinateMap
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) :
    SixNodeBoundaryPassiveNormalSpace :=
  sixNodeBoundaryFactorProjection lam gamma beta
    (sixNodeExplicitFactorCoordinates lam
      (sixNodeBoundaryRetainedWeight base v))

/-- Actual derivative of the retained coordinate map. -/
def sixNodeBoundaryRetainedCoordinateFDeriv
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6) :
    sixNodeSignedEndpointRetainedTangent gamma beta →L[ℝ]
      SixNodeBoundaryPassiveNormalSpace :=
  (sixNodeBoundaryFactorProjection lam gamma beta).comp
    ((fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base).comp
      (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL)

/-- The displayed retained derivative is the actual Fréchet derivative. -/
theorem hasFDerivAt_sixNodeBoundaryRetainedCoordinateMap_of_regular
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    HasFDerivAt
      (sixNodeBoundaryRetainedCoordinateMap lam base gamma beta)
      (sixNodeBoundaryRetainedCoordinateFDeriv lam base gamma beta) 0 := by
  have hweight : HasFDerivAt
      (sixNodeBoundaryRetainedWeight base)
      (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL 0 := by
    simpa [sixNodeBoundaryRetainedWeight] using
      (hasFDerivAt_const (x :=
        (0 : sixNodeSignedEndpointRetainedTangent gamma beta)) base).add
        (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL.hasFDerivAt
  have hcoord : HasFDerivAt (sixNodeExplicitFactorCoordinates lam)
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base) base :=
    ((contDiffAt_sixNodeExplicitFactorCoordinates_of_regular
      hlam hdet henergy hdetNext henergyNext).differentiableAt
        (by simp)).hasFDerivAt
  have hcoord0 : HasFDerivAt (sixNodeExplicitFactorCoordinates lam)
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base)
      (sixNodeBoundaryRetainedWeight base
        (0 : sixNodeSignedEndpointRetainedTangent gamma beta)) := by
    simpa using hcoord
  have hcomp := hcoord0.comp 0 hweight
  have hfull :=
    (sixNodeBoundaryFactorProjection lam gamma beta).hasFDerivAt.comp 0 hcomp
  change HasFDerivAt
    (fun x ↦ sixNodeBoundaryFactorProjection lam gamma beta
      (sixNodeExplicitFactorCoordinates lam
        (sixNodeBoundaryRetainedWeight base x)))
    (sixNodeBoundaryFactorProjection lam gamma beta ∘L
      fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base ∘L
        (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL) 0
  exact hfull

/-- Smoothness of the retained coordinate map. -/
theorem contDiffAt_sixNodeBoundaryRetainedCoordinateMap_of_regular
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeBoundaryRetainedCoordinateMap lam base gamma beta) 0 := by
  have hweight : ContDiffAt ℝ ⊤
      (sixNodeBoundaryRetainedWeight base)
      (0 : sixNodeSignedEndpointRetainedTangent gamma beta) := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : sixNodeSignedEndpointRetainedTangent gamma beta ↦ base) 0 :=
      contDiffAt_const
    have hsub : ContDiffAt ℝ ⊤
        (fun v : sixNodeSignedEndpointRetainedTangent gamma beta ↦
          (v.1 : Fin 6 → ℝ)) 0 :=
      (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ ⊤
      (fun v : sixNodeSignedEndpointRetainedTangent gamma beta ↦
        base + (v.1 : Fin 6 → ℝ)) 0
    exact hconst.add hsub
  have hcoord0 : ContDiffAt ℝ ⊤ (sixNodeExplicitFactorCoordinates lam)
      (sixNodeBoundaryRetainedWeight base
        (0 : sixNodeSignedEndpointRetainedTangent gamma beta)) := by
    simpa using contDiffAt_sixNodeExplicitFactorCoordinates_of_regular
      hlam hdet henergy hdetNext henergyNext
  have hcomp := hcoord0.comp 0 hweight
  have hfull :=
    (sixNodeBoundaryFactorProjection lam gamma beta).contDiff.contDiffAt.comp
      0 hcomp
  change ContDiffAt ℝ ⊤
    (fun x ↦ sixNodeBoundaryFactorProjection lam gamma beta
      (sixNodeExplicitFactorCoordinates lam
        (sixNodeBoundaryRetainedWeight base x))) 0
  exact hfull

/-- The retained three-coordinate derivative is injective at a clean
two-face fixed-sheet point.  The two missing quadratic-coordinate
derivatives vanish because the retained tangent keeps both zero weights
zero; recovery then forces the quadratic variation to vanish at its two
distinct roots. -/
theorem sixNodeBoundaryRetainedCoordinateFDeriv_injective
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    Function.Injective
      (sixNodeBoundaryRetainedCoordinateFDeriv lam base gamma beta) := by
  intro v v' hvv'
  have hsub : sixNodeBoundaryRetainedCoordinateFDeriv
      lam base gamma beta (v - v') = 0 := by
    rw [map_sub, hvv', sub_self]
  let u : sixNodeSignedEndpointRetainedTangent gamma beta := v - v'
  have hu : sixNodeBoundaryRetainedCoordinateFDeriv
      lam base gamma beta u = 0 := hsub
  let dK := sixNodeMonicQuadraticDirectionalVariation
    (sixNodeExplicitRecoveredQuadratic lam) base u.1
  let dU := sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam) base u.1
  have htuple := sixNodeExplicitFactorCoordinates_fderiv_apply_eq_of_regular
    (z := u.1) hlam hdet henergy hdetNext henergyNext
  have hprojection : sixNodeBoundaryFactorProjection lam gamma beta
      ((fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base) u.1) = 0 := by
    simpa [sixNodeBoundaryRetainedCoordinateFDeriv] using hu
  rw [htuple, sixNodeBoundaryFactorProjection_apply] at hprojection
  have hdH :
      (fderiv ℝ (fun a ↦ threeStepWeightEnergy lam a) base) u.1 = 0 := by
    simpa using congrArg Prod.fst hprojection
  have hdUgammaRaw :=
    congrArg (fun a : SixNodeBoundaryPassiveNormalSpace ↦ a.2 0)
      hprojection
  have hdUbetaRaw :=
    congrArg (fun a : SixNodeBoundaryPassiveNormalSpace ↦ a.2 1)
      hprojection
  have hdUgamma : dU.eval (lam gamma) = 0 := by
    rw [affinePolynomial_eval_eq_coefficients
      (sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one
        _ _ _) (lam gamma)]
    simpa [dU, sixNodeAffinePolynomialDirectionalVariation] using
      hdUgammaRaw
  have hdUbeta : dU.eval (lam beta) = 0 := by
    rw [affinePolynomial_eval_eq_coefficients
      (sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one
        _ _ _) (lam beta)]
    simpa [dU, sixNodeAffinePolynomialDirectionalVariation] using
      hdUbetaRaw
  have hKbase :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hKgamma :
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam gamma) = 0 := by
    rw [hKbase]
    simp
  have hKbeta :
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam beta) = 0 := by
    rw [hKbase]
    simp
  have hdKgamma : dK.eval (lam gamma) = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := u.1) hlam hdet henergy gamma
    rw [u.property.2.1, hbaseGamma, hKgamma] at hi
    simp only [zero_mul, zero_add] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam gamma ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam gamma)
    exact (mul_eq_zero.mp (by simpa [dK, mul_assoc] using hi.symm)).resolve_left
      hcoeff
  have hdKbeta : dK.eval (lam beta) = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := u.1) hlam hdet henergy beta
    rw [u.property.2.2, hbaseBeta, hKbeta] at hi
    simp only [zero_mul, zero_add] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam beta ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam beta)
    exact (mul_eq_zero.mp (by simpa [dK, mul_assoc] using hi.symm)).resolve_left
      hcoeff
  have hdKzero : dK = 0 := by
    have hform := affinePolynomial_eq_of_two_evals
      (R := dK)
      (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
      (hlam.ne hgb)
    rw [hdKgamma, hdKbeta] at hform
    simpa using hform
  have hdUzero : dU = 0 := by
    have hform := affinePolynomial_eq_of_two_evals
      (R := dU)
      (sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one _ _ _)
      (hlam.ne hgb)
    rw [hdUgamma, hdUbeta] at hform
    simpa using hform
  have hdKcoeff (j : Fin 2) :
      (fderiv ℝ (fun a ↦
        (sixNodeExplicitRecoveredQuadratic lam a).coeff (j : ℕ)) base)
          u.1 = 0 := by
    have hj := congrArg (fun P : Polynomial ℝ ↦ P.coeff (j : ℕ))
      hdKzero
    fin_cases j <;>
      simpa [dK, sixNodeMonicQuadraticDirectionalVariation] using hj
  have hdUcoeff (j : Fin 2) :
      (fderiv ℝ (fun a ↦
        (sixNodeExplicitFactorNormal lam a).coeff (j : ℕ)) base)
          u.1 = 0 := by
    have hj := congrArg (fun P : Polynomial ℝ ↦ P.coeff (j : ℕ))
      hdUzero
    fin_cases j <;>
      simpa [dU, sixNodeAffinePolynomialDirectionalVariation] using hj
  have hfull :
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base) u.1 = 0 := by
    rw [htuple]
    apply Prod.ext
    · exact hdH
    · apply Prod.ext
      · funext j
        exact hdKcoeff j
      · funext j
        exact hdUcoeff j
  let ut : SixNodeProbabilityTangent := ⟨u.1, u.property.1⟩
  have hut : sixNodeExplicitFactorCoordinateTangentFDeriv
      lam base ut = 0 := by
    simpa [sixNodeExplicitFactorCoordinateTangentFDeriv, ut] using hfull
  have huzero :=
    sixNodeExplicitFactorCoordinateTangentFDeriv_ker_eq_zero_of_regular_cleanFixedSheet
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime ut hut
  have u_zero : u = 0 := by
    apply Subtype.ext
    simpa [ut] using congrArg Subtype.val huzero
  exact sub_eq_zero.mp u_zero

/-- Surjectivity of the retained derivative.  A prescribed energy and pair
of affine-normal values are embedded into the full five factor coordinates
with zero quadratic variation.  Surjectivity of the full clean differential
produces a probability tangent; differentiated recovery forces its two
omitted entries to be zero, so it is a retained tangent. -/
theorem sixNodeBoundaryRetainedCoordinateFDeriv_surjective
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    Function.Surjective
      (sixNodeBoundaryRetainedCoordinateFDeriv lam base gamma beta) := by
  have hfullInj : Function.Injective
      (sixNodeExplicitFactorCoordinateTangentFDeriv lam base) :=
    sixNodeExplicitFactorCoordinateTangentFDeriv_injective_of_regular_cleanFixedSheet
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have hfullSurj : Function.Surjective
      (sixNodeExplicitFactorCoordinateTangentFDeriv lam base).toLinearMap :=
    sixNode_coordinateLinearMap_surjective_of_injective
      (sixNodeExplicitFactorCoordinateTangentFDeriv lam base).toLinearMap
      hfullInj
  intro y
  let target : SixNodeFactorCoordinateSpace :=
    (y.1, 0, sixNodeRootValuesToAffineCoefficients
      (lam gamma) (lam beta) y.2)
  obtain ⟨z, hz⟩ := hfullSurj target
  have hfull :
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base) z.1 =
        target := by
    simpa [sixNodeExplicitFactorCoordinateTangentFDeriv] using hz
  have htuple := sixNodeExplicitFactorCoordinates_fderiv_apply_eq_of_regular
    (z := z.1) hlam hdet henergy hdetNext henergyNext
  have hdKcoeff (j : Fin 2) :
      (fderiv ℝ (fun a ↦
        (sixNodeExplicitRecoveredQuadratic lam a).coeff (j : ℕ)) base)
          z.1 = 0 := by
    rw [htuple] at hfull
    have hj := congrArg
      (fun a : SixNodeFactorCoordinateSpace ↦ a.2.1 j) hfull
    simpa [target] using hj
  let dK := sixNodeMonicQuadraticDirectionalVariation
    (sixNodeExplicitRecoveredQuadratic lam) base z.1
  have hdKzero : dK = 0 :=
    sixNodeMonicQuadraticDirectionalVariation_eq_zero hdKcoeff
  have hdKzero' : sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) base z.1 = 0 := by
    simpa [dK] using hdKzero
  have hKbase :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hKgamma :
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam gamma) = 0 := by
    rw [hKbase]
    simp
  have hKbeta :
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam beta) = 0 := by
    rw [hKbase]
    simp
  have hPne (i : Fin 6) :
      (sixNodeCanonicalCubic lam base).eval (lam i) ≠ 0 := by
    have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
    intro hzero
    rw [hzero, zero_mul] at hprod
    exact henergy hprod.symm
  have hzgamma : z.1 gamma = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := z.1) hlam hdet henergy gamma
    rw [hbaseGamma, hKgamma, hdKzero'] at hi
    simp only [zero_mul, mul_zero, Polynomial.eval_zero, add_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_right (hPne gamma)
  have hzbeta : z.1 beta = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := z.1) hlam hdet henergy beta
    rw [hbaseBeta, hKbeta, hdKzero'] at hi
    simp only [zero_mul, mul_zero, Polynomial.eval_zero, add_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_right (hPne beta)
  let u : sixNodeSignedEndpointRetainedTangent gamma beta :=
    ⟨z.1, z.property, hzgamma, hzbeta⟩
  refine ⟨u, ?_⟩
  change sixNodeBoundaryFactorProjection lam gamma beta
      ((fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base) u.1) = y
  rw [show u.1 = z.1 by rfl, hfull]
  exact sixNodeBoundaryFactorProjection_rootValues hlam hgb y.1 y.2

/-- The retained differential as a continuous linear equivalence. -/
noncomputable def sixNodeBoundaryRetainedCoordinateLinearEquiv
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    sixNodeSignedEndpointRetainedTangent gamma beta ≃L[ℝ]
      SixNodeBoundaryPassiveNormalSpace :=
  (LinearEquiv.ofBijective
    (sixNodeBoundaryRetainedCoordinateFDeriv
      lam base gamma beta).toLinearMap
    ⟨sixNodeBoundaryRetainedCoordinateFDeriv_injective
        hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
        hsum hfixed hcoprime,
      sixNodeBoundaryRetainedCoordinateFDeriv_surjective
        hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
        hsum hfixed hcoprime⟩).toContinuousLinearEquiv

theorem sixNodeBoundaryRetainedCoordinateLinearEquiv_toContinuousLinearMap
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    (sixNodeBoundaryRetainedCoordinateLinearEquiv
      hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
      hsum hfixed hcoprime :
        sixNodeSignedEndpointRetainedTangent gamma beta →L[ℝ]
          SixNodeBoundaryPassiveNormalSpace) =
      sixNodeBoundaryRetainedCoordinateFDeriv lam base gamma beta := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

end

end ProofProject
