module

public import ProofProject.SixNodeTwoBlockFactorState
public import ProofProject.EvenQuadraticBound
public import ProofProject.SixNodeRootNormalBudget

@[expose] public section


/-!
# One-face divisibility for a six-node root increment

This module separates the lower-root face argument into its exact algebraic
parts.

* A zero squared weight is preserved by each recovered-weight step. Recovery
 then forces the corresponding spectral node to remain a root of the
 returned second-kind quadratic. This is the actual support-face
 invariance.
* In an even signed-amplitude chart, the squared amplitude is represented by
 an innermost polynomial variable. Vanishing on its zero face makes the
 whole root-increment numerator divisible by that variable.
* After this outer division, `sixNode_collisionPromotion_primary` supplies
 the opposite endpoint-gap factor in the pure transverse residual.

The final theorem evaluates the exact factorization as a coefficient-free
remainder inequality. A later compactness argument only has to bound the
promoted coefficient on its chart domain.
-/

namespace ProofProject

noncomputable section

/-! ## Exact support-face invariance -/

theorem IsSixNodeRecoveredWeightStep.weight_zero_persistent
    {lam : Fin 6 → ℝ} {current next : SixNodeFactorPhase lam}
    (hstep : IsSixNodeRecoveredWeightStep current next)
    {i : Fin 6} (hi : current.weight i = 0) :
    next.weight i = 0 := by
  rw [hstep i, hi]
  simp

/-- Recovery at a zero weight forces the associated spectral node to be a
root of the phase's second-kind quadratic. -/
theorem SixNodeFactorPhase.secondKind_eval_node_eq_zero_of_weight_eq_zero
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (phase : SixNodeFactorPhase lam) {i : Fin 6}
    (hi : phase.weight i = 0) :
    phase.secondKind.eval (lam i) = 0 := by
  have hrec := phase.recovery i
  rw [hi, zero_mul] at hrec
  have hprod :
      (phase.energy * sixNodeNodalWeight lam i) *
        phase.secondKind.eval (lam i) = 0 := by
    simpa [mul_assoc] using hrec.symm
  exact (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero phase.energy_ne (sixNode_nodalWeight_ne_zero hlam i))

/-- Of two distinct labelled roots, the first is determined by any further
root known not to equal the second. -/
theorem IsSixNodeReturnedRootPair.first_eq_of_eval_eq_zero
    {K : Polynomial ℝ} {rho sigma gamma : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hroots : IsSixNodeReturnedRootPair K rho sigma)
    (hgamma : K.eval gamma = 0) (hgammaSigma : gamma ≠ sigma) :
    rho = gamma := by
  have hfactor := monicQuadratic_eq_of_returnedRootPair hK hroots
  have hgamma' : (gamma - rho) * (gamma - sigma) = 0 := by
    rw [hfactor] at hgamma
    simpa using hgamma
  have hfirst : gamma - rho = 0 :=
    (mul_eq_zero.mp hgamma').resolve_right
      (sub_ne_zero.mpr hgammaSigma)
  exact (sub_eq_zero.mp hfirst).symm

/-- Actual two-block support-face invariance: if a phase-zero weight is zero,
the returned labelled root at that spectral node is unchanged. -/
theorem twoBlock_lowerRoot_eq_node_of_weight_eq_zero
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {phase0 phase1 phase2 : SixNodeFactorPhase lam}
    (h01 : IsSixNodeRecoveredWeightStep phase0 phase1)
    (h12 : IsSixNodeRecoveredWeightStep phase1 phase2)
    {i : Fin 6} (hi : phase0.weight i = 0)
    {rho2 sigma2 : ℝ}
    (hroots2 : IsSixNodeReturnedRootPair
      phase2.secondKind rho2 sigma2)
    (hnodeSigma : lam i ≠ sigma2) :
    rho2 = lam i := by
  have hi1 : phase1.weight i = 0 := h01.weight_zero_persistent hi
  have hi2 : phase2.weight i = 0 := h12.weight_zero_persistent hi1
  exact hroots2.first_eq_of_eval_eq_zero phase2.secondKind_monic
    (phase2.secondKind_eval_node_eq_zero_of_weight_eq_zero hlam hi2)
    hnodeSigma

theorem twoBlock_lowerRoot_increment_eq_zero_of_weight_eq_zero
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {phase0 phase1 phase2 : SixNodeFactorPhase lam}
    (h01 : IsSixNodeRecoveredWeightStep phase0 phase1)
    (h12 : IsSixNodeRecoveredWeightStep phase1 phase2)
    {i : Fin 6} (hi : phase0.weight i = 0)
    {rho2 sigma2 : ℝ}
    (hroots2 : IsSixNodeReturnedRootPair
      phase2.secondKind rho2 sigma2)
    (hnodeSigma : lam i ≠ sigma2) :
    rho2 - lam i = 0 := by
  rw [twoBlock_lowerRoot_eq_node_of_weight_eq_zero
    hlam h01 h12 hi hroots2 hnodeSigma, sub_self]

/-! ## Exact endpoint-gap recovery relations -/

/-- The analytic unit in endpoint factorization at the left endpoint of the lower root
interval. Its displayed denominator is nonzero on the strict rectangle. -/
def sixNodeLowerLeftEndpointRecoveryUnit
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    (rho sigma : ℝ) : ℝ :=
  phase.energy * sixNodeNodalWeight lam 1 * (sigma - lam 1) /
    (phase.cubic.eval (lam 1) * (lam 2 - rho))

/-- The corresponding unit at the right endpoint of the lower root
interval. -/
def sixNodeLowerRightEndpointRecoveryUnit
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    (rho sigma : ℝ) : ℝ :=
  phase.energy * sixNodeNodalWeight lam 2 * (lam 2 - sigma) /
    (phase.cubic.eval (lam 2) * (rho - lam 1))

/-- Exact recovery identity at `rho = lam 1`, before taking the
endpoint limit. -/
theorem SixNodeFactorPhase.weight_one_eq_lowerGap_mul_leftEndpointUnit
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubic : phase.cubic.eval (lam 1) ≠ 0)
    (hrhoRight : rho ≠ lam 2) :
    phase.weight 1 =
      sixNodeLowerRootGapWeight lam rho *
        sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma := by
  have hrec := phase.recovery 1
  rw [hfactor] at hrec
  simp only [Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at hrec
  calc
    phase.weight 1 =
        phase.energy * sixNodeNodalWeight lam 1 *
          ((lam 1 - rho) * (lam 1 - sigma)) /
            phase.cubic.eval (lam 1) := (eq_div_iff hcubic).2 hrec
    _ = sixNodeLowerRootGapWeight lam rho *
        sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma := by
      unfold sixNodeLowerRootGapWeight
        sixNodeLowerLeftEndpointRecoveryUnit
      field_simp [hcubic, sub_ne_zero.mpr hrhoRight.symm]
      ring

/-- Exact recovery identity at `rho = lam 2`. -/
theorem SixNodeFactorPhase.weight_two_eq_lowerGap_mul_rightEndpointUnit
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubic : phase.cubic.eval (lam 2) ≠ 0)
    (hrhoLeft : rho ≠ lam 1) :
    phase.weight 2 =
      sixNodeLowerRootGapWeight lam rho *
        sixNodeLowerRightEndpointRecoveryUnit phase rho sigma := by
  have hrec := phase.recovery 2
  rw [hfactor] at hrec
  simp only [Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at hrec
  calc
    phase.weight 2 =
        phase.energy * sixNodeNodalWeight lam 2 *
          ((lam 2 - rho) * (lam 2 - sigma)) /
            phase.cubic.eval (lam 2) := (eq_div_iff hcubic).2 hrec
    _ = sixNodeLowerRootGapWeight lam rho *
        sixNodeLowerRightEndpointRecoveryUnit phase rho sigma := by
      unfold sixNodeLowerRootGapWeight
        sixNodeLowerRightEndpointRecoveryUnit
      field_simp [hcubic, sub_ne_zero.mpr hrhoLeft]

/-- Positivity of the left recovery unit at every positive strict phase.
No separate sign bookkeeping for the nodal coefficient or cubic is needed:
it follows from the exact recovery identity and positivity of the two
factors. -/
theorem sixNodeLowerLeftEndpointRecoveryUnit_pos
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubic : phase.cubic.eval (lam 1) ≠ 0)
    (hweight : 0 < phase.weight 1)
    (hrho : rho ∈ Set.Ioo (lam 1) (lam 2)) :
    0 < sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma := by
  have hgap : 0 < sixNodeLowerRootGapWeight lam rho :=
    mul_pos (sub_pos.mpr hrho.1) (sub_pos.mpr hrho.2)
  have heq := phase.weight_one_eq_lowerGap_mul_leftEndpointUnit
    hfactor hcubic hrho.2.ne
  rw [heq] at hweight
  exact pos_of_mul_pos_right hweight hgap.le

/-- Positivity of the right recovery unit on the same strict rectangle. -/
theorem sixNodeLowerRightEndpointRecoveryUnit_pos
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubic : phase.cubic.eval (lam 2) ≠ 0)
    (hweight : 0 < phase.weight 2)
    (hrho : rho ∈ Set.Ioo (lam 1) (lam 2)) :
    0 < sixNodeLowerRightEndpointRecoveryUnit phase rho sigma := by
  have hgap : 0 < sixNodeLowerRootGapWeight lam rho :=
    mul_pos (sub_pos.mpr hrho.1) (sub_pos.mpr hrho.2)
  have heq := phase.weight_two_eq_lowerGap_mul_rightEndpointUnit
    hfactor hcubic hrho.1.ne'
  rw [heq] at hweight
  exact pos_of_mul_pos_right hweight hgap.le

/-! ## Estimate-only signed-face division -/

/-- Estimate-only form of the first division in the endpoint factorization. If `x` is the
signed omitted amplitude, `gap` is the endpoint root gap, and
`x² = unit * gap`, then evenness and face invariance turn a `C²` increment
into an `O(gap)` estimate. The upper bound for the analytic unit is kept as
an explicit local hypothesis; a later compact-tube argument is responsible
for supplying it uniformly.

This statement exposes no quotient function. -/
theorem ContDiffAt.exists_norm_le_endpointGap_of_even_face
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {gap unit : ℝ → ℝ} {unitBound radius₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f 0)
    (hface : f 0 = 0)
    (heven : (fun x : ℝ ↦ f (-x)) =ᶠ[nhds 0] f)
    (hradius₀ : 0 < radius₀)
    (hgap : ∀ x, |x| < radius₀ → 0 ≤ gap x)
    (hunit : ∀ x, |x| < radius₀ → unit x ≤ unitBound)
    (hrelation : ∀ x, |x| < radius₀ →
      x ^ 2 = unit x * gap x) :
    ∃ C radius : ℝ, 0 < C ∧ 0 < radius ∧
      ∀ x : ℝ, |x| < radius →
        ‖f x‖ ≤ C * unitBound * gap x := by
  obtain ⟨C, radius₁, hC, hradius₁, hquadratic⟩ :=
    ProofProject.ContDiffAt.exists_norm_le_sq_of_eventually_even_at_zero
      hf hface heven
  refine ⟨C, min radius₀ radius₁, hC, lt_min hradius₀ hradius₁, ?_⟩
  intro x hx
  have hx₀ : |x| < radius₀ := hx.trans_le (min_le_left _ _)
  have hx₁ : |x| < radius₁ := hx.trans_le (min_le_right _ _)
  calc
    ‖f x‖ ≤ C * x ^ 2 := hquadratic x hx₁
    _ = C * unit x * gap x := by rw [hrelation x hx₀]; ring
    _ ≤ C * unitBound * gap x := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hunit x hx₀) hC.le)
        (hgap x hx₀)

/-! ## Polynomial outer division and opposite-gap promotion -/

/-- Four-variable root-increment polynomials.  The three collision variables
are, from outer to inner, `dSigma`, `zRho`, `zSigma`; the innermost coefficient
polynomial is `dRho`, the squared signed amplitude of the support face. -/
abbrev SixNodeOneFaceRootIncrementPolynomial
    (A : Type*) [CommRing A] :=
  SixNodeCollisionPolynomial (Polynomial A)

/-- The outer support-face variable `dRho`, embedded through the other three
polynomial layers. -/
def sixNodeOneFaceOuterEndpointVar
    {A : Type*} [CommRing A] :
    SixNodeOneFaceRootIncrementPolynomial A :=
  Polynomial.C (Polynomial.C (Polynomial.C Polynomial.X))

/-- Coefficientwise vanishing after setting the squared support-face
amplitude `dRho` to zero.  Because the signed chart is even in its amplitude,
this is precisely its descended face-invariance assertion. -/
def VanishesOnSixNodeOuterEndpointFace
    {A : Type*} [CommRing A]
    (F : SixNodeOneFaceRootIncrementPolynomial A) : Prop :=
  ∀ i j k : ℕ, (((F.coeff i).coeff j).coeff k).coeff 0 = 0

/-- Exact outer `dRho` divisibility obtained from support-face invariance in
the even squared-amplitude chart. -/
theorem sixNodeOneFaceOuterEndpointVar_dvd_of_face
    {A : Type*} [CommRing A]
    (F : SixNodeOneFaceRootIncrementPolynomial A)
    (hface : VanishesOnSixNodeOuterEndpointFace F) :
    sixNodeOneFaceOuterEndpointVar ∣ F := by
  unfold sixNodeOneFaceOuterEndpointVar
  apply (Polynomial.C_dvd_iff_dvd_coeff _ _).2
  intro i
  apply (Polynomial.C_dvd_iff_dvd_coeff _ _).2
  intro j
  apply (Polynomial.C_dvd_iff_dvd_coeff _ _).2
  intro k
  exact Polynomial.X_dvd_iff.mpr (hface i j k)

/-- Chosen-factor form of the preceding result, convenient for feeding the
divided polynomial to the collision-promotion theorem. -/
theorem exists_sixNodeOneFace_outerEndpointQuotient
    {A : Type*} [CommRing A]
    (F : SixNodeOneFaceRootIncrementPolynomial A)
    (hface : VanishesOnSixNodeOuterEndpointFace F) :
    ∃ G : SixNodeOneFaceRootIncrementPolynomial A,
      F = sixNodeOneFaceOuterEndpointVar * G := by
  obtain ⟨G, hG⟩ := sixNodeOneFaceOuterEndpointVar_dvd_of_face F hface
  exact ⟨G, hG⟩

/-- One lower-root face, through both exact divisions.  The first equality is
the outer `dRho` factor supplied by even support-face invariance.  The
first-jet and opposite-face hypotheses on its quotient then promote the pure
`zSigma²` residual by the opposite gap `dSigma`.

Passive coefficients may still depend polynomially on `dRho`; hence the
conclusion is uniform algebraically in the approach rate to the corner. -/
theorem sixNode_oneFaceRootIncrement_promotion
    {A : Type*} [CommRing A] [IsDomain A]
    (F G L A₂ B₂ C₂ : SixNodeOneFaceRootIncrementPolynomial A)
    (houter : F = sixNodeOneFaceOuterEndpointVar * G)
    (hjet : G =
      sixNodeCollisionPrimaryVar * L +
        sixNodeCollisionPrimaryVar ^ 2 * A₂ +
        sixNodeCollisionPrimaryVar * sixNodeCollisionSecondaryVar * B₂ +
        sixNodeCollisionSecondaryVar ^ 2 * C₂)
    (hopposite : sixNodeCollisionFace G = 0) :
    ∃ R q : SixNodeOneFaceRootIncrementPolynomial A,
      F = sixNodeOneFaceOuterEndpointVar *
        (sixNodeCollisionPrimaryVar * R +
          sixNodeCollisionEndpointVar *
            sixNodeCollisionSecondaryVar ^ 2 * q) ∧
      sixNodeCollisionOrigin R = sixNodeCollisionOrigin L := by
  obtain ⟨R, q, hG, horigin⟩ :=
    sixNode_collisionPromotion_primary G L A₂ B₂ C₂ hjet hopposite
  refine ⟨R, q, ?_, horigin⟩
  rw [houter, hG]

/-! ## Coefficient-free evaluation estimate -/

/-- Evaluate the four variables in the order encoded above. -/
def sixNodeOneFaceRootIncrementEval
    (F : SixNodeOneFaceRootIncrementPolynomial ℝ)
    (dRho dSigma zRho zSigma : ℝ) : ℝ :=
  Polynomial.eval₂
    (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (Polynomial.evalRingHom dRho) zSigma)
      zRho)
    dSigma F

/-- Exact one-face factorization gives the coefficient-free divided
remainder estimate once compactness supplies a bound for the promoted
coefficient at the point. -/
theorem sixNode_oneFaceRootIncrement_remainder_bound
    {F R q : SixNodeOneFaceRootIncrementPolynomial ℝ}
    {dRho dSigma zRho zSigma B : ℝ}
    (hfactor : F = sixNodeOneFaceOuterEndpointVar *
      (sixNodeCollisionPrimaryVar * R +
        sixNodeCollisionEndpointVar *
          sixNodeCollisionSecondaryVar ^ 2 * q))
    (hdRho : 0 ≤ dRho) (hdSigma : 0 ≤ dSigma)
    (hq : |sixNodeOneFaceRootIncrementEval q
      dRho dSigma zRho zSigma| ≤ B) :
    |sixNodeOneFaceRootIncrementEval F dRho dSigma zRho zSigma -
        dRho * sixNodeOneFaceRootIncrementEval R
          dRho dSigma zRho zSigma * zRho| ≤
      B * dRho * dSigma * zSigma ^ 2 := by
  have heval := congrArg
    (fun T : SixNodeOneFaceRootIncrementPolynomial ℝ ↦
      sixNodeOneFaceRootIncrementEval T dRho dSigma zRho zSigma) hfactor
  simp [sixNodeOneFaceRootIncrementEval,
    sixNodeOneFaceOuterEndpointVar,
    sixNodeCollisionPrimaryVar, sixNodeCollisionSecondaryVar,
    sixNodeCollisionEndpointVar, Polynomial.eval₂_pow] at heval
  have hresidual :
      sixNodeOneFaceRootIncrementEval F dRho dSigma zRho zSigma -
          dRho * sixNodeOneFaceRootIncrementEval R
            dRho dSigma zRho zSigma * zRho =
        (dRho * dSigma * zSigma ^ 2) *
          sixNodeOneFaceRootIncrementEval q
            dRho dSigma zRho zSigma := by
    simp only [sixNodeOneFaceRootIncrementEval]
    rw [heval]
    ring
  rw [hresidual, abs_mul,
    abs_of_nonneg (mul_nonneg (mul_nonneg hdRho hdSigma) (sq_nonneg _))]
  calc
    (dRho * dSigma * zSigma ^ 2) *
        |sixNodeOneFaceRootIncrementEval q
          dRho dSigma zRho zSigma| ≤
      (dRho * dSigma * zSigma ^ 2) * B :=
        mul_le_mul_of_nonneg_left hq
          (mul_nonneg (mul_nonneg hdRho hdSigma) (sq_nonneg _))
    _ = B * dRho * dSigma * zSigma ^ 2 := by ring

/-- Complete one-face algebraic package.  Face invariance gives the outer
endpoint factor, collision promotion gives the opposite-gap factor, and the
last field is already the coefficient-free estimate needed by the orbit
normal form.  Only a bound for the single promoted coefficient remains for
the later compact-tube argument. -/
theorem sixNode_oneFaceRootIncrement_factorization_and_bound
    (F G L A₂ B₂ C₂ : SixNodeOneFaceRootIncrementPolynomial ℝ)
    (houterQuotient : F = sixNodeOneFaceOuterEndpointVar * G)
    (hjet : G =
      sixNodeCollisionPrimaryVar * L +
        sixNodeCollisionPrimaryVar ^ 2 * A₂ +
        sixNodeCollisionPrimaryVar * sixNodeCollisionSecondaryVar * B₂ +
        sixNodeCollisionSecondaryVar ^ 2 * C₂)
    (hopposite : sixNodeCollisionFace G = 0) :
    ∃ R q : SixNodeOneFaceRootIncrementPolynomial ℝ,
      F = sixNodeOneFaceOuterEndpointVar *
        (sixNodeCollisionPrimaryVar * R +
          sixNodeCollisionEndpointVar *
            sixNodeCollisionSecondaryVar ^ 2 * q) ∧
      sixNodeCollisionOrigin R = sixNodeCollisionOrigin L ∧
      ∀ {dRho dSigma zRho zSigma B : ℝ},
        0 ≤ dRho → 0 ≤ dSigma →
        |sixNodeOneFaceRootIncrementEval q
          dRho dSigma zRho zSigma| ≤ B →
        |sixNodeOneFaceRootIncrementEval F dRho dSigma zRho zSigma -
            dRho * sixNodeOneFaceRootIncrementEval R
              dRho dSigma zRho zSigma * zRho| ≤
          B * dRho * dSigma * zSigma ^ 2 := by
  obtain ⟨R, q, hfactor, horigin⟩ :=
    sixNode_oneFaceRootIncrement_promotion
      F G L A₂ B₂ C₂ houterQuotient hjet hopposite
  refine ⟨R, q, hfactor, horigin, ?_⟩
  intro dRho dSigma zRho zSigma B hdRho hdSigma hq
  exact sixNode_oneFaceRootIncrement_remainder_bound
    hfactor hdRho hdSigma hq

end


end ProofProject
