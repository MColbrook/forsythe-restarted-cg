module

public import ProofProject.SixNodeCollisionDivisibility

@[expose] public section


/-!
# Relational two-block six-node factor states

This file closes the definition-level gap between six-node recovery and the
local two-block analysis. A phase records a recovered cubic, its recovered
monic quadratic, and its energy. Consecutive phases are related by the exact
weight update, and their affine factor normal is recorded by an existence
relation rather than by a choice function.

To compare the normal at phase zero with the returned normal at phase two one
needs three consecutive factor identities: `U₀` belongs to the step `0 → 1`,
`U₁` to `1 → 2`, and `U₂` to `2 → 3`. All identities below are exact and
collision-safe. The final definitions isolate, without asserting, the
analytic first-jet statement needed from a local chart.
-/

namespace ProofProject

noncomputable section

/-- A single six-node phase, including the exact second-kind recovery data.

Positivity and mass normalization are not needed for the algebraic bridge;
the only scalar hypothesis used below is nonvanishing of the energy. -/
structure SixNodeFactorPhase (lam : Fin 6 → ℝ) where
  weight : Fin 6 → ℝ
  cubic : Polynomial ℝ
  secondKind : Polynomial ℝ
  energy : ℝ
  cubic_monic : Polynomial.IsMonicOfDegree cubic 3
  secondKind_monic : Polynomial.IsMonicOfDegree secondKind 2
  energy_ne : energy ≠ 0
  recovery : ∀ i : Fin 6,
    weight i * cubic.eval (lam i) =
      energy * sixNodeNodalWeight lam i * secondKind.eval (lam i)

/-- The exact squared-weight update from one recovered phase to the next. -/
def IsSixNodeRecoveredWeightStep
    {lam : Fin 6 → ℝ}
    (current next : SixNodeFactorPhase lam) : Prop :=
  ∀ i : Fin 6,
    next.weight i = current.weight i * current.cubic.eval (lam i) ^ 2 /
      current.energy

/-- `U` is the affine factor normal attached to one consecutive phase pair. -/
def IsSixNodeFactorNormalStep
    {lam : Fin 6 → ℝ}
    (current next : SixNodeFactorPhase lam) (U : Polynomial ℝ) : Prop :=
  U.natDegree ≤ 1 ∧
    current.secondKind * current.cubic * next.cubic =
      sixNodeNodalPolynomial lam * (current.secondKind + U) +
        Polynomial.C next.energy * next.secondKind

/-- Recovery at two phases and the exact weight update produce an affine
factor normal, with no arbitrary global choice of that normal. -/
theorem exists_sixNodeFactorNormalStep
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (current next : SixNodeFactorPhase lam)
    (hstep : IsSixNodeRecoveredWeightStep current next) :
    ∃ U : Polynomial ℝ, IsSixNodeFactorNormalStep current next U := by
  obtain ⟨U, hUdegree, hfactor⟩ :=
    sixNode_factor_identity_exists
      (lam := lam) (w := current.weight) (w₁ := next.weight)
      (P := current.cubic) (Q := next.cubic)
      (K := current.secondKind) (K₁ := next.secondKind)
      (H₀ := current.energy) (H₁ := next.energy)
      hlam current.cubic_monic next.cubic_monic
      current.secondKind_monic next.secondKind_monic current.energy_ne
      current.recovery hstep next.recovery
  exact ⟨U, hUdegree, hfactor⟩

/-- The affine normal in a factor step is unique. -/
theorem IsSixNodeFactorNormalStep.unique
    {lam : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U V : Polynomial ℝ}
    (hU : IsSixNodeFactorNormalStep current next U)
    (hV : IsSixNodeFactorNormalStep current next V) : U = V := by
  have hD : sixNodeNodalPolynomial lam ≠ 0 :=
    (sixNodeNodalPolynomial_isMonicOfDegree lam).monic.ne_zero
  have heq :
      sixNodeNodalPolynomial lam * (current.secondKind + U) +
          Polynomial.C next.energy * next.secondKind =
        sixNodeNodalPolynomial lam * (current.secondKind + V) +
          Polynomial.C next.energy * next.secondKind :=
    hU.2.symm.trans hV.2
  have hmul : sixNodeNodalPolynomial lam * (U - V) = 0 := by
    calc
      sixNodeNodalPolynomial lam * (U - V) =
          (sixNodeNodalPolynomial lam * (current.secondKind + U) +
              Polynomial.C next.energy * next.secondKind) -
            (sixNodeNodalPolynomial lam * (current.secondKind + V) +
              Polynomial.C next.energy * next.secondKind) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hD)

/-- Existence and uniqueness of the affine factor normal, still without
introducing a global choice function. -/
theorem existsUnique_sixNodeFactorNormalStep
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (current next : SixNodeFactorPhase lam)
    (hstep : IsSixNodeRecoveredWeightStep current next) :
    ∃! U : Polynomial ℝ, IsSixNodeFactorNormalStep current next U := by
  obtain ⟨U, hU⟩ := exists_sixNodeFactorNormalStep hlam current next hstep
  exact ⟨U, hU, fun V hV ↦ hV.unique hU⟩

/-- Three consecutive factor normals.  This is the minimal chain containing
both the incoming normal `U₀` and the normal `U₂` at the two-block return. -/
def IsSixNodeTwoBlockFactorChain
    {lam : Fin 6 → ℝ}
    (phase0 phase1 phase2 phase3 : SixNodeFactorPhase lam)
    (U₀ U₁ U₂ : Polynomial ℝ) : Prop :=
  IsSixNodeFactorNormalStep phase0 phase1 U₀ ∧
    IsSixNodeFactorNormalStep phase1 phase2 U₁ ∧
      IsSixNodeFactorNormalStep phase2 phase3 U₂

/-- A chain of three actual recovered weight updates admits all three affine
normals required by the two-block comparison. -/
theorem exists_sixNodeTwoBlockFactorChain
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (phase0 phase1 phase2 phase3 : SixNodeFactorPhase lam)
    (h01 : IsSixNodeRecoveredWeightStep phase0 phase1)
    (h12 : IsSixNodeRecoveredWeightStep phase1 phase2)
    (h23 : IsSixNodeRecoveredWeightStep phase2 phase3) :
    ∃ U₀ U₁ U₂ : Polynomial ℝ,
      IsSixNodeTwoBlockFactorChain phase0 phase1 phase2 phase3 U₀ U₁ U₂ := by
  obtain ⟨U₀, hU₀⟩ := exists_sixNodeFactorNormalStep hlam phase0 phase1 h01
  obtain ⟨U₁, hU₁⟩ := exists_sixNodeFactorNormalStep hlam phase1 phase2 h12
  obtain ⟨U₂, hU₂⟩ := exists_sixNodeFactorNormalStep hlam phase2 phase3 h23
  exact ⟨U₀, U₁, U₂, hU₀, hU₁, hU₂⟩

/-- The exact second-kind update carried by a relational factor-normal step. -/
theorem IsSixNodeFactorNormalStep.secondKind_update
    {lam : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    (hstep : IsSixNodeFactorNormalStep current next U) :
    next.secondKind - current.secondKind =
      Polynomial.C (-(1 / next.energy)) *
        sixNodeFactorRemainder current.secondKind
          (sixNodeNodalPolynomial lam * U) := by
  exact sixNode_factor_update current.secondKind_monic next.secondKind_monic
    next.energy_ne hstep.2

/-- Exact telescoping of the two consecutive second-kind updates.  No
linearization, fixed-sheet hypothesis, or root separation is used. -/
theorem IsSixNodeTwoBlockFactorChain.secondKind_twoStep
    {lam : Fin 6 → ℝ}
    {phase0 phase1 phase2 phase3 : SixNodeFactorPhase lam}
    {U₀ U₁ U₂ : Polynomial ℝ}
    (hchain :
      IsSixNodeTwoBlockFactorChain phase0 phase1 phase2 phase3 U₀ U₁ U₂) :
    phase2.secondKind - phase0.secondKind =
      Polynomial.C (-(1 / phase1.energy)) *
          sixNodeFactorRemainder phase0.secondKind
            (sixNodeNodalPolynomial lam * U₀) +
        Polynomial.C (-(1 / phase2.energy)) *
          sixNodeFactorRemainder phase1.secondKind
            (sixNodeNodalPolynomial lam * U₁) := by
  have h01 := hchain.1.secondKind_update
  have h12 := hchain.2.1.secondKind_update
  calc
    phase2.secondKind - phase0.secondKind =
        (phase1.secondKind - phase0.secondKind) +
          (phase2.secondKind - phase1.secondKind) := by ring
    _ = Polynomial.C (-(1 / phase1.energy)) *
          sixNodeFactorRemainder phase0.secondKind
            (sixNodeNodalPolynomial lam * U₀) +
        Polynomial.C (-(1 / phase2.energy)) *
          sixNodeFactorRemainder phase1.secondKind
            (sixNodeNodalPolynomial lam * U₁) := by rw [h01, h12]

/-- Exact telescoping over all three displayed factor updates. -/
theorem IsSixNodeTwoBlockFactorChain.secondKind_threeStep
    {lam : Fin 6 → ℝ}
    {phase0 phase1 phase2 phase3 : SixNodeFactorPhase lam}
    {U₀ U₁ U₂ : Polynomial ℝ}
    (hchain :
      IsSixNodeTwoBlockFactorChain phase0 phase1 phase2 phase3 U₀ U₁ U₂) :
    phase3.secondKind - phase0.secondKind =
      Polynomial.C (-(1 / phase1.energy)) *
          sixNodeFactorRemainder phase0.secondKind
            (sixNodeNodalPolynomial lam * U₀) +
        Polynomial.C (-(1 / phase2.energy)) *
          sixNodeFactorRemainder phase1.secondKind
            (sixNodeNodalPolynomial lam * U₁) +
        Polynomial.C (-(1 / phase3.energy)) *
          sixNodeFactorRemainder phase2.secondKind
            (sixNodeNodalPolynomial lam * U₂) := by
  have htwo := hchain.secondKind_twoStep
  have h23 := hchain.2.2.secondKind_update
  calc
    phase3.secondKind - phase0.secondKind =
        (phase2.secondKind - phase0.secondKind) +
          (phase3.secondKind - phase2.secondKind) := by ring
    _ = Polynomial.C (-(1 / phase1.energy)) *
          sixNodeFactorRemainder phase0.secondKind
            (sixNodeNodalPolynomial lam * U₀) +
        Polynomial.C (-(1 / phase2.energy)) *
          sixNodeFactorRemainder phase1.secondKind
            (sixNodeNodalPolynomial lam * U₁) +
        Polynomial.C (-(1 / phase3.energy)) *
          sixNodeFactorRemainder phase2.secondKind
            (sixNodeNodalPolynomial lam * U₂) := by rw [htwo, h23]

/-- Subtracting any two phase factor identities gives the exact normal
difference identity.  This is the maximal relation available from factor
algebra alone; estimating its right-hand side is a local return-map problem. -/
theorem factorNormal_difference
    {lam : Fin 6 → ℝ}
    {a b c d : SixNodeFactorPhase lam}
    {U V : Polynomial ℝ}
    (hab : IsSixNodeFactorNormalStep a b U)
    (hcd : IsSixNodeFactorNormalStep c d V) :
    sixNodeNodalPolynomial lam * (V - U) =
      c.secondKind * c.cubic * d.cubic -
          a.secondKind * a.cubic * b.cubic -
        sixNodeNodalPolynomial lam * (c.secondKind - a.secondKind) -
        Polynomial.C d.energy * d.secondKind +
        Polynomial.C b.energy * b.secondKind := by
  calc
    sixNodeNodalPolynomial lam * (V - U) =
        (sixNodeNodalPolynomial lam * (c.secondKind + V) +
            Polynomial.C d.energy * d.secondKind) -
          (sixNodeNodalPolynomial lam * (a.secondKind + U) +
            Polynomial.C b.energy * b.secondKind) -
          sixNodeNodalPolynomial lam * (c.secondKind - a.secondKind) -
          Polynomial.C d.energy * d.secondKind +
          Polynomial.C b.energy * b.secondKind := by ring
    _ = c.secondKind * c.cubic * d.cubic -
          a.secondKind * a.cubic * b.cubic -
        sixNodeNodalPolynomial lam * (c.secondKind - a.secondKind) -
        Polynomial.C d.energy * d.secondKind +
        Polynomial.C b.energy * b.secondKind := by rw [← hcd.2, ← hab.2]

/-- The exact returned-normal identity obtained by comparing the phase-zero
and phase-two factor equations in a two-block chain. -/
theorem IsSixNodeTwoBlockFactorChain.returnedNormal_difference
    {lam : Fin 6 → ℝ}
    {phase0 phase1 phase2 phase3 : SixNodeFactorPhase lam}
    {U₀ U₁ U₂ : Polynomial ℝ}
    (hchain :
      IsSixNodeTwoBlockFactorChain phase0 phase1 phase2 phase3 U₀ U₁ U₂) :
    sixNodeNodalPolynomial lam * (U₂ - U₀) =
      phase2.secondKind * phase2.cubic * phase3.cubic -
          phase0.secondKind * phase0.cubic * phase1.cubic -
        sixNodeNodalPolynomial lam *
          (phase2.secondKind - phase0.secondKind) -
        Polynomial.C phase3.energy * phase3.secondKind +
        Polynomial.C phase1.energy * phase1.secondKind :=
  factorNormal_difference hchain.1 hchain.2.2

/-- A returned root is represented by its graph equation, with no choice of
a local analytic root branch. -/
def IsSixNodeReturnedRoot (Kplus : Polynomial ℝ) (rhoPlus : ℝ) : Prop :=
  Kplus.eval rhoPlus = 0

/-- Two labelled returned roots, still represented relationally.  Their
inequality is the exact hypothesis required for affine root coordinates. -/
def IsSixNodeReturnedRootPair
    (Kplus : Polynomial ℝ) (rhoPlus sigmaPlus : ℝ) : Prop :=
  IsSixNodeReturnedRoot Kplus rhoPlus ∧
    IsSixNodeReturnedRoot Kplus sigmaPlus ∧ rhoPlus ≠ sigmaPlus

/-- A monic quadratic with a relational pair of distinct returned roots is
exactly their product. -/
theorem monicQuadratic_eq_of_returnedRootPair
    {Kplus : Polynomial ℝ} {rhoPlus sigmaPlus : ℝ}
    (hKplus : Polynomial.IsMonicOfDegree Kplus 2)
    (hroots : IsSixNodeReturnedRootPair Kplus rhoPlus sigmaPlus) :
    Kplus = (Polynomial.X - Polynomial.C rhoPlus) *
      (Polynomial.X - Polynomial.C sigmaPlus) := by
  rcases hroots with ⟨hrho, hsigma, hne⟩
  change Kplus.eval rhoPlus = 0 at hrho
  change Kplus.eval sigmaPlus = 0 at hsigma
  let R := (Polynomial.X - Polynomial.C rhoPlus) *
    (Polynomial.X - Polynomial.C sigmaPlus)
  have hR : Polynomial.IsMonicOfDegree R 2 := by
    simpa [R] using
      (Polynomial.isMonicOfDegree_X_sub_one rhoPlus).mul
        (Polynomial.isMonicOfDegree_X_sub_one sigmaPlus)
  have hdegree : (Kplus - R).natDegree < 2 :=
    hKplus.natDegree_sub_lt (by norm_num) hR
  have hinjective : Function.Injective (![rhoPlus, sigmaPlus] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have heval : ∀ i : Fin 2,
      (Kplus - R).eval (![rhoPlus, sigmaPlus] i) = 0 := by
    intro i
    fin_cases i
    · simp [R, hrho]
    · simp [R, hsigma]
  have hzero : Kplus - R = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (Kplus - R) hinjective heval
    simpa using hdegree
  exact sub_eq_zero.mp hzero

/-- Exact first-root increment for a relational one-phase factor step.  The
roots enter only through graph equations for the two monic quadratics. -/
theorem IsSixNodeFactorNormalStep.firstRoot_increment_of_graph
    {lam : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    {rho sigma rhoNext sigmaNext : ℝ}
    (hstep : IsSixNodeFactorNormalStep current next U)
    (hcurrent :
      IsSixNodeReturnedRootPair current.secondKind rho sigma)
    (hnext :
      IsSixNodeReturnedRootPair next.secondKind rhoNext sigmaNext)
    (hcross : rho ≠ sigmaNext) :
    rhoNext - rho =
      (sixNodeNodalPolynomial lam).eval rho * U.eval rho /
        (next.energy * (rho - sigmaNext)) := by
  exact sixNode_firstRoot_increment_rootNormal
    current.secondKind_monic next.secondKind_monic next.energy_ne hstep.2
    (monicQuadratic_eq_of_returnedRootPair current.secondKind_monic hcurrent)
    (monicQuadratic_eq_of_returnedRootPair next.secondKind_monic hnext)
    hcross

/-- Exact second-root increment for a relational one-phase factor step. -/
theorem IsSixNodeFactorNormalStep.secondRoot_increment_of_graph
    {lam : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    {rho sigma rhoNext sigmaNext : ℝ}
    (hstep : IsSixNodeFactorNormalStep current next U)
    (hcurrent :
      IsSixNodeReturnedRootPair current.secondKind rho sigma)
    (hnext :
      IsSixNodeReturnedRootPair next.secondKind rhoNext sigmaNext)
    (hcross : sigma ≠ rhoNext) :
    sigmaNext - sigma =
      (sixNodeNodalPolynomial lam).eval sigma * U.eval sigma /
        (next.energy * (sigma - rhoNext)) := by
  exact sixNode_secondRoot_increment_rootNormal
    current.secondKind_monic next.secondKind_monic next.energy_ne hstep.2
    (monicQuadratic_eq_of_returnedRootPair current.secondKind_monic hcurrent)
    (monicQuadratic_eq_of_returnedRootPair next.secondKind_monic hnext)
    hcross

/-- Exact two-step telescoping of the first labelled second-kind root. -/
theorem IsSixNodeTwoBlockFactorChain.firstRoot_twoStep_of_graph
    {lam : Fin 6 → ℝ}
    {phase0 phase1 phase2 phase3 : SixNodeFactorPhase lam}
    {U₀ U₁ U₂ : Polynomial ℝ}
    (hchain :
      IsSixNodeTwoBlockFactorChain phase0 phase1 phase2 phase3 U₀ U₁ U₂)
    {rho0 sigma0 rho1 sigma1 rho2 sigma2 : ℝ}
    (hroot0 : IsSixNodeReturnedRootPair phase0.secondKind rho0 sigma0)
    (hroot1 : IsSixNodeReturnedRootPair phase1.secondKind rho1 sigma1)
    (hroot2 : IsSixNodeReturnedRootPair phase2.secondKind rho2 sigma2)
    (hcross01 : rho0 ≠ sigma1) (hcross12 : rho1 ≠ sigma2) :
    rho2 - rho0 =
      (sixNodeNodalPolynomial lam).eval rho0 * U₀.eval rho0 /
          (phase1.energy * (rho0 - sigma1)) +
        (sixNodeNodalPolynomial lam).eval rho1 * U₁.eval rho1 /
          (phase2.energy * (rho1 - sigma2)) := by
  have h01 := hchain.1.firstRoot_increment_of_graph
    hroot0 hroot1 hcross01
  have h12 := hchain.2.1.firstRoot_increment_of_graph
    hroot1 hroot2 hcross12
  linarith

/-- Exact two-step telescoping of the second labelled second-kind root. -/
theorem IsSixNodeTwoBlockFactorChain.secondRoot_twoStep_of_graph
    {lam : Fin 6 → ℝ}
    {phase0 phase1 phase2 phase3 : SixNodeFactorPhase lam}
    {U₀ U₁ U₂ : Polynomial ℝ}
    (hchain :
      IsSixNodeTwoBlockFactorChain phase0 phase1 phase2 phase3 U₀ U₁ U₂)
    {rho0 sigma0 rho1 sigma1 rho2 sigma2 : ℝ}
    (hroot0 : IsSixNodeReturnedRootPair phase0.secondKind rho0 sigma0)
    (hroot1 : IsSixNodeReturnedRootPair phase1.secondKind rho1 sigma1)
    (hroot2 : IsSixNodeReturnedRootPair phase2.secondKind rho2 sigma2)
    (hcross01 : sigma0 ≠ rho1) (hcross12 : sigma1 ≠ rho2) :
    sigma2 - sigma0 =
      (sixNodeNodalPolynomial lam).eval sigma0 * U₀.eval sigma0 /
          (phase1.energy * (sigma0 - rho1)) +
        (sixNodeNodalPolynomial lam).eval sigma1 * U₁.eval sigma1 /
          (phase2.energy * (sigma1 - rho2)) := by
  have h01 := hchain.1.secondRoot_increment_of_graph
    hroot0 hroot1 hcross01
  have h12 := hchain.2.1.secondRoot_increment_of_graph
    hroot1 hroot2 hcross12
  linarith

/-- A cleared coefficient has no constant or linear term in the two root
normals.  This is the concrete polynomial form of membership in `(z,s)^2`;
it avoids local-ring or symbolic-power infrastructure. -/
def IsSecondOrderInSixNodeRootNormals
    {A : Type*} [CommRing A]
    (F : SixNodeCollisionPolynomial A) : Prop :=
  ∃ Azz Azs Ass : SixNodeCollisionPolynomial A,
    F = sixNodeCollisionPrimaryVar ^ 2 * Azz +
      sixNodeCollisionPrimaryVar * sixNodeCollisionSecondaryVar * Azs +
      sixNodeCollisionSecondaryVar ^ 2 * Ass

/-- The residual first-jet assertion needed to upgrade the exact factor-chain
identities to the source's two-block estimates.

The four arguments are the cleared coefficient numerators of, respectively,
the two affine coefficients of `U₂-U₀` and the two affine coefficients of
`K₂-K₀ + (2/C) rem_K(D U₀)`.  Producing these polynomials from an actual
analytic chart, and proving this predicate, is exactly the remaining
first-jet/Taylor step; no such assertion follows from factor algebra alone. -/
def IsSixNodeTwoBlockClearedFirstJet
    {A : Type*} [CommRing A]
    (normalConstant normalLinear secondKindConstant secondKindLinear :
      SixNodeCollisionPolynomial A) : Prop :=
  IsSecondOrderInSixNodeRootNormals normalConstant ∧
    IsSecondOrderInSixNodeRootNormals normalLinear ∧
    IsSecondOrderInSixNodeRootNormals secondKindConstant ∧
    IsSecondOrderInSixNodeRootNormals secondKindLinear

end

end ProofProject
