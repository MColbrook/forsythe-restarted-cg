module

public import ProofProject.SixNodeFixedCycleSigns
public import ProofProject.RobustOneCrossing

@[expose] public section


/-!
# Exact signs in the six-node root increments

On the strict six-node root rectangle, the exact one-phase formulas have a
particularly simple orientation: the lower root moves with a strictly
negative multiple of its incoming affine normal, while the upper root moves
with a strictly positive multiple of its incoming affine normal.

For a two-block parity return, however, the exact increment is the sum of two
such terms, involving the incoming normal and the *intermediate-phase*
normal.  The returned parity normal does not occur in this identity.  The
final sequence lemma records the simplification that would be available if a
one-crossing recurrence controlled the very same normal appearing in an
exact signed increment; no chord or weighted-square budget is then needed.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- A labelled pair of distinct roots in the strict six-node rectangle. -/
def IsSixNodeInteriorRootPair
    (lam : Fin 6 → ℝ) (K : Polynomial ℝ) (rho sigma : ℝ) : Prop :=
  IsSixNodeReturnedRootPair K rho sigma ∧
    rho ∈ Ioo (lam 1) (lam 2) ∧ sigma ∈ Ioo (lam 3) (lam 4)

/-- Exact one-phase root increments with their strict coefficient signs. -/
theorem IsSixNodeFactorNormalStep.signedRootIncrements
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
    ∃ coefficientRho coefficientSigma : ℝ,
      coefficientRho < 0 ∧ 0 < coefficientSigma ∧
      rhoNext - rho = coefficientRho * U.eval rho ∧
      sigmaNext - sigma = coefficientSigma * U.eval sigma := by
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
  let coefficientRho :=
    (sixNodeNodalPolynomial lam).eval rho /
      (next.energy * (rho - sigmaNext))
  let coefficientSigma :=
    (sixNodeNodalPolynomial lam).eval sigma /
      (next.energy * (sigma - rhoNext))
  have hdenRho : next.energy * (rho - sigmaNext) < 0 :=
    mul_neg_of_pos_of_neg henergy (sub_neg.mpr hrhoSigmaNext)
  have hdenSigma : 0 < next.energy * (sigma - rhoNext) :=
    mul_pos henergy (sub_pos.mpr hrhoNextSigma)
  have hcoefficientRho : coefficientRho < 0 := by
    exact div_neg_of_pos_of_neg hDrho hdenRho
  have hcoefficientSigma : 0 < coefficientSigma := by
    exact div_pos hDsigma hdenSigma
  have hrootRho := hstep.firstRoot_increment_of_graph hroots hrootsNext
    (ne_of_lt hrhoSigmaNext)
  have hrootSigma := hstep.secondRoot_increment_of_graph hroots hrootsNext
    (ne_of_gt hrhoNextSigma)
  refine ⟨coefficientRho, coefficientSigma, hcoefficientRho,
    hcoefficientSigma, ?_, ?_⟩
  · calc
      rhoNext - rho =
          (sixNodeNodalPolynomial lam).eval rho * U.eval rho /
            (next.energy * (rho - sigmaNext)) := hrootRho
      _ = coefficientRho * U.eval rho := by
        dsimp [coefficientRho]
        ring
  · calc
      sigmaNext - sigma =
          (sixNodeNodalPolynomial lam).eval sigma * U.eval sigma /
            (next.energy * (sigma - rhoNext)) := hrootSigma
      _ = coefficientSigma * U.eval sigma := by
        dsimp [coefficientSigma]
        ring

/-- Exact parity increment: both lower-root coefficients are negative and
both upper-root coefficients are positive.  Crucially, the two summands use
`U₀` and the intermediate normal `U₁`; `U₂`, the returned parity
normal, is absent. -/
theorem IsSixNodeTwoBlockFactorChain.signedRootIncrements
    {lam : Fin 6 → ℝ}
    {phase0 phase1 phase2 phase3 : SixNodeFactorPhase lam}
    {U₀ U₁ U₂ : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hchain :
      IsSixNodeTwoBlockFactorChain phase0 phase1 phase2 phase3 U₀ U₁ U₂)
    {rho0 sigma0 rho1 sigma1 rho2 sigma2 : ℝ}
    (henergy1 : 0 < phase1.energy) (henergy2 : 0 < phase2.energy)
    (hroot0 : IsSixNodeInteriorRootPair lam phase0.secondKind rho0 sigma0)
    (hroot1 : IsSixNodeInteriorRootPair lam phase1.secondKind rho1 sigma1)
    (hroot2 : IsSixNodeInteriorRootPair lam phase2.secondKind rho2 sigma2) :
    ∃ coefficientRho0 coefficientRho1
        coefficientSigma0 coefficientSigma1 : ℝ,
      coefficientRho0 < 0 ∧ coefficientRho1 < 0 ∧
      0 < coefficientSigma0 ∧ 0 < coefficientSigma1 ∧
      rho2 - rho0 =
        coefficientRho0 * U₀.eval rho0 + coefficientRho1 * U₁.eval rho1 ∧
      sigma2 - sigma0 =
        coefficientSigma0 * U₀.eval sigma0 +
          coefficientSigma1 * U₁.eval sigma1 := by
  obtain ⟨a0, b0, ha0, hb0, hrho01, hsigma01⟩ :=
    hchain.1.signedRootIncrements hord henergy1 hroot0 hroot1
  obtain ⟨a1, b1, ha1, hb1, hrho12, hsigma12⟩ :=
    hchain.2.1.signedRootIncrements hord henergy2 hroot1 hroot2
  refine ⟨a0, a1, b0, b1, ha0, ha1, hb0, hb1, ?_, ?_⟩
  · linarith
  · linarith

/-- If the incoming and intermediate normals have the same nonnegative
orientation, a parity step is exactly monotone in the expected directions. -/
theorem IsSixNodeTwoBlockFactorChain.rootIncrements_oriented_of_nonnegative
    {lam : Fin 6 → ℝ}
    {phase0 phase1 phase2 phase3 : SixNodeFactorPhase lam}
    {U₀ U₁ U₂ : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hchain :
      IsSixNodeTwoBlockFactorChain phase0 phase1 phase2 phase3 U₀ U₁ U₂)
    {rho0 sigma0 rho1 sigma1 rho2 sigma2 : ℝ}
    (henergy1 : 0 < phase1.energy) (henergy2 : 0 < phase2.energy)
    (hroot0 : IsSixNodeInteriorRootPair lam phase0.secondKind rho0 sigma0)
    (hroot1 : IsSixNodeInteriorRootPair lam phase1.secondKind rho1 sigma1)
    (hroot2 : IsSixNodeInteriorRootPair lam phase2.secondKind rho2 sigma2)
    (hzRho0 : 0 ≤ U₀.eval rho0) (hzRho1 : 0 ≤ U₁.eval rho1)
    (hzSigma0 : 0 ≤ U₀.eval sigma0) (hzSigma1 : 0 ≤ U₁.eval sigma1) :
    rho2 ≤ rho0 ∧ sigma0 ≤ sigma2 := by
  obtain ⟨a0, a1, b0, b1, ha0, ha1, hb0, hb1, hrho, hsigma⟩ :=
    hchain.signedRootIncrements hord henergy1 henergy2 hroot0 hroot1 hroot2
  constructor
  · have h0 : a0 * U₀.eval rho0 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha0.le hzRho0
    have h1 : a1 * U₁.eval rho1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha1.le hzRho1
    linarith
  · have h0 : 0 ≤ b0 * U₀.eval sigma0 := mul_nonneg hb0.le hzSigma0
    have h1 : 0 ≤ b1 * U₁.eval sigma1 := mul_nonneg hb1.le hzSigma1
    linarith

/-- Reflected orientation when both incoming normals are nonpositive. -/
theorem IsSixNodeTwoBlockFactorChain.rootIncrements_oriented_of_nonpositive
    {lam : Fin 6 → ℝ}
    {phase0 phase1 phase2 phase3 : SixNodeFactorPhase lam}
    {U₀ U₁ U₂ : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hchain :
      IsSixNodeTwoBlockFactorChain phase0 phase1 phase2 phase3 U₀ U₁ U₂)
    {rho0 sigma0 rho1 sigma1 rho2 sigma2 : ℝ}
    (henergy1 : 0 < phase1.energy) (henergy2 : 0 < phase2.energy)
    (hroot0 : IsSixNodeInteriorRootPair lam phase0.secondKind rho0 sigma0)
    (hroot1 : IsSixNodeInteriorRootPair lam phase1.secondKind rho1 sigma1)
    (hroot2 : IsSixNodeInteriorRootPair lam phase2.secondKind rho2 sigma2)
    (hzRho0 : U₀.eval rho0 ≤ 0) (hzRho1 : U₁.eval rho1 ≤ 0)
    (hzSigma0 : U₀.eval sigma0 ≤ 0) (hzSigma1 : U₁.eval sigma1 ≤ 0) :
    rho0 ≤ rho2 ∧ sigma2 ≤ sigma0 := by
  obtain ⟨a0, a1, b0, b1, ha0, ha1, hb0, hb1, hrho, hsigma⟩ :=
    hchain.signedRootIncrements hord henergy1 henergy2 hroot0 hroot1 hroot2
  constructor
  · have h0 : 0 ≤ a0 * U₀.eval rho0 :=
      mul_nonneg_of_nonpos_of_nonpos ha0.le hzRho0
    have h1 : 0 ≤ a1 * U₁.eval rho1 :=
      mul_nonneg_of_nonpos_of_nonpos ha1.le hzRho1
    linarith
  · have h0 : b0 * U₀.eval sigma0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb0.le hzSigma0
    have h1 : b1 * U₁.eval sigma1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb1.le hzSigma1
    linarith

/-- If a one-crossing normal is the *same normal* that occurs in an exact
signed root increment, boundedness alone gives finite total variation.  No
weighted-square or chord-coercivity hypothesis is needed. -/
theorem twoRoot_tendsto_of_exact_signed_normal
    {rho sigma zRho zSigma multiplierRho multiplierSigma
      forcingRho forcingSigma xiRho xiSigma
      coefficientRho coefficientSigma : ℕ → ℝ}
    {N : ℕ}
    (hrhoBelow : BddBelow (Set.range rho))
    (hrhoAbove : BddAbove (Set.range rho))
    (hsigmaBelow : BddBelow (Set.range sigma))
    (hsigmaAbove : BddAbove (Set.range sigma))
    (hrecRho : ∀ n,
      zRho (n + 1) = multiplierRho n * zRho n + forcingRho n + xiRho n)
    (hrecSigma : ∀ n,
      zSigma (n + 1) =
        multiplierSigma n * zSigma n + forcingSigma n + xiSigma n)
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ zRho n →
      -(multiplierRho n * zRho n + forcingRho n) ≤ xiRho n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ zSigma n →
      -(multiplierSigma n * zSigma n + forcingSigma n) ≤ xiSigma n)
    (hcoefficientRho : ∀ n, coefficientRho n ≤ 0)
    (hcoefficientSigma : ∀ n, 0 ≤ coefficientSigma n)
    (hstepRho : ∀ n,
      rho (n + 1) - rho n = coefficientRho n * zRho n)
    (hstepSigma : ∀ n,
      sigma (n + 1) - sigma n = coefficientSigma n * zSigma n) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      (∃ rhoStar : ℝ, Tendsto rho atTop (nhds rhoStar)) ∧
      ∃ sigmaStar : ℝ, Tendsto sigma atTop (nhds sigmaStar) := by
  have hrho := robust_oneCrossing_finiteVariation
    (alpha := rho) (z := zRho) (multiplier := multiplierRho)
    (forcing := forcingRho) (xi := xiRho)
    (coefficient := coefficientRho) (cross := fun _ ↦ 0)
    (error := fun _ ↦ 0) (budget := fun _ ↦ 0)
    (N := N) (C := 0)
    hrhoBelow hrhoAbove hrecRho hbarrierRho
    (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ)))
    (by intro n; simp) (by intro n; simp)
    (by intro n; simpa using hstepRho n)
    (Or.inr fun n _hn ↦ hcoefficientRho n)
  have hsigma := robust_oneCrossing_finiteVariation
    (alpha := sigma) (z := zSigma) (multiplier := multiplierSigma)
    (forcing := forcingSigma) (xi := xiSigma)
    (coefficient := coefficientSigma) (cross := fun _ ↦ 0)
    (error := fun _ ↦ 0) (budget := fun _ ↦ 0)
    (N := N) (C := 0)
    hsigmaBelow hsigmaAbove hrecSigma hbarrierSigma
    (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ)))
    (by intro n; simp) (by intro n; simp)
    (by intro n; simpa using hstepSigma n)
    (Or.inl fun n _hn ↦ hcoefficientSigma n)
  exact ⟨hrho.1, hsigma.1, hrho.2, hsigma.2⟩

end

end ProofProject
