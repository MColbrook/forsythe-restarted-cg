module

public import RestartedCG.SupplementDyadicStatement
public import RestartedCG.ShadowingFixedPointStatement

@[expose] public section


namespace ForsytheCG

open scoped BigOperators

/-- Amplitude of the prescribed periodic solution. -/
noncomputable def prescribedAmplitude : ℝ := supplementDyadic (-500000000)

/-- Dyadic scales for the starting index of the shadowing orbit. -/
def prescribedNatDyadic (a : ℕ) : ℕ := 2 ^ a
def prescribedScale : ℕ := prescribedNatDyadic 600000000
def prescribedStart : ℕ := prescribedNatDyadic 1200000000

/-- The radius of the closed ball in the first contraction. -/
noncomputable def prescribedHopfRadius : ℝ :=
  2 * supplementDyadic 70000000 * supplementDyadic 70000000 * prescribedAmplitude

/-- The inverse-linearisation map in (S.6.14), at the exact prescribed
amplitude. H is the operator of (S.6.3) when applied to that setting. -/
noncomputable def prescribedNewtonMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : E → ℝ → F) (D₀ : E ≃L[ℝ] F) (u : E) : E :=
  u - D₀.symm (H u prescribedAmplitude)

/-- Exact starting index and compatibility between its real coercion
and the scalar constants. -/
def PrescribedNatScaleFacts (a b : ℕ) : Prop :=
  0 < prescribedNatDyadic a ∧ 0 < prescribedNatDyadic b ∧
  prescribedNatDyadic b = prescribedNatDyadic a ^ 2 ∧
  (prescribedNatDyadic a : ℝ) = supplementDyadic (a : ℤ) ∧
  (prescribedNatDyadic b : ℝ) = supplementDyadic (b : ℤ)

def PrescribedCGScales : Prop :=
  0 < prescribedAmplitude ∧ PrescribedNatScaleFacts 600000000 1200000000

/-- First prescribed contraction. The centre-value and linearisation-defect estimates are the
finite differences obtained from (S.6.5) by the mean-value bound on the prescribed balls. -/
def PrescribedHopfNewtonContraction : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
  ∀ (H : E → ℝ → F) (D₀ : E ≃L[ℝ] F),
    ‖D₀.symm.toContinuousLinearMap‖ ≤ supplementDyadic 70000000 →
    ‖H 0 prescribedAmplitude‖ ≤ supplementDyadic 70000000 * prescribedAmplitude →
    (∀ u v, ‖u‖ ≤ prescribedHopfRadius → ‖v‖ ≤ prescribedHopfRadius →
      ‖H u prescribedAmplitude - H v prescribedAmplitude - D₀ (u - v)‖ ≤
        supplementDyadic 70000000 * (prescribedHopfRadius + prescribedAmplitude) * ‖u - v‖) →
    ∃! u : E, ‖u‖ ≤ prescribedHopfRadius ∧ H u prescribedAmplitude = 0

/-- The physical coordinate of the weighted Green sequence at n=N+k. -/
noncomputable def prescribedGreenCoordinate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : RestartedCG.ShadowingSequence E) (k : ℕ) : E :=
  (Real.sqrt ((prescribedStart + k : ℕ) : ℝ))⁻¹ • u k

/-- The forcing f_n in (S.7.13). -/
noncomputable def prescribedGreenForce {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (nonlinear remainder : ℕ → E → E) (n : ℕ) (x : E) : E :=
  (n : ℝ)⁻¹ • nonlinear n x + ((n : ℝ) ^ 2)⁻¹ • remainder n x

noncomputable def prescribedGreenBackwardTerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cu : ℕ → ℕ → E →L[ℝ] E) (nonlinear remainder : ℕ → E → E)
    (u : RestartedCG.ShadowingSequence E) (k i : ℕ) : E :=
  cu (prescribedStart + k) (prescribedStart + (k + i) + 1)
    (prescribedGreenForce nonlinear remainder (prescribedStart + (k + i))
      (prescribedGreenCoordinate u (k + i)))

/-- The output of the two sums in (S.7.13), multiplied by √n so that it
is represented in the sup norm. At k=0 the stable sum is empty. -/
noncomputable def prescribedGreenOutput {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (st cu : ℕ → ℕ → E →L[ℝ] E) (nonlinear remainder : ℕ → E → E)
    (u : RestartedCG.ShadowingSequence E) (k : ℕ) : E :=
  Real.sqrt ((prescribedStart + k : ℕ) : ℝ) •
    ((∑ i ∈ Finset.range k, st (prescribedStart + k) (prescribedStart + i + 1)
        (prescribedGreenForce nonlinear remainder (prescribedStart + i)
          (prescribedGreenCoordinate u i))) -
      ∑' i, prescribedGreenBackwardTerm cu nonlinear remainder u k i)

/-- Second prescribed contraction, from summability and the two estimates
in (S.7.15b) on the displayed Green sums. The fixed point is unique inside
the exact weighted ball of (S.7.12). -/
def PrescribedGreenContraction : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (st cu : ℕ → ℕ → E →L[ℝ] E) (nonlinear remainder : ℕ → E → E),
    let M := (prescribedScale : ℝ)
    let C_conv := 44 * supplementDyadic 100000000 / 3
    let L_nl := supplementDyadic 250000000
    let R_rem := supplementDyadic 410000000
    (∀ (u : RestartedCG.ShadowingSequence E), ‖u‖ ≤ 1 →
      ∀ k, Summable (prescribedGreenBackwardTerm cu nonlinear remainder u k)) →
    (∀ (u : RestartedCG.ShadowingSequence E), ‖u‖ ≤ 1 →
      ∀ k, ‖prescribedGreenOutput st cu nonlinear remainder u k‖ ≤ C_conv * (L_nl + R_rem) / M) →
    (∀ (u v : RestartedCG.ShadowingSequence E), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ∀ k, ‖prescribedGreenOutput st cu nonlinear remainder u k -
        prescribedGreenOutput st cu nonlinear remainder v k‖ ≤
        (2 * C_conv * L_nl / M + C_conv * R_rem / M ^ 2) * ‖u - v‖) →
    ∃! u : RestartedCG.ShadowingSequence E,
      ‖u‖ ≤ 1 ∧ ∀ k, u k = prescribedGreenOutput st cu nonlinear remainder u k

end ForsytheCG