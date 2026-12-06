module

public import ProofProject.SmoothFirstOrderRegularDivision
public import ProofProject.SmoothLocalSquareCancellation
public import ProofProject.SmoothNormalCrossingPairSquareDivision
public import ProofProject.SubmersionSquareDivision
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section


/-!
# Pair-square division after a rank-one normal split

At a rank-one point of a two-generator normal ideal, one generator can
still be used as a scalar coordinate. In that coordinate, ordinary-square
membership reduces to two divisibilities on the zero-coordinate face:

* the value of the function is divisible by the square of the residual
 normal;
* its derivative in the scalar-normal direction is divisible by the
 residual normal.

The theorem below performs the remaining Hadamard divisions explicitly.
It is independent of Noetherianity, associated primes, and
analytic local rings. The two face divisibilities are the geometric hypotheses of the application.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2400000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Rank-one coordinate reduction for ordinary pair-square division.

The last coordinate is the submersive normal.  The function `s` is the
other, possibly singular, normal.  No rank assumption is made on the
restriction `p ↦ s (p, 0)`: all singular local algebra is isolated in
`hfaceSquare` and `hfaceLinear`.
-/
theorem exists_contDiffAt_pair_sq_decomposition_of_rankOne_face_divisibilities
    {n : ℕ} {f s : P × ℝ → ℝ} {p₀ : P}
    {faceQuad faceLinear : P → ℝ}
    (hf : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) f (p₀, 0))
    (hs : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞) s (p₀, 0))
    (hfaceQuad : ContDiffAt ℝ (↑n : WithTop ℕ∞) faceQuad p₀)
    (hfaceLinear : ContDiffAt ℝ (↑n : WithTop ℕ∞) faceLinear p₀)
    (hfaceSquare : ∀ᶠ p in nhds p₀,
      f (p, 0) = s (p, 0) ^ 2 * faceQuad p)
    (hfaceLinearDiv : ∀ᶠ p in nhds p₀,
      fderiv ℝ f (p, 0) (0, 1) = s (p, 0) * faceLinear p) :
    ∃ quad cross residual : P × ℝ → ℝ,
      ContDiffAt ℝ (↑n : WithTop ℕ∞) quad (p₀, 0) ∧
      ContDiffAt ℝ (↑n : WithTop ℕ∞) cross (p₀, 0) ∧
      ContDiffAt ℝ (↑n : WithTop ℕ∞) residual (p₀, 0) ∧
      ∀ᶠ x in nhds (p₀, 0),
        f x = x.2 ^ 2 * quad x + x.2 * s x * cross x +
          s x ^ 2 * residual x := by
  let A : P × ℝ → ℝ :=
    parameterizedFirstOrderHadamardCoefficient f
  let B : P × ℝ → ℝ :=
    parameterizedFirstOrderHadamardCoefficient s
  let Q : P × ℝ → ℝ :=
    parameterizedFirstOrderHadamardCoefficient A
  have hf' : ContDiffAt ℝ (↑((n + 1) + 1) : WithTop ℕ∞)
      f (p₀, 0) := by
    simpa [Nat.add_assoc] using hf
  have hA : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞) A (p₀, 0) := by
    simpa only [A] using
      (contDiffAt_parameterizedFirstOrderHadamardCoefficient
        (n := n + 1) hf')
  have hB : ContDiffAt ℝ (↑n : WithTop ℕ∞) B (p₀, 0) := by
    simpa only [B] using
      (contDiffAt_parameterizedFirstOrderHadamardCoefficient
        (n := n) hs)
  have hQ : ContDiffAt ℝ (↑n : WithTop ℕ∞) Q (p₀, 0) := by
    simpa only [Q] using
      (contDiffAt_parameterizedFirstOrderHadamardCoefficient
        (n := n) hA)
  let residual : P × ℝ → ℝ := fun x ↦ faceQuad x.1
  let linear : P × ℝ → ℝ := fun x ↦ faceLinear x.1
  let quad : P × ℝ → ℝ := fun x ↦
    B x ^ 2 * residual x - B x * linear x + Q x
  let cross : P × ℝ → ℝ := fun x ↦
    linear x - 2 * B x * residual x
  have hresidual : ContDiffAt ℝ (↑n : WithTop ℕ∞)
      residual (p₀, 0) := by
    exact hfaceQuad.comp (p₀, 0) (by fun_prop)
  have hlinear : ContDiffAt ℝ (↑n : WithTop ℕ∞)
      linear (p₀, 0) := by
    exact hfaceLinear.comp (p₀, 0) (by fun_prop)
  have hquad : ContDiffAt ℝ (↑n : WithTop ℕ∞)
      quad (p₀, 0) := by
    dsimp only [quad]
    fun_prop
  have hcross : ContDiffAt ℝ (↑n : WithTop ℕ∞)
      cross (p₀, 0) := by
    dsimp only [cross]
    fun_prop
  have hTaylorF : ∀ᶠ x in nhds (p₀, 0),
      f x = f (x.1, 0) + x.2 * A x := by
    simpa only [A, smul_eq_mul] using
      (eventually_parameterized_eq_face_add_smul_firstOrderHadamard
        (n := n + 1) hf')
  have hTaylorS : ∀ᶠ x in nhds (p₀, 0),
      s x = s (x.1, 0) + x.2 * B x := by
    simpa only [B, smul_eq_mul] using
      (eventually_parameterized_eq_face_add_smul_firstOrderHadamard
        (n := n) hs)
  have hTaylorA : ∀ᶠ x in nhds (p₀, 0),
      A x = A (x.1, 0) + x.2 * Q x := by
    simpa only [Q, smul_eq_mul] using
      (eventually_parameterized_eq_face_add_smul_firstOrderHadamard
        (n := n) hA)
  have hfstTendsto : Tendsto (fun x : P × ℝ ↦ x.1)
      (nhds (p₀, 0)) (nhds p₀) := by
    have hfst : ContinuousAt (fun x : P × ℝ ↦ x.1) (p₀, 0) := by
      fun_prop
    exact hfst.tendsto
  have hfaceSquare' : ∀ᶠ x in nhds (p₀, 0),
      f (x.1, 0) = s (x.1, 0) ^ 2 * residual x := by
    have h := hfstTendsto.eventually hfaceSquare
    simpa only [residual] using h
  have hfaceLinear' : ∀ᶠ x in nhds (p₀, 0),
      A (x.1, 0) = s (x.1, 0) * linear x := by
    have h := hfstTendsto.eventually hfaceLinearDiv
    filter_upwards [h] with x hx
    simpa only [A, linear,
      parameterizedFirstOrderHadamardCoefficient_zero] using hx
  refine ⟨quad, cross, residual, hquad, hcross, hresidual, ?_⟩
  filter_upwards [hTaylorF, hTaylorS, hTaylorA,
      hfaceSquare', hfaceLinear'] with x hF hS hAexp hF₀ hA₀
  dsimp only [quad, cross]
  rw [hF, hF₀, hAexp, hA₀]
  have hs₀ : s (x.1, 0) = s x - x.2 * B x := by
    linarith [hS]
  rw [hs₀]
  ring

/-- Vanishing on both axes of a normal crossing forces divisibility by the
crossing equation.  In coordinates `((p,u),v)`, a `C^(n+2)` germ which
vanishes on `u = 0` and on `v = 0` is exactly `u*v` times a `C^n` germ.

This is the companion to
`exists_contDiffAt_crossing_sq_factor_of_axis_jets`: it applies to the
derivative in the submersive primary-normal direction.
-/
theorem exists_contDiffAt_crossing_factor_of_axis_values
    {n : ℕ} {g : (P × ℝ) × ℝ → ℝ} {p₀ : P}
    (hg : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) g ((p₀, 0), 0))
    (hvalueV : ∀ᶠ pu in nhds (p₀, 0), g (pu, 0) = 0)
    (hvalueU : ∀ᶠ pv in nhds (p₀, 0),
      g ((pv.1, 0), pv.2) = 0) :
    ∃ q : (P × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ (↑n : WithTop ℕ∞) q ((p₀, 0), 0) ∧
      ∀ᶠ x in nhds ((p₀, 0), 0),
        g x = (x.1.2 * x.2) * q x := by
  let base : (P × ℝ) × ℝ := ((p₀, 0), 0)
  have hg' : ContDiffAt ℝ
      (↑((n + 1) + 1) : WithTop ℕ∞) g base := by
    simpa only [base, Nat.add_assoc, Nat.reduceAdd] using hg
  obtain ⟨qV, hqV, hfactorV⟩ :=
    exists_contDiffAt_factor_last
      (P := P × ℝ) (F := ℝ) (n := n + 1) hg' hvalueV
  let swap : (P × ℝ) × ℝ → (P × ℝ) × ℝ := fun x ↦
    ((x.1.1, x.2), x.1.2)
  let qSwap : (P × ℝ) × ℝ → ℝ := fun x ↦ qV (swap x)
  have hswap : ContDiff ℝ (↑(n + 1) : WithTop ℕ∞) swap := by
    dsimp only [swap]
    fun_prop
  have hswapBase : swap base = base := rfl
  have hqSwap : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞)
      qSwap base := by
    have hout : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞)
        qV (swap base) := by
      rw [hswapBase]
      simpa only [base] using hqV
    exact hout.comp base hswap.contDiffAt
  let insertU : P × ℝ → (P × ℝ) × ℝ := fun pv ↦
    ((pv.1, 0), pv.2)
  have hinsertU : ContDiff ℝ (↑(n + 1) : WithTop ℕ∞) insertU := by
    dsimp only [insertU]
    fun_prop
  have hinsertUBase : insertU (p₀, 0) = base := rfl
  have hinsertUT : Tendsto insertU (nhds (p₀, 0)) (nhds base) := by
    rw [← hinsertUBase]
    exact hinsertU.continuous.continuousAt.tendsto
  let faceQ : P × ℝ → ℝ := fun pv ↦ qV (insertU pv)
  have hfaceQ : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞)
      faceQ (p₀, 0) := by
    have hout : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞)
        qV (insertU (p₀, 0)) := by
      rw [hinsertUBase]
      simpa only [base] using hqV
    exact hout.comp (p₀, 0) hinsertU.contDiffAt
  have hfactorUFace : ∀ᶠ pv in nhds (p₀, 0),
      pv.2 * faceQ pv = 0 := by
    have hf := hinsertUT.eventually hfactorV
    filter_upwards [hf, hvalueU] with pv hfac hzero
    change g (insertU pv) = pv.2 * qV (insertU pv) at hfac
    change g (insertU pv) = 0 at hzero
    rw [← hfac, hzero]
  have hfactorUFaceSq : ∀ᶠ pv in nhds (p₀, 0),
      pv.2 ^ 2 * faceQ pv = 0 := by
    filter_upwards [hfactorUFace] with pv hpv
    calc
      pv.2 ^ 2 * faceQ pv = pv.2 * (pv.2 * faceQ pv) := by ring
      _ = 0 := by rw [hpv, mul_zero]
  have hfaceQZero : ∀ᶠ pv in nhds (p₀, 0), faceQ pv = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      hfaceQ hfactorUFaceSq
  have hqSwapFace : ∀ᶠ pv in nhds (p₀, 0),
      qSwap (pv, 0) = 0 := by
    simpa only [qSwap, swap, faceQ, insertU] using hfaceQZero
  obtain ⟨qSwap₂, hqSwap₂, hfactorU⟩ :=
    exists_contDiffAt_factor_last
      (P := P × ℝ) (F := ℝ) (n := n)
        hqSwap hqSwapFace
  let q : (P × ℝ) × ℝ → ℝ := fun x ↦ qSwap₂ (swap x)
  have hq : ContDiffAt ℝ (↑n : WithTop ℕ∞) q base := by
    have hout : ContDiffAt ℝ (↑n : WithTop ℕ∞)
        qSwap₂ (swap base) := by
      rw [hswapBase]
      exact hqSwap₂
    exact hout.comp base (hswap.of_le (by norm_num)).contDiffAt
  have hswapT : Tendsto swap (nhds base) (nhds base) := by
    rw [← hswapBase]
    exact hswap.continuous.continuousAt.tendsto
  have hfactorU' : ∀ᶠ x in nhds base,
      qV x = x.1.2 * q x := by
    have hpull := hswapT.eventually hfactorU
    filter_upwards [hpull] with x hx
    change qSwap (swap x) = (swap x).2 * qSwap₂ (swap x) at hx
    simpa only [qSwap, q, swap, smul_eq_mul] using hx
  refine ⟨q, hq, ?_⟩
  filter_upwards [hfactorV, hfactorU'] with x hv hu
  rw [show g x = x.2 * qV x by simpa only [smul_eq_mul] using hv, hu]
  ring

/-- A nonzero diagonal quadratic coefficient upgrades the crossing factor
to a local unit.  This is the differential input needed after the two tied
factor branches have been straightened to the coordinate axes.

The full zero first derivative is exactly what the collision-safe corner
jet supplies.  On the diagonal `u=v=t`, the factorization is `g=t²*q`, so
the general square-quotient coefficient theorem identifies `q` at the base
with the displayed Hadamard coefficient. -/
theorem
    exists_contDiffAt_crossing_factor_unit_of_axis_values_of_nonzero_diagonal
    {n : ℕ} {g : (P × ℝ) × ℝ → ℝ} {p₀ : P}
    (hg : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) g ((p₀, 0), 0))
    (hvalueV : ∀ᶠ pu in nhds (p₀, 0), g (pu, 0) = 0)
    (hvalueU : ∀ᶠ pv in nhds (p₀, 0),
      g ((pv.1, 0), pv.2) = 0)
    (hlinear : fderiv ℝ g ((p₀, 0), 0) = 0)
    (hdiagonal :
      secondOrderHadamardCoefficient
          (fun t : ℝ ↦ g ((p₀, t), t)) 0 1 0 ≠ 0) :
    ∃ q : (P × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ (↑n : WithTop ℕ∞) q ((p₀, 0), 0) ∧
      q ((p₀, 0), 0) ≠ 0 ∧
      ∀ᶠ x in nhds ((p₀, 0), 0),
        g x = (x.1.2 * x.2) * q x := by
  let base : (P × ℝ) × ℝ := ((p₀, 0), 0)
  obtain ⟨q, hq, hfactor⟩ :=
    exists_contDiffAt_crossing_factor_of_axis_values
      (P := P) (n := n) hg hvalueV hvalueU
  let line : ℝ → (P × ℝ) × ℝ := fun t ↦ ((p₀, t), t)
  let diagonal : ℝ → ℝ := fun t ↦ g (line t)
  let diagonalQ : ℝ → ℝ := fun t ↦ q (line t)
  have hline : ContDiff ℝ ⊤ line := by
    dsimp only [line]
    fun_prop
  have hline0 : line 0 = base := rfl
  have hlineT : Tendsto line (nhds 0) (nhds base) := by
    rw [← hline0]
    exact hline.continuous.continuousAt.tendsto
  have hgTwo : ContDiffAt ℝ 2 g base := by
    simpa only [base] using hg.of_le (by norm_cast; omega)
  have hdiagonalSmooth : ContDiffAt ℝ 2 diagonal 0 := by
    have hout : ContDiffAt ℝ 2 g (line 0) := by
      rw [hline0]
      exact hgTwo
    exact hout.comp 0 (hline.of_le (by norm_num)).contDiffAt
  have hqContinuous : ContinuousAt diagonalQ 0 := by
    have hout : ContinuousAt q (line 0) := by
      rw [hline0]
      exact hq.continuousAt
    exact hout.comp hline.continuous.continuousAt
  have hfactorDiagonal : ∀ᶠ t in nhds 0,
      diagonal t = t ^ 2 * diagonalQ t := by
    have hpull := hlineT.eventually hfactor
    filter_upwards [hpull] with t ht
    change g (line t) = t ^ 2 * q (line t)
    rw [ht]
    ring
  have hzeroV : (fun pu : P × ℝ ↦ g (pu, 0)) =ᶠ[nhds (p₀, 0)]
      (fun _ ↦ (0 : ℝ)) := hvalueV
  have hdiagonal0 : diagonal 0 = 0 := by
    change g ((p₀, 0), 0) = 0
    exact hzeroV.self_of_nhds
  have hlineDeriv : HasDerivAt line (((0 : P), 1), 1) 0 := by
    dsimp only [line]
    exact
      ((hasDerivAt_const (x := (0 : ℝ)) p₀).prodMk
        (hasDerivAt_id (𝕜 := ℝ) 0)).prodMk
          (hasDerivAt_id (𝕜 := ℝ) 0)
  have hdiagonalDeriv : HasDerivAt diagonal 0 0 := by
    have hgFD : HasFDerivAt g (fderiv ℝ g base) base :=
      hgTwo.differentiableAt (by norm_num) |>.hasFDerivAt
    have hcomp := hgFD.comp_hasDerivAt_of_eq 0 hlineDeriv hline0.symm
    rw [hlinear] at hcomp
    change HasDerivAt (g ∘ line) 0 0
    exact hcomp
  have hnormal : ContDiffAt ℝ 2 (fun t : ℝ ↦ t) 0 := by fun_prop
  have hnormalDeriv : fderiv ℝ (fun t : ℝ ↦ t) 0 1 = 1 := by simp
  have hdiagonalFDeriv : fderiv ℝ diagonal 0 1 = 0 := by
    rw [hdiagonalDeriv.hasFDerivAt.fderiv]
    simp
  have hqBase := sq_factor_coefficient_at_base
    (E := ℝ) (normal := fun t : ℝ ↦ t)
    (f := diagonal) (q := diagonalQ) (x₀ := 0) (v := 1)
    hnormal rfl hnormalDeriv hdiagonalSmooth hdiagonal0
      hdiagonalFDeriv hqContinuous hfactorDiagonal
  refine ⟨q, hq, ?_, hfactor⟩
  intro hzero
  apply hdiagonal
  rw [← hqBase]
  simpa only [diagonalQ, line, base] using hzero

/-- Zero full jets on both axes of a normal crossing force divisibility by
the square of the crossing equation. This is the local analytic content
needed on the `z = 0` face in the tied-branch model from the ideal-membership criterion.

The coordinates are `((p,u),v)`. The first two axis hypotheses give the
zero value and the normal derivative on `v = 0`; the last two give the
corresponding data on `u = 0`. The proof divides first by `v^2`, cancels
that factor from the `u = 0` data, and then divides by `u^2`.
-/
theorem exists_contDiffAt_crossing_sq_factor_of_axis_jets
    {n : ℕ} {g : (P × ℝ) × ℝ → ℝ} {p₀ : P}
    (hg : ContDiffAt ℝ (↑(n + 4) : WithTop ℕ∞) g ((p₀, 0), 0))
    (hvalueV : ∀ᶠ pu in nhds (p₀, 0), g (pu, 0) = 0)
    (hlinearV : ∀ᶠ pu in nhds (p₀, 0),
      fderiv ℝ g (pu, 0) (0, 1) = 0)
    (hvalueU : ∀ᶠ pv in nhds (p₀, 0),
      g ((pv.1, 0), pv.2) = 0)
    (hlinearU : ∀ᶠ pv in nhds (p₀, 0),
      fderiv ℝ g ((pv.1, 0), pv.2) ((0, 1), 0) = 0) :
    ∃ q : (P × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ (↑n : WithTop ℕ∞) q ((p₀, 0), 0) ∧
      ∀ᶠ x in nhds ((p₀, 0), 0),
        g x = (x.1.2 * x.2) ^ 2 * q x := by
  let base : (P × ℝ) × ℝ := ((p₀, 0), 0)
  have hg' : ContDiffAt ℝ
      (↑((n + 2) + 2) : WithTop ℕ∞) g base := by
    simpa only [base, Nat.add_assoc, Nat.reduceAdd] using hg
  obtain ⟨qV, hqV, hfactorV⟩ :=
    exists_contDiffAt_sq_factor_last
      (P := P × ℝ) (F := ℝ) (n := n + 2)
        hg' hvalueV hlinearV
  let swap : (P × ℝ) × ℝ → (P × ℝ) × ℝ := fun x ↦
    ((x.1.1, x.2), x.1.2)
  let qSwap : (P × ℝ) × ℝ → ℝ := fun x ↦ qV (swap x)
  have hswap : ContDiff ℝ (↑(n + 2) : WithTop ℕ∞) swap := by
    dsimp only [swap]
    fun_prop
  have hswapBase : swap base = base := rfl
  have hqSwap : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞)
      qSwap base := by
    have hout : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞)
        qV (swap base) := by
      rw [hswapBase]
      exact hqV
    exact hout.comp base hswap.contDiffAt
  let insertU : P × ℝ → (P × ℝ) × ℝ := fun pv ↦
    ((pv.1, 0), pv.2)
  have hinsertU : ContDiff ℝ (↑(n + 2) : WithTop ℕ∞) insertU := by
    dsimp only [insertU]
    fun_prop
  have hinsertUBase : insertU (p₀, 0) = base := rfl
  have hinsertUT : Tendsto insertU (nhds (p₀, 0)) (nhds base) := by
    rw [← hinsertUBase]
    exact hinsertU.continuous.continuousAt.tendsto
  let faceQ : P × ℝ → ℝ := fun pv ↦ qV (insertU pv)
  have hfaceQ : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞)
      faceQ (p₀, 0) := by
    have hout : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞)
        qV (insertU (p₀, 0)) := by
      rw [hinsertUBase]
      exact hqV
    exact hout.comp (p₀, 0) hinsertU.contDiffAt
  have hfactorUFace : ∀ᶠ pv in nhds (p₀, 0),
      pv.2 ^ 2 * faceQ pv = 0 := by
    have hf := hinsertUT.eventually hfactorV
    filter_upwards [hf, hvalueU] with pv hfac hzero
    change g (insertU pv) = pv.2 ^ 2 * qV (insertU pv) at hfac
    change g (insertU pv) = 0 at hzero
    rw [← hfac, hzero]
  have hfaceQZero : ∀ᶠ pv in nhds (p₀, 0), faceQ pv = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      hfaceQ hfactorUFace
  have hqSwapFace : ∀ᶠ pv in nhds (p₀, 0),
      qSwap (pv, 0) = 0 := by
    simpa only [qSwap, swap, faceQ, insertU] using hfaceQZero

  have hqVbase : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) qV base := by
    simpa only [base] using hqV
  have hqVDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ qV x :=
    (hqVbase.eventually (by
      intro h
      exact WithTop.coe_ne_top (WithTop.coe_eq_coe.mp h))).mono fun _ hx ↦
      hx.differentiableAt (by norm_num)
  have hfactorVDeriv : fderiv ℝ g =ᶠ[nhds base]
      fderiv ℝ (fun x ↦ x.2 ^ 2 * qV x) := by
    have hfac : (fun x ↦ g x) =ᶠ[nhds base]
        (fun x ↦ x.2 ^ 2 * qV x) := by
      filter_upwards [hfactorV] with x hx
      simpa only [smul_eq_mul] using hx
    exact Filter.EventuallyEq.fderiv hfac
  have hlinearFaceFactor : ∀ᶠ pv in nhds (p₀, 0),
      pv.2 ^ 2 *
          fderiv ℝ qV (insertU pv) (((0 : P), 1), 0) = 0 := by
    have hderiv := hinsertUT.eventually hfactorVDeriv
    have hdiff := hinsertUT.eventually hqVDiff
    filter_upwards [hderiv, hdiff, hlinearU] with pv hderiv hdiff hzero
    have hrhs :
        fderiv ℝ (fun x : (P × ℝ) × ℝ ↦ x.2 ^ 2 * qV x)
            (insertU pv) (((0 : P), 1), 0) =
          pv.2 ^ 2 * fderiv ℝ qV (insertU pv) (((0 : P), 1), 0) := by
      have hcoordZero :
          fderiv ℝ (fun x : (P × ℝ) × ℝ ↦ x.2 ^ 2)
              (insertU pv) (((0 : P), 1), 0) = 0 := by
        have hcoord :=
          (hasFDerivAt_snd (p := insertU pv) (𝕜 := ℝ)).pow 2
        rw [hcoord.fderiv]
        simp [insertU]
      rw [fderiv_fun_mul (by fun_prop) hdiff]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hcoordZero]
      simp [insertU]
    change fderiv ℝ g (insertU pv) (((0 : P), 1), 0) = 0 at hzero
    rw [hderiv, hrhs] at hzero
    exact hzero
  let faceD : P × ℝ → ℝ := fun pv ↦
    fderiv ℝ qV (insertU pv) (((0 : P), 1), 0)
  have hfaceD : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞)
      faceD (p₀, 0) := by
    have hdf : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞)
        (fderiv ℝ qV) base := by
      exact hqVbase.fderiv_right
        (m := ↑(n + 1)) (by norm_cast)
    have hdfInsert : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞)
        (fun pv ↦ fderiv ℝ qV (insertU pv)) (p₀, 0) := by
      have hout : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞)
          (fderiv ℝ qV) (insertU (p₀, 0)) := by
        rw [hinsertUBase]
        exact hdf
      exact hout.comp (p₀, 0)
        (hinsertU.of_le (by
          norm_cast
          omega)).contDiffAt
    have heval : ContDiff ℝ (↑(n + 1) : WithTop ℕ∞)
        (fun T : ((P × ℝ) × ℝ →L[ℝ] ℝ) ↦
          T (((0 : P), 1), 0)) := by
      fun_prop
    exact heval.contDiffAt.comp (p₀, 0) hdfInsert
  have hfaceDFactor : ∀ᶠ pv in nhds (p₀, 0),
      pv.2 ^ 2 * faceD pv = 0 := by
    simpa only [faceD] using hlinearFaceFactor
  have hfaceDZero : ∀ᶠ pv in nhds (p₀, 0), faceD pv = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      hfaceD hfaceDFactor
  have hqSwapLinear : ∀ᶠ pv in nhds (p₀, 0),
      fderiv ℝ qSwap (pv, 0) (0, 1) = 0 := by
    let swap' : ((P × ℝ) × ℝ) →L[ℝ] ((P × ℝ) × ℝ) :=
      ((ContinuousLinearMap.fst ℝ P ℝ ∘L
          ContinuousLinearMap.fst ℝ (P × ℝ) ℝ).prod
        (ContinuousLinearMap.snd ℝ (P × ℝ) ℝ)).prod
      (ContinuousLinearMap.snd ℝ P ℝ ∘L
        ContinuousLinearMap.fst ℝ (P × ℝ) ℝ)
    have hswapDeriv : ∀ x,
        HasFDerivAt swap swap' x := by
      intro x
      dsimp only [swap, swap']
      fun_prop
    have hqVDiffFace := hinsertUT.eventually hqVDiff
    filter_upwards [hfaceDZero, hqVDiffFace] with pv hzero hdiff
    have hcomp := hdiff.hasFDerivAt.comp (pv, 0) (hswapDeriv (pv, 0))
    have hcomp' : HasFDerivAt qSwap
        (fderiv ℝ qV (insertU pv) ∘L swap') (pv, 0) := by
      simpa only [qSwap, swap, insertU, Function.comp_def] using hcomp
    have hmap :
        swap' (0, 1) = (((0 : P), 1), 0) := by
      simp [swap']
    change fderiv ℝ qSwap (pv, 0) (0, 1) = 0
    rw [hcomp'.fderiv, ContinuousLinearMap.comp_apply, hmap]
    exact hzero
  obtain ⟨qSwap₂, hqSwap₂, hfactorU⟩ :=
    exists_contDiffAt_sq_factor_last
      (P := P × ℝ) (F := ℝ) (n := n)
        hqSwap hqSwapFace hqSwapLinear
  let q : (P × ℝ) × ℝ → ℝ := fun x ↦ qSwap₂ (swap x)
  have hq : ContDiffAt ℝ (↑n : WithTop ℕ∞) q base := by
    have hout : ContDiffAt ℝ (↑n : WithTop ℕ∞)
        qSwap₂ (swap base) := by
      rw [hswapBase]
      exact hqSwap₂
    exact hout.comp base (hswap.of_le (by norm_num)).contDiffAt
  have hswapT : Tendsto swap (nhds base) (nhds base) := by
    rw [← hswapBase]
    exact hswap.continuous.continuousAt.tendsto
  have hfactorU' : ∀ᶠ x in nhds base,
      qV x = x.1.2 ^ 2 * q x := by
    have hpull := hswapT.eventually hfactorU
    filter_upwards [hpull] with x hx
    change qSwap (swap x) = (swap x).2 ^ 2 * qSwap₂ (swap x) at hx
    simpa only [qSwap, q, swap] using hx
  refine ⟨q, hq, ?_⟩
  filter_upwards [hfactorV, hfactorU'] with x hv hu
  rw [show g x = x.2 ^ 2 * qV x by simpa only [smul_eq_mul] using hv,
    hu]
  ring

/-- Complete normal-crossing pair-square division from branchwise jets.

The last coordinate `z` is the submersive primary normal and the two
preceding coordinates `u,v` are equations for the two reduced tied
branches.  The six displayed face hypotheses are precisely the restrictions
of a zero full first jet on the two fixed branches.  The conclusion is
ordinary-square membership for the model pair `(z,u*v)`.
-/
theorem
    exists_contDiffAt_normalCrossing_pair_sq_decomposition_of_face_axis_jets
    {n : ℕ} {f : ((P × ℝ) × ℝ) × ℝ → ℝ} {p₀ : P}
    (hf : ContDiffAt ℝ (↑(n + 4) : WithTop ℕ∞)
      f (((p₀, 0), 0), 0))
    (hvalueV : ∀ᶠ pu in nhds (p₀, 0), f ((pu, 0), 0) = 0)
    (hlinearV : ∀ᶠ pu in nhds (p₀, 0),
      fderiv ℝ (fun q : (P × ℝ) × ℝ ↦ f (q, 0))
        (pu, 0) (0, 1) = 0)
    (hvalueU : ∀ᶠ pv in nhds (p₀, 0),
      f (((pv.1, 0), pv.2), 0) = 0)
    (hlinearU : ∀ᶠ pv in nhds (p₀, 0),
      fderiv ℝ (fun q : (P × ℝ) × ℝ ↦ f (q, 0))
        ((pv.1, 0), pv.2) ((0, 1), 0) = 0)
    (hprimaryV : ∀ᶠ pu in nhds (p₀, 0),
      fderiv ℝ f ((pu, 0), 0) (0, 1) = 0)
    (hprimaryU : ∀ᶠ pv in nhds (p₀, 0),
      fderiv ℝ f (((pv.1, 0), pv.2), 0) (0, 1) = 0) :
    ∃ quad cross opposite : ((P × ℝ) × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ (↑n : WithTop ℕ∞) quad (((p₀, 0), 0), 0) ∧
      ContDiffAt ℝ (↑n : WithTop ℕ∞) cross (((p₀, 0), 0), 0) ∧
      ContDiffAt ℝ (↑n : WithTop ℕ∞) opposite (((p₀, 0), 0), 0) ∧
      ∀ᶠ x in nhds (((p₀, 0), 0), 0),
        f x = x.2 ^ 2 * quad x +
          x.2 * (x.1.1.2 * x.1.2) * cross x +
          (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
  let Face := (P × ℝ) × ℝ
  let base : Face × ℝ := (((p₀, 0), 0), 0)
  let face : Face → ℝ := fun q ↦ f (q, 0)
  have hface : ContDiffAt ℝ (↑(n + 4) : WithTop ℕ∞)
      face ((p₀, 0), 0) := by
    have hinsert : ContDiffAt ℝ (↑(n + 4) : WithTop ℕ∞)
        (fun q : Face ↦ (q, (0 : ℝ))) ((p₀, 0), 0) := by
      fun_prop
    exact hf.comp ((p₀, 0), 0) hinsert
  obtain ⟨faceSquare, hfaceSquare, hvalue⟩ :=
    exists_contDiffAt_crossing_sq_factor_of_axis_jets
      (P := P) (n := n) hface hvalueV hlinearV hvalueU hlinearU
  let primary : Face → ℝ := fun q ↦
    fderiv ℝ f (q, 0) (0, 1)
  have hprimary : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞)
      primary ((p₀, 0), 0) := by
    have hdf : ContDiffAt ℝ (↑(n + 3) : WithTop ℕ∞)
        (fderiv ℝ f) base := by
      exact hf.fderiv_right (m := ↑(n + 3)) (by norm_cast)
    let insert : Face → Face × ℝ := fun q ↦ (q, 0)
    have hinsert : ContDiff ℝ (↑(n + 3) : WithTop ℕ∞) insert := by
      dsimp only [insert]
      fun_prop
    have hdfInsert : ContDiffAt ℝ (↑(n + 3) : WithTop ℕ∞)
        (fun q ↦ fderiv ℝ f (insert q)) ((p₀, 0), 0) := by
      have hout : ContDiffAt ℝ (↑(n + 3) : WithTop ℕ∞)
          (fderiv ℝ f) (insert ((p₀, 0), 0)) := by
        simpa only [insert, base] using hdf
      exact hout.comp ((p₀, 0), 0) hinsert.contDiffAt
    have heval : ContDiff ℝ (↑(n + 3) : WithTop ℕ∞)
        (fun T : (Face × ℝ →L[ℝ] ℝ) ↦ T (0, 1)) := by
      fun_prop
    exact (heval.contDiffAt.comp ((p₀, 0), 0) hdfInsert).of_le
      (by norm_cast; omega)
  obtain ⟨faceCross, hfaceCross, hprimaryFactor⟩ :=
    exists_contDiffAt_crossing_factor_of_axis_values
      (P := P) (n := n) hprimary hprimaryV hprimaryU
  have hfCore : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞)
      f base := hf.of_le (by norm_cast; omega)
  exact exists_contDiffAt_normalCrossing_pair_sq_decomposition_last_three
    hfCore hfaceSquare hfaceCross hvalue hprimaryFactor

/-- Regularity-preserving triangular change from the crossing generator
`t` to the actual opposite normal `s = unit*t + z*d`.

The inverse-unit identity is only required as a germ. In the application it follows from `unit x₀ ≠ 0` after shrinking the tied chart.
-/
theorem exists_contDiffAt_pair_sq_decomposition_change_opposite
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {x₀ : E}
    {f z t s unit unitInv d a b c : E → ℝ}
    (ha : ContDiffAt ℝ n a x₀)
    (hb : ContDiffAt ℝ n b x₀)
    (hc : ContDiffAt ℝ n c x₀)
    (hunitInv : ContDiffAt ℝ n unitInv x₀)
    (hd : ContDiffAt ℝ n d x₀)
    (hinv : ∀ᶠ x in nhds x₀, unitInv x * unit x = 1)
    (hs : ∀ᶠ x in nhds x₀,
      s x = unit x * t x + z x * d x)
    (hf : ∀ᶠ x in nhds x₀,
      f x = z x ^ 2 * a x + z x * t x * b x + t x ^ 2 * c x) :
    ∃ A B C : E → ℝ,
      ContDiffAt ℝ n A x₀ ∧ ContDiffAt ℝ n B x₀ ∧
      ContDiffAt ℝ n C x₀ ∧
      ∀ᶠ x in nhds x₀,
        f x = z x ^ 2 * A x + z x * s x * B x + s x ^ 2 * C x := by
  let A : E → ℝ := fun x ↦
    a x - unitInv x * d x * b x +
      unitInv x ^ 2 * d x ^ 2 * c x
  let B : E → ℝ := fun x ↦
    unitInv x * b x - 2 * unitInv x ^ 2 * d x * c x
  let C : E → ℝ := fun x ↦ unitInv x ^ 2 * c x
  have hA : ContDiffAt ℝ n A x₀ := by
    dsimp only [A]
    fun_prop
  have hB : ContDiffAt ℝ n B x₀ := by
    dsimp only [B]
    fun_prop
  have hC : ContDiffAt ℝ n C x₀ := by
    dsimp only [C]
    fun_prop
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  have hchange := normalCrossing_pair_sq_decomposition_change_opposite
    (l := nhds x₀) hinv hs hf
  simpa only [A, B, C] using hchange

/-! ## The exact one-variable input to the tied Morse chart -/

/-- A critical value of a real polynomial has an exact square factor, and
the value of the residual factor at the critical point is half the second
derivative. Thus a nondegenerate critical point makes the residual factor
a unit. This is the algebraic part of the ideal-membership criterion; no analytic preparation or
local-ring argument is involved. -/
theorem exists_polynomial_criticalValue_sq_factor
    {p : Polynomial ℝ} {r : ℝ}
    (hcritical : p.derivative.eval r = 0) :
    ∃ H : Polynomial ℝ,
      p - Polynomial.C (p.eval r) =
          (Polynomial.X - Polynomial.C r) ^ 2 * H ∧
        2 * H.eval r = p.derivative.derivative.eval r := by
  have hdvd : (Polynomial.X - Polynomial.C r) ^ 2 ∣
      p - Polynomial.C (p.eval r) := by
    rw [Polynomial.X_sub_C_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
    intro d hd
    have hd_cases : d = 0 ∨ d = 1 := by omega
    rcases hd_cases with rfl | rfl
    · change (Polynomial.taylor r
          (p - Polynomial.C (p.eval r))).coeff 0 = 0
      rw [Polynomial.taylor_coeff_zero]
      simp
    · change (Polynomial.taylor r
          (p - Polynomial.C (p.eval r))).coeff 1 = 0
      rw [Polynomial.taylor_coeff_one]
      simpa using hcritical
  obtain ⟨H, hH⟩ := hdvd
  refine ⟨H, hH, ?_⟩
  have hsecond := congrArg
    (fun q : Polynomial ℝ ↦ q.derivative.derivative.eval r) hH
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C,
    sub_zero] at hsecond
  simp [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C_sq] at hsecond
  linarith

/-- Nonzero second derivative is exactly the unit condition in the preceding
critical-value square factorization. -/
theorem exists_polynomial_criticalValue_sq_factor_unit
    {p : Polynomial ℝ} {r : ℝ}
    (hcritical : p.derivative.eval r = 0)
    (hsecond : p.derivative.derivative.eval r ≠ 0) :
    ∃ H : Polynomial ℝ,
      p - Polynomial.C (p.eval r) =
          (Polynomial.X - Polynomial.C r) ^ 2 * H ∧
        H.eval r ≠ 0 := by
  obtain ⟨H, hfactor, hvalue⟩ :=
    exists_polynomial_criticalValue_sq_factor hcritical
  refine ⟨H, hfactor, ?_⟩
  intro hzero
  apply hsecond
  rw [← hvalue, hzero, mul_zero]

private theorem analyticAt_real_sqrt_of_pos_rankOne
    {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have hmodel : AnalyticAt ℝ
      (fun y : ℝ ↦ Real.exp (Real.log y / 2)) x :=
    ((analyticAt_id.log hx).div_const (c := (2 : ℝ))).rexp'
  apply hmodel.congr
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [← Real.exp_log (Real.sqrt_pos.2 hy), Real.log_sqrt hy.le]

/-- Exact one-dimensional analytic Morse coordinate at a positive
nondegenerate critical point.  The coordinate is the explicit function
`s(x) = (x-r) * sqrt (H.eval x)` produced from polynomial division; its
strict derivative at `r` is nonzero, so the inverse-function theorem applies
without any preparation theorem. -/
theorem exists_polynomial_positiveCritical_morseCoordinate
    {p : Polynomial ℝ} {r : ℝ}
    (hcritical : p.derivative.eval r = 0)
    (hsecond : 0 < p.derivative.derivative.eval r) :
    ∃ H : Polynomial ℝ, ∃ s : ℝ → ℝ,
      p - Polynomial.C (p.eval r) =
          (Polynomial.X - Polynomial.C r) ^ 2 * H ∧
        0 < H.eval r ∧
        AnalyticAt ℝ s r ∧
        s r = 0 ∧
        HasStrictDerivAt s (Real.sqrt (H.eval r)) r ∧
        Real.sqrt (H.eval r) ≠ 0 ∧
        ∀ᶠ x in nhds r, p.eval x - p.eval r = s x ^ 2 := by
  obtain ⟨H, hfactor, hvalue⟩ :=
    exists_polynomial_criticalValue_sq_factor hcritical
  have hHpos : 0 < H.eval r := by linarith
  let s : ℝ → ℝ := fun x ↦
    (x - r) * Real.sqrt (H.eval x)
  have hHevalAnalytic : AnalyticAt ℝ (fun x ↦ H.eval x) r :=
    AnalyticOnNhd.eval_polynomial H r (Set.mem_univ r)
  have hsqrtAt : AnalyticAt ℝ (fun y : ℝ ↦ Real.sqrt y)
      (H.eval r) := analyticAt_real_sqrt_of_pos_rankOne hHpos
  have hsqrtAnalytic : AnalyticAt ℝ
      (fun x ↦ Real.sqrt (H.eval x)) r :=
    by
      have hcomp := AnalyticAt.comp
        (𝕜 := ℝ) (E := ℝ) (F := ℝ) (G := ℝ)
        (g := fun y : ℝ ↦ Real.sqrt y)
        (f := fun x : ℝ ↦ H.eval x) (x := r)
        hsqrtAt hHevalAnalytic
      change AnalyticAt ℝ
        ((fun y : ℝ ↦ Real.sqrt y) ∘ (fun x : ℝ ↦ H.eval x)) r
      exact hcomp
  have hsAnalytic : AnalyticAt ℝ s r := by
    exact (analyticAt_id.sub analyticAt_const).mul hsqrtAnalytic
  have hsubDeriv : HasDerivAt (fun x : ℝ ↦ x - r) 1 r :=
    (hasDerivAt_id r).sub_const r
  have hHDeriv : HasDerivAt (fun x ↦ H.eval x)
      (H.derivative.eval r) r := H.hasDerivAt r
  have hsqrtDeriv : HasDerivAt (fun x ↦ Real.sqrt (H.eval x))
      (H.derivative.eval r / (2 * Real.sqrt (H.eval r))) r :=
    hHDeriv.sqrt hHpos.ne'
  have hsDeriv : deriv s r = Real.sqrt (H.eval r) := by
    change deriv (fun x : ℝ ↦ (x - r) * Real.sqrt (H.eval x)) r =
      Real.sqrt (H.eval r)
    rw [deriv_fun_mul hsubDeriv.differentiableAt
      hsqrtDeriv.differentiableAt, hsubDeriv.deriv, hsqrtDeriv.deriv]
    simp
  have hsStrict : HasStrictDerivAt s (Real.sqrt (H.eval r)) r := by
    have hstrict := hsAnalytic.hasStrictDerivAt
    rw [hsDeriv] at hstrict
    exact hstrict
  have hslope : Real.sqrt (H.eval r) ≠ 0 :=
    (Real.sqrt_pos.2 hHpos).ne'
  have hHposEventually : ∀ᶠ x in nhds r, 0 < H.eval x :=
    hHevalAnalytic.continuousAt.tendsto.eventually
      (eventually_gt_nhds hHpos)
  refine ⟨H, s, hfactor, hHpos, hsAnalytic, ?_, hsStrict, hslope, ?_⟩
  · simp [s]
  · filter_upwards [hHposEventually] with x hx
    have heval := congrArg (fun q : Polynomial ℝ ↦ q.eval x) hfactor
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X] at heval
    rw [heval]
    dsimp only [s]
    rw [mul_pow, Real.sq_sqrt hx.le]

/-! ## Tangent transversality of the two quadratic-gcd allocation branches -/

/-- The two inequivalent allocations of the split roots at two tied critical
points have independent incoming-cubic tangent directions. The `same`
direction moves both selected roots with the same sign, while `mixed` moves
them with opposite signs. Evaluation at `r₀` and `r₁` separates the sum
and difference of their coefficients.

The hypotheses `A(rⱼ) ≠ 0` say that the untied linear cofactor does not
meet either double root; in the application they follow from the
nonzero residual square factors (equivalently, exact multiplicity two). -/
theorem polynomial_twoTiedAllocation_tangent_coefficients_eq_zero
    {A : Polynomial ℝ} {r₀ r₁ c₀ c₁ a b : ℝ}
    (hr : r₀ ≠ r₁)
    (hA₀ : A.eval r₀ ≠ 0) (hA₁ : A.eval r₁ ≠ 0)
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hlin :
      Polynomial.C a *
          (A * (Polynomial.C c₀ * (Polynomial.X - Polynomial.C r₁) +
            Polynomial.C c₁ * (Polynomial.X - Polynomial.C r₀))) +
        Polynomial.C b *
          (A * (Polynomial.C c₀ * (Polynomial.X - Polynomial.C r₁) -
            Polynomial.C c₁ * (Polynomial.X - Polynomial.C r₀))) = 0) :
    a = 0 ∧ b = 0 := by
  have h₀ := congrArg (fun p : Polynomial ℝ ↦ p.eval r₀) hlin
  have h₁ := congrArg (fun p : Polynomial ℝ ↦ p.eval r₁) hlin
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at h₀ h₁
  have hfactor₀ : A.eval r₀ * c₀ * (r₀ - r₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA₀ hc₀) (sub_ne_zero.mpr hr)
  have hfactor₁ : A.eval r₁ * c₁ * (r₁ - r₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA₁ hc₁) (sub_ne_zero.mpr hr.symm)
  have habAdd : a + b = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hfactor₀
    linear_combination h₀
  have habSub : a - b = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hfactor₁
    linear_combination h₁
  constructor <;> linarith

end

end ProofProject
