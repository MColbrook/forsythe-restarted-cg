module

public import ProofProject.SixNodeCompletionExceptionalRadialAbsorption

@[expose] public section


/-!
# Scalar endpoint of the adapted exceptional-face transverse estimate

This module treats the summation step in the exceptional-face estimates. Once an
adapted transverse coordinate tends to zero and its forward increment is
bounded above by a nonpositive dissipation plus an absolutely summable
error, its present value is bounded below by the absolute tail of that
error. If that tail is little-oh of the radial defect, the transverse
coordinate is therefore no worse than any fixed negative multiple of the
defect on a sufficiently late tail.

The statement is independent of the six-node chart. Both
exceptional faces use it after the local analytic construction of their
adapted coordinates.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology
open Asymptotics

/-- The absolute tail of a real sequence, indexed from `n`. -/
def absoluteTail (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, |r (n + k)|

/-- Telescoping form of the exceptional-face estimates: a transverse coordinate converging to
zero cannot lie below the negative absolute tail of its additive error.
The nonnegative dissipation is discarded, so this is the sharp interface
needed by the cocycle argument. -/
theorem neg_absoluteTail_le_of_tendsto_zero_of_descent
    {q dissipation error : ℕ → ℝ}
    (hq : Tendsto q atTop (nhds 0))
    (hdissipation : ∀ n, 0 ≤ dissipation n)
    (herror : Summable (fun n ↦ |error n|))
    (hstep : ∀ n,
      q (n + 1) - q n ≤ -dissipation n + error n) :
    ∀ n, -absoluteTail error n ≤ q n := by
  intro n
  have htail : Summable (fun k : ℕ ↦ |error (n + k)|) := by
    exact herror.comp_injective (fun _ _ h ↦ Nat.add_left_cancel h)
  have hfinite (m : ℕ) :
      q (n + m) - q n ≤
        ∑ k ∈ Finset.range m, |error (n + k)| := by
    calc
      q (n + m) - q n =
          ∑ k ∈ Finset.range m,
            (q (n + k + 1) - q (n + k)) := by
        have htel := Finset.sum_range_sub (fun k ↦ q (n + k)) m
        simpa [Nat.add_assoc] using htel.symm
      _ ≤ ∑ k ∈ Finset.range m,
          (-dissipation (n + k) + error (n + k)) := by
        apply Finset.sum_le_sum
        intro k hk
        exact hstep (n + k)
      _ ≤ ∑ k ∈ Finset.range m, |error (n + k)| := by
        apply Finset.sum_le_sum
        intro k hk
        have hd := hdissipation (n + k)
        have he := le_abs_self (error (n + k))
        linarith
  have hleft : Tendsto (fun m ↦ q (n + m) - q n) atTop
      (nhds (-q n)) := by
    have hqShift : Tendsto (fun m ↦ q (n + m)) atTop (nhds 0) := by
      simpa [Function.comp_def, Nat.add_comm] using
        hq.comp (tendsto_add_atTop_nat n)
    simpa using hqShift.sub tendsto_const_nhds
  have hright : Tendsto
      (fun m ↦ ∑ k ∈ Finset.range m, |error (n + k)|) atTop
      (nhds (absoluteTail error n)) := by
    simpa [absoluteTail] using htail.hasSum.tendsto_sum_nat
  have hlimit : -q n ≤ absoluteTail error n :=
    le_of_tendsto_of_tendsto' hleft hright hfinite
  linarith

/-- Little-oh tail control upgrades the preceding exact bound to the fixed
radial lower bound consumed by `eventually_exceptionalCorrectedRawIncrement_ge_neg_error_of_transverse`.
-/
theorem eventually_neg_defect_div_le_of_adapted_descent
    {q dissipation error defect : ℕ → ℝ} {H : ℝ}
    (hH : 0 < H)
    (hq : Tendsto q atTop (nhds 0))
    (hdissipation : ∀ n, 0 ≤ dissipation n)
    (herror : Summable (fun n ↦ |error n|))
    (hstep : ∀ n,
      q (n + 1) - q n ≤ -dissipation n + error n)
    (hdefect : ∀ᶠ n in atTop, 0 ≤ defect n)
    (htailLittleO : absoluteTail error =o[atTop] defect) :
    ∀ᶠ n in atTop, -(defect n / H) ≤ q n := by
  have htailBound := htailLittleO.bound (one_div_pos.mpr hH)
  filter_upwards [hdefect, htailBound] with n hX htail
  have htailNonneg : 0 ≤ absoluteTail error n := by
    exact tsum_nonneg fun k ↦ abs_nonneg _
  have htailAbs : |absoluteTail error n| = absoluteTail error n :=
    abs_of_nonneg htailNonneg
  have hdefectAbs : |defect n| = defect n := abs_of_nonneg hX
  have hqLower := neg_absoluteTail_le_of_tendsto_zero_of_descent
    hq hdissipation herror hstep n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, htailAbs, hdefectAbs] at htail
  have : absoluteTail error n ≤ defect n / H := by
    simpa [div_eq_mul_inv, mul_comm] using htail
  linarith

/-- If a physical transverse scalar differs from an adapted scalar by
`o(defect)`, the half-sized lower bound for the adapted scalar leaves half
of the radial allowance for that comparison error. -/
theorem eventually_neg_defect_div_le_of_adapted_approximation
    {adapted transverse defect : ℕ → ℝ} {H : ℝ}
    (hH : 0 < H)
    (hdefect : ∀ᶠ n in atTop, 0 ≤ defect n)
    (hadapted : ∀ᶠ n in atTop,
      -(defect n / (2 * H)) ≤ adapted n)
    (happrox : (fun n ↦ transverse n - adapted n) =o[atTop] defect) :
    ∀ᶠ n in atTop, -(defect n / H) ≤ transverse n := by
  have hcomparison := happrox.bound (one_div_pos.mpr (by positivity : 0 < 2 * H))
  filter_upwards [hdefect, hadapted, hcomparison] with n hX hq hclose
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hX] at hclose
  have hlower : -(defect n / (2 * H)) ≤ transverse n - adapted n := by
    have := neg_abs_le (transverse n - adapted n)
    have hclose' : |transverse n - adapted n| ≤
        defect n / (2 * H) := by
      calc
        |transverse n - adapted n| ≤
            1 / (2 * H) * defect n := hclose
        _ = defect n / (2 * H) := by
          field_simp [hH.ne']
    linarith
  have hidentity : defect n / H =
      defect n / (2 * H) + defect n / (2 * H) := by
    field_simp [hH.ne']
    ring
  rw [hidentity]
  linarith

/-- Complete scalar form of the exceptional-face estimates: descent of an adapted
coordinate, little-oh control of the error tail, and a little-oh comparison
with the physical transverse scalar imply the exact fixed lower bound used
by radial cocycle absorption. -/
theorem eventually_neg_defect_div_le_of_adapted_descent_and_approximation
    {adapted transverse dissipation error defect : ℕ → ℝ} {H : ℝ}
    (hH : 0 < H)
    (hadaptedZero : Tendsto adapted atTop (nhds 0))
    (hdissipation : ∀ n, 0 ≤ dissipation n)
    (herror : Summable (fun n ↦ |error n|))
    (hstep : ∀ n,
      adapted (n + 1) - adapted n ≤
        -dissipation n + error n)
    (hdefect : ∀ᶠ n in atTop, 0 ≤ defect n)
    (htailLittleO : absoluteTail error =o[atTop] defect)
    (happrox : (fun n ↦ transverse n - adapted n) =o[atTop] defect) :
    ∀ᶠ n in atTop, -(defect n / H) ≤ transverse n := by
  apply eventually_neg_defect_div_le_of_adapted_approximation hH hdefect
  · exact eventually_neg_defect_div_le_of_adapted_descent
      (H := 2 * H) (by positivity) hadaptedZero hdissipation herror hstep
        hdefect htailLittleO
  · exact happrox

/-- Completion-specialized form. Monotonicity of the orbit energy supplies
nonnegativity of the shifted defect, so the local exceptional-face analysis
only has to provide the adapted descent, the summable error, and the two
little-oh statements appearing explicitly in the exceptional-face estimates. -/
theorem eventually_sixNodeCompletion_transverse_ge_neg_energyDefect_of_adapted
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    [Fintype ι] [DecidableEq ι]
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) (N : ℕ)
    (adapted transverse dissipation error : ℕ → ℝ)
    (hadaptedZero : Tendsto adapted atTop (nhds 0))
    (hdissipation : ∀ n, 0 ≤ dissipation n)
    (herror : Summable (fun n ↦ |error n|))
    (hstep : ∀ n,
      adapted (n + 1) - adapted n ≤
        -dissipation n + error n)
    (htailLittleO : absoluteTail error =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect data (N + n)))
    (happrox : (fun n ↦ transverse n - adapted n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect data (N + n))) :
    ∀ᶠ n in atTop,
      -(fiveNodeCompletionEnergyDefect data (N + n) / data.energy) ≤
        transverse n := by
  have hmono : Monotone (threeStepOrbitEnergy lam y) :=
    threeStepOrbit_energy_mono hblock
  have hdefect (n : ℕ) :
      0 ≤ fiveNodeCompletionEnergyDefect data (N + n) := by
    dsimp only [fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ hmono hm⟩
  exact eventually_neg_defect_div_le_of_adapted_descent_and_approximation
    data.energy_pos hadaptedZero hdissipation herror hstep
      (Eventually.of_forall hdefect) htailLittleO happrox

end

end ProofProject
