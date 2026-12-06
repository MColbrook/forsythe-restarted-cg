module

public import ProofProject.SmoothNestedHadamardDivision

@[expose] public section


/-!
# Local cancellation across a squared coordinate

Multiplication by a coordinate square can be cancelled from a continuous
germ.  Away from the zero slice this is algebraic; on the zero slice it
follows by continuity from the punctured sequence `(n + 1)⁻¹`.

This is the small topological ingredient needed to transfer support-face
vanishing and signed-amplitude evenness from a collision quotient to the
regular coefficient produced by nested Hadamard division.
-/

namespace ProofProject

noncomputable section

open Filter Set

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A locally continuous germ annihilated by the square of the last
coordinate is itself the zero germ.  `ContDiffAt 0`, unlike bare
`ContinuousAt`, supplies continuity throughout a sufficiently small
neighborhood, which is what is needed on the zero slice. -/
theorem eventually_eq_zero_of_contDiffAt_zero_of_sq_mul_eq_zero
    {g : P × ℝ → ℝ} {p₀ : P}
    (hg : ContDiffAt ℝ 0 g (p₀, 0))
    (hzero : ∀ᶠ p in nhds (p₀, 0), p.2 ^ 2 * g p = 0) :
    ∀ᶠ p in nhds (p₀, 0), g p = 0 := by
  rcases mem_nhds_iff.mp hzero with ⟨U, hUSub, hUOpen, hbaseU⟩
  have hUNhds : U ∈ nhds (p₀, 0) := hUOpen.mem_nhds hbaseU
  have hgEventually : ∀ᶠ p in nhds (p₀, 0), ContinuousAt g p :=
    (hg.eventually (by simp)).mono fun _ hp ↦ hp.continuousAt
  filter_upwards [hUNhds, hgEventually] with p hpU hgp
  by_cases hs : p.2 = 0
  · let t : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
    let v : ℕ → P × ℝ := fun n ↦ (p.1, t n)
    have ht : Tendsto t atTop (nhds 0) := by
      simpa only [t, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hv : Tendsto v atTop (nhds p) := by
      have hprod : Tendsto v atTop (nhds (p.1, 0)) := by
        exact tendsto_const_nhds.prodMk_nhds ht
      have hpEq : (p.1, (0 : ℝ)) = p := by
        ext <;> simp [hs]
      rwa [hpEq] at hprod
    have hzeroAlong : ∀ᶠ n in atTop, g (v n) = 0 := by
      have hvMem : ∀ᶠ n in atTop, v n ∈ U :=
        hv.eventually (hUOpen.mem_nhds hpU)
      filter_upwards [hvMem] with n hn
      have htn : t n ≠ 0 := by
        dsimp [t]
        positivity
      exact (mul_eq_zero.mp (hUSub hn)).resolve_left (pow_ne_zero 2 htn)
    have hlim : Tendsto (fun n ↦ g (v n)) atTop (nhds (g p)) :=
      hgp.tendsto.comp hv
    have hlimZero : Tendsto (fun n ↦ g (v n)) atTop (nhds 0) := by
      apply tendsto_const_nhds.congr'
      exact hzeroAlong.mono fun n hn ↦ hn.symm
    exact tendsto_nhds_unique hlim hlimZero
  · exact (mul_eq_zero.mp (hUSub hpU)).resolve_left (pow_ne_zero 2 hs)

/-- `ContDiffAt` is a convenient sufficient regularity hypothesis for local
square cancellation. -/
theorem eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
    {g : P × ℝ → ℝ} {p₀ : P} {n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g (p₀, 0))
    (hzero : ∀ᶠ p in nhds (p₀, 0), p.2 ^ 2 * g p = 0) :
    ∀ᶠ p in nhds (p₀, 0), g p = 0 :=
  eventually_eq_zero_of_contDiffAt_zero_of_sq_mul_eq_zero
    (hg.of_le (by simp)) hzero

/-- First-coordinate form of local square cancellation. -/
theorem eventually_eq_zero_of_contDiffAt_of_fst_sq_mul_eq_zero
    {g : ℝ × P → ℝ} {p₀ : P} {n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g (0, p₀))
    (hzero : ∀ᶠ p in nhds (0, p₀), p.1 ^ 2 * g p = 0) :
    ∀ᶠ p in nhds (0, p₀), g p = 0 := by
  let swap : P × ℝ → ℝ × P := fun p ↦ (p.2, p.1)
  let swapBack : ℝ × P → P × ℝ := fun p ↦ (p.2, p.1)
  let g' : P × ℝ → ℝ := fun p ↦ g (swap p)
  have hswap : ContDiff ℝ n swap := by
    dsimp [swap]
    fun_prop
  have hswapBack : Continuous swapBack := by
    dsimp [swapBack]
    fun_prop
  have hswapBase : swap (p₀, 0) = (0, p₀) := by
    rfl
  have hg' : ContDiffAt ℝ n g' (p₀, 0) := by
    have houter : ContDiffAt ℝ n g (swap (p₀, 0)) := by
      rw [hswapBase]
      exact hg
    exact houter.comp (p₀, 0) hswap.contDiffAt
  have hswapT : Tendsto swap (nhds (p₀, 0)) (nhds (0, p₀)) := by
    rw [← hswapBase]
    exact hswap.continuous.continuousAt.tendsto
  have hzero' : ∀ᶠ p in nhds (p₀, 0), p.2 ^ 2 * g' p = 0 := by
    simpa [g', swap] using hswapT.eventually hzero
  have hg'Zero :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero hg' hzero'
  have hswapBackBase : swapBack (0, p₀) = (p₀, 0) := by
    rfl
  have hbackT : Tendsto swapBack (nhds (0, p₀)) (nhds (p₀, 0)) := by
    rw [← hswapBackBase]
    exact hswapBack.continuousAt.tendsto
  have hpull := hbackT.eventually hg'Zero
  filter_upwards [hpull] with p hp
  simpa [g', swap, swapBack] using hp

end

end ProofProject
