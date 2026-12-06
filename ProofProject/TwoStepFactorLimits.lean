module

public import ProofProject.TwoStepCoefficientConvergence

@[expose] public section


/-!
# Limiting quadratic factors and the common quartic
-/

namespace ProofProject

noncomputable section

open Filter Topology

variable {ι : Type*} [Fintype ι]

theorem tendsto_nat_of_even_odd {X : Type*} [TopologicalSpace X]
    {f : ℕ → X} {x : X}
    (he : Tendsto (fun n ↦ f (2 * n)) atTop (𝓝 x))
    (ho : Tendsto (fun n ↦ f (2 * n + 1)) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  rw [tendsto_def]
  intro s hs
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp (he.eventually hs)
  obtain ⟨No, hNo⟩ := eventually_atTop.mp (ho.eventually hs)
  refine eventually_atTop.mpr ⟨2 * max Ne No + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
  · subst n
    exact hNe k (by omega)
  · subst n
    exact hNo k (by omega)

def twoStepLimitEval (a b t : ℝ) : ℝ := t ^ 2 + a * t + b

theorem tendsto_twoMonicEval_of_coefficients
    {lam : ι → ℝ} {y : ℕ → ι → ℝ} {a b : ℝ}
    (ha : Tendsto (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y n)))
      atTop (𝓝 a))
    (hb : Tendsto (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y n)))
      atTop (𝓝 b)) (t : ℝ) :
    Tendsto (fun n ↦ twoMonicEval lam (spectralWeight (y n)) t)
      atTop (𝓝 (twoStepLimitEval a b t)) := by
  unfold twoMonicEval twoStepLimitEval
  exact (tendsto_const_nhds.add (ha.mul tendsto_const_nhds)).add hb

theorem twoStepOrbit_twoBlockProduct_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ aEven bEven aOdd bOdd : ℝ,
      (∀ t : ℝ, Tendsto
        (fun k ↦ twoBlockProduct lam (spectralWeight (y k))
          (spectralWeight (y (k + 1))) t)
        atTop
        (𝓝 (twoStepLimitEval aEven bEven t * twoStepLimitEval aOdd bOdd t))) ∧
      Tendsto (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n))))
        atTop (𝓝 aEven) ∧
      Tendsto (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n))))
        atTop (𝓝 bEven) ∧
      Tendsto (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))))
        atTop (𝓝 aOdd) ∧
      Tendsto (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))))
        atTop (𝓝 bOdd) := by
  obtain ⟨aE, bE, aO, bO, haE, hbE, haO, hbO⟩ :=
    twoStepOrbit_coefficients_converge_by_parity hblock
  refine ⟨aE, bE, aO, bO, ?_, haE, hbE, haO, hbO⟩
  intro t
  have hPE : Tendsto
      (fun n ↦ twoMonicEval lam (spectralWeight (y (2 * n))) t)
      atTop (𝓝 (twoStepLimitEval aE bE t)) :=
    tendsto_twoMonicEval_of_coefficients haE hbE t
  have hPO : Tendsto
      (fun n ↦ twoMonicEval lam (spectralWeight (y (2 * n + 1))) t)
      atTop (𝓝 (twoStepLimitEval aO bO t)) :=
    tendsto_twoMonicEval_of_coefficients haO hbO t
  have heven : Tendsto
      (fun n ↦ twoBlockProduct lam (spectralWeight (y (2 * n)))
        (spectralWeight (y (2 * n + 1))) t)
      atTop (𝓝 (twoStepLimitEval aE bE t * twoStepLimitEval aO bO t)) := by
    simpa [twoBlockProduct] using hPE.mul hPO
  have hPEshift : Tendsto
      (fun n ↦ twoMonicEval lam (spectralWeight (y (2 * n + 2))) t)
      atTop (𝓝 (twoStepLimitEval aE bE t)) := by
    convert hPE.comp (tendsto_add_atTop_nat 1) using 1
    ext n
    congr 3
  have hodd : Tendsto
      (fun n ↦ twoBlockProduct lam (spectralWeight (y (2 * n + 1)))
        (spectralWeight (y (2 * n + 2))) t)
      atTop (𝓝 (twoStepLimitEval aE bE t * twoStepLimitEval aO bO t)) := by
    convert hPO.mul hPEshift using 1
    · ext n
      simp [twoBlockProduct, mul_comm]
    · ring
  apply tendsto_nat_of_even_odd heven
  convert hodd using 1 <;> simp [Nat.add_assoc]

end

end ProofProject
