module

public import ProofProject.TwoStepExternalRates

@[expose] public section


/-!
# Quantitative tails for the limiting restart-two quadratics

The summable coefficient increments admit a sharper pointwise form: on either
parity, the remaining coefficient error is controlled by the remaining energy
defect.  This is the analytic reduction used before treating a neutral
external spectral mode.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

theorem parity_tail_bound_of_step_bound
    {a H : ℕ → ℝ} {C h aInf : ℝ} (p K : ℕ)
    (hC : 0 ≤ C) (hmono : Monotone H)
    (hstep : ∀ k, K ≤ k → |a (k + 2) - a k| ≤ C * (H (k + 1) - H k))
    (hH : Tendsto H atTop (𝓝 h))
    (ha : Tendsto (fun n ↦ a (2 * n + p)) atTop (𝓝 aInf)) :
    ∀ n, K ≤ 2 * n + p →
      |a (2 * n + p) - aInf| ≤ C * (h - H (2 * n + p)) := by
  intro n hn
  let k := 2 * n + p
  have hfinite (m : ℕ) :
      |a (k + 2 * m) - a k| ≤ C * (H (k + 2 * m) - H k) := by
    induction m with
    | zero => simp
    | succ m ih =>
        have hk : K ≤ k + 2 * m := hn.trans (by dsimp [k]; omega)
        have hs := hstep (k + 2 * m) hk
        have hgap : H (k + 2 * m + 1) ≤ H (k + 2 * (m + 1)) := by
          apply hmono
          omega
        calc
          |a (k + 2 * (m + 1)) - a k| =
              |a (k + 2 * m + 2) - a k| := by congr 2 <;> omega
          _ ≤ |a (k + 2 * m + 2) - a (k + 2 * m)| +
                |a (k + 2 * m) - a k| := abs_sub_le _ _ _
          _ ≤ C * (H (k + 2 * m + 1) - H (k + 2 * m)) +
                C * (H (k + 2 * m) - H k) := add_le_add hs ih
          _ ≤ C * (H (k + 2 * (m + 1)) - H k) := by
            nlinarith
  have hindex : StrictMono (fun m : ℕ ↦ k + 2 * m) := by
    intro m q hmq
    dsimp
    omega
  have ha' : Tendsto (fun m ↦ a (k + 2 * m)) atTop (𝓝 aInf) := by
    have ht := ha.comp (tendsto_add_atTop_nat n)
    simpa [Function.comp_def, k, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using ht
  have hleft : Tendsto (fun m ↦ |a (k + 2 * m) - a k|) atTop
      (𝓝 |aInf - a k|) := (ha'.sub tendsto_const_nhds).abs
  have hright : Tendsto
      (fun m ↦ C * (H (k + 2 * m) - H k)) atTop
      (𝓝 (C * (h - H k))) :=
    tendsto_const_nhds.mul ((hH.comp hindex.tendsto_atTop).sub tendsto_const_nhds)
  have hlim := le_of_tendsto_of_tendsto' hleft hright hfinite
  simpa [k, abs_sub_comm] using hlim

theorem twoStepOrbit_eventually_coefficient_tail_bound
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {h aE bE aO bO : ℝ}
    (hH : Tendsto (twoStepOrbitEnergy lam y) atTop (𝓝 h))
    (haE : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n))))
      atTop (𝓝 aE))
    (hbE : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n))))
      atTop (𝓝 bE))
    (haO : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (𝓝 aO))
    (hbO : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (𝓝 bO)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |twoMonicLinearCoeff lam (spectralWeight (y (2 * n))) - aE| ≤
          C * (h - twoStepOrbitEnergy lam y (2 * n)) ∧
      |twoMonicConstantCoeff lam (spectralWeight (y (2 * n))) - bE| ≤
          C * (h - twoStepOrbitEnergy lam y (2 * n)) ∧
      |twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))) - aO| ≤
          C * (h - twoStepOrbitEnergy lam y (2 * n + 1)) ∧
      |twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))) - bO| ≤
          C * (h - twoStepOrbitEnergy lam y (2 * n + 1)) := by
  obtain ⟨C, hC, hlate⟩ :=
    twoStepOrbit_eventually_coefficient_increment_bound hblock
  obtain ⟨K, hK⟩ := eventually_atTop.mp hlate
  let a : ℕ → ℝ := fun k ↦
    twoMonicLinearCoeff lam (spectralWeight (y k))
  let b : ℕ → ℝ := fun k ↦
    twoMonicConstantCoeff lam (spectralWeight (y k))
  let H : ℕ → ℝ := twoStepOrbitEnergy lam y
  have hmono : Monotone H := twoStepOrbit_energy_mono hblock
  have haStep (k : ℕ) (hk : K ≤ k) :
      |a (k + 2) - a k| ≤ C * (H (k + 1) - H k) := (hK k hk).1
  have hbStep (k : ℕ) (hk : K ≤ k) :
      |b (k + 2) - b k| ≤ C * (H (k + 1) - H k) := (hK k hk).2
  have haEven := parity_tail_bound_of_step_bound 0 K hC.le hmono haStep hH haE
  have hbEven := parity_tail_bound_of_step_bound 0 K hC.le hmono hbStep hH hbE
  have haOdd := parity_tail_bound_of_step_bound 1 K hC.le hmono haStep hH haO
  have hbOdd := parity_tail_bound_of_step_bound 1 K hC.le hmono hbStep hH hbO
  refine ⟨C, hC, eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩⟩
  have he : K ≤ 2 * n := hn.trans (by omega)
  have ho : K ≤ 2 * n + 1 := hn.trans (by omega)
  simpa [a, b, H] using
    ⟨haEven n he, hbEven n he, haOdd n ho, hbOdd n ho⟩

theorem twoStepOrbit_eventually_even_quartic_residual_bound
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {h aE bE aO bO : ℝ}
    (hH : Tendsto (twoStepOrbitEnergy lam y) atTop (nhds h))
    (haE : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds aE))
    (hbE : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds bE))
    (haO : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds aO))
    (hbO : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds bO))
    (i : ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |twoBlockProduct lam (spectralWeight (y (2 * n)))
          (spectralWeight (y (2 * n + 1))) (lam i) -
        (twoStepLimitEval aE bE (lam i) * twoStepLimitEval aO bO (lam i) - h +
          twoStepOrbitEnergy lam y (2 * n + 1))| ≤
        C * (h - twoStepOrbitEnergy lam y (2 * n)) := by
  obtain ⟨C₀, hC₀, htail⟩ := twoStepOrbit_eventually_coefficient_tail_bound
    hblock hH haE hbE haO hbO
  obtain ⟨B, hB, hBlate⟩ := twoStepOrbit_eventually_evaluation_bound hblock
  let t := lam i
  let Lₑ := twoStepLimitEval aE bE t
  let Lₒ := twoStepLimitEval aO bO t
  let D := C₀ * (|t| + 1)
  let C := D * (B + |Lₒ|) + 1
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos hC₀ (by linarith [abs_nonneg t])
  have hC : 0 < C := by
    dsimp [C]
    have : 0 ≤ D * (B + |Lₒ|) :=
      mul_nonneg hD.le (add_nonneg hB.le (abs_nonneg _))
    linarith
  have hmono := twoStepOrbit_energy_mono hblock
  have hle (k : ℕ) : twoStepOrbitEnergy lam y k ≤ h := by
    apply ge_of_tendsto hH
    exact eventually_atTop.mpr ⟨k, fun n hn ↦ hmono hn⟩
  obtain ⟨NB, hNB⟩ := eventually_atTop.mp hBlate
  have hBeven : ∀ᶠ n in atTop,
      |twoMonicEval lam (spectralWeight (y (2 * n))) t| ≤ B := by
    refine eventually_atTop.mpr ⟨NB, fun n hn ↦ ?_⟩
    exact (abs_twoMonicEval_le_evaluationBoundFunctional lam (y (2 * n)) i).trans
      (hNB (2 * n) (hn.trans (by omega)))
  refine ⟨C, hC, ?_⟩
  filter_upwards [htail, hBeven] with n hn hEvalBound
  let dₑ := h - twoStepOrbitEnergy lam y (2 * n)
  let dₒ := h - twoStepOrbitEnergy lam y (2 * n + 1)
  have hdₑ : 0 ≤ dₑ := sub_nonneg.mpr (hle (2 * n))
  have hdₒ : 0 ≤ dₒ := sub_nonneg.mpr (hle (2 * n + 1))
  have hdle : dₒ ≤ dₑ := by
    dsimp [dₑ, dₒ]
    linarith [hmono (show 2 * n ≤ 2 * n + 1 by omega)]
  let E := twoMonicEval lam (spectralWeight (y (2 * n))) t
  let O := twoMonicEval lam (spectralWeight (y (2 * n + 1))) t
  have hE : |E - Lₑ| ≤ D * dₑ := by
    have htri :
        |(twoMonicLinearCoeff lam (spectralWeight (y (2 * n))) - aE) * t +
            (twoMonicConstantCoeff lam (spectralWeight (y (2 * n))) - bE)| ≤
          |twoMonicLinearCoeff lam (spectralWeight (y (2 * n))) - aE| * |t| +
            |twoMonicConstantCoeff lam (spectralWeight (y (2 * n))) - bE| := by
      simpa [abs_mul] using abs_add_le
        ((twoMonicLinearCoeff lam (spectralWeight (y (2 * n))) - aE) * t)
        (twoMonicConstantCoeff lam (spectralWeight (y (2 * n))) - bE)
    rw [show E - Lₑ =
        (twoMonicLinearCoeff lam (spectralWeight (y (2 * n))) - aE) * t +
          (twoMonicConstantCoeff lam (spectralWeight (y (2 * n))) - bE) by
      simp [E, Lₑ, twoMonicEval, twoStepLimitEval]; ring]
    calc
      _ ≤ |twoMonicLinearCoeff lam (spectralWeight (y (2 * n))) - aE| * |t| +
          |twoMonicConstantCoeff lam (spectralWeight (y (2 * n))) - bE| := htri
      _ ≤ (C₀ * dₑ) * |t| + C₀ * dₑ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hn.1 (abs_nonneg _)) hn.2.1
      _ = D * dₑ := by dsimp [D]; ring
  have hO : |O - Lₒ| ≤ D * dₒ := by
    have htri :
        |(twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))) - aO) * t +
            (twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))) - bO)| ≤
          |twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))) - aO| * |t| +
            |twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))) - bO| := by
      simpa [abs_mul] using abs_add_le
        ((twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))) - aO) * t)
        (twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))) - bO)
    rw [show O - Lₒ =
        (twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))) - aO) * t +
          (twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))) - bO) by
      simp [O, Lₒ, twoMonicEval, twoStepLimitEval]; ring]
    calc
      _ ≤ |twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))) - aO| * |t| +
          |twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))) - bO| := htri
      _ ≤ (C₀ * dₒ) * |t| + C₀ * dₒ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hn.2.2.1 (abs_nonneg _)) hn.2.2.2
      _ = D * dₒ := by dsimp [D]; ring
  have hO' : |O - Lₒ| ≤ D * dₑ :=
    hO.trans (mul_le_mul_of_nonneg_left hdle hD.le)
  have hprod : |E * O - Lₑ * Lₒ| ≤ D * (B + |Lₒ|) * dₑ := by
    have hid : E * O - Lₑ * Lₒ = E * (O - Lₒ) + Lₒ * (E - Lₑ) := by ring
    rw [hid]
    calc
      _ ≤ |E| * |O - Lₒ| + |Lₒ| * |E - Lₑ| := by
        simpa [abs_mul] using abs_add_le (E * (O - Lₒ)) (Lₒ * (E - Lₑ))
      _ ≤ B * (D * dₑ) + |Lₒ| * (D * dₑ) := by
        exact add_le_add
          (mul_le_mul hEvalBound hO' (abs_nonneg _) hB.le)
          (mul_le_mul_of_nonneg_left hE (abs_nonneg _))
      _ = D * (B + |Lₒ|) * dₑ := by ring
  have henergy : |h - twoStepOrbitEnergy lam y (2 * n + 1)| ≤ dₑ := by
    rw [abs_of_nonneg hdₒ]
    exact hdle
  change |E * O - (Lₑ * Lₒ - h + twoStepOrbitEnergy lam y (2 * n + 1))| ≤
    C * dₑ
  rw [show E * O - (Lₑ * Lₒ - h + twoStepOrbitEnergy lam y (2 * n + 1)) =
      (E * O - Lₑ * Lₒ) + (h - twoStepOrbitEnergy lam y (2 * n + 1)) by ring]
  calc
    _ ≤ |E * O - Lₑ * Lₒ| +
        |h - twoStepOrbitEnergy lam y (2 * n + 1)| := abs_add_le _ _
    _ ≤ D * (B + |Lₒ|) * dₑ + dₑ := add_le_add hprod henergy
    _ = C * dₑ := by dsimp [C]; ring

theorem twoStepOrbit_eventually_even_quartic_residual_bound_all
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {h aE bE aO bO : ℝ}
    (hH : Tendsto (twoStepOrbitEnergy lam y) atTop (nhds h))
    (haE : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds aE))
    (hbE : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds bE))
    (haO : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds aO))
    (hbO : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds bO)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ i : ι,
      |twoBlockProduct lam (spectralWeight (y (2 * n)))
          (spectralWeight (y (2 * n + 1))) (lam i) -
        (twoStepLimitEval aE bE (lam i) * twoStepLimitEval aO bO (lam i) - h +
          twoStepOrbitEnergy lam y (2 * n + 1))| ≤
        C * (h - twoStepOrbitEnergy lam y (2 * n)) := by
  classical
  have hex (i : ι) := twoStepOrbit_eventually_even_quartic_residual_bound
    hblock hH haE hbE haO hbO i
  choose C hC hlate using hex
  let Csum := 1 + ∑ i, C i
  have hsum_nonneg : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
  have hCsum : 0 < Csum := by dsimp [Csum]; linarith
  have hCle (i : ι) : C i ≤ Csum := by
    have hi : C i ≤ ∑ j, C j :=
      Finset.single_le_sum (fun j _ ↦ (hC j).le) (Finset.mem_univ i)
    dsimp [Csum]
    linarith
  refine ⟨Csum, hCsum, ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ i ∈ (Finset.univ : Finset ι),
      |twoBlockProduct lam (spectralWeight (y (2 * n)))
          (spectralWeight (y (2 * n + 1))) (lam i) -
        (twoStepLimitEval aE bE (lam i) * twoStepLimitEval aO bO (lam i) - h +
          twoStepOrbitEnergy lam y (2 * n + 1))| ≤
        Csum * (h - twoStepOrbitEnergy lam y (2 * n)) := by
    apply (Finset.eventually_all Finset.univ).2
    intro i _
    filter_upwards [hlate i] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (hCle i)
      (sub_nonneg.mpr (by
        apply ge_of_tendsto hH
        exact eventually_atTop.mpr ⟨2 * n, fun k hk ↦
          twoStepOrbit_energy_mono hblock hk⟩)))
  filter_upwards [hall] with n hn
  exact fun i ↦ hn i (Finset.mem_univ i)

end

end ProofProject
