module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section


/-!
# Continuous extension across one punctured linear amplitude

This helper records the elementary density argument used on a
fixed allocation line. A locally continuous map which vanishes whenever a
nontrivial linear amplitude is nonzero also vanishes across the amplitude
hyperplane.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

/-- Extend a locally continuous zero identity across the kernel of a
surjective scalar linear functional. -/
theorem eventually_eq_zero_of_eventually_eq_zero_of_linear_punctured
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (amp : E →L[ℝ] ℝ) (e : E)
    (he : amp e = 1)
    (hf : ∀ᶠ x in nhds (0 : E), ContinuousAt f x)
    (hpunctured : ∀ᶠ x in nhds (0 : E), amp x ≠ 0 → f x = 0) :
    ∀ᶠ x in nhds (0 : E), f x = 0 := by
  have hall : ∀ᶠ x in nhds (0 : E),
      ContinuousAt f x ∧ (amp x ≠ 0 → f x = 0) :=
    hf.and hpunctured
  rcases mem_nhds_iff.1 hall with ⟨U, hUsub, hUopen, hzeroU⟩
  have hzero : ∀ x ∈ U, f x = 0 := by
    intro x hx
    by_cases hax : amp x ≠ 0
    · exact (hUsub hx).2 hax
    · have hampx : amp x = 0 := not_ne_iff.mp hax
      let s : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
      let v : ℕ → E := fun n ↦ x + s n • e
      have hs : Tendsto s atTop (nhds 0) := by
        simpa only [s, one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hcurve : ContinuousAt (fun t : ℝ ↦ x + t • e) 0 := by
        fun_prop
      have hv : Tendsto v atTop (nhds x) := by
        have ht := hcurve.tendsto.comp hs
        change Tendsto ((fun t : ℝ ↦ x + t • e) ∘ s) atTop (nhds x)
        convert ht using 1 <;> simp
      have hvU : ∀ᶠ n in atTop, v n ∈ U :=
        hv.eventually (hUopen.mem_nhds hx)
      have hvAmp (n : ℕ) : amp (v n) = s n := by
        simp only [v, map_add, map_smul, hampx, he, smul_eq_mul,
          zero_add, mul_one]
      have hvAmpNe (n : ℕ) : amp (v n) ≠ 0 := by
        rw [hvAmp]
        dsimp only [s]
        positivity
      have hvZero : ∀ᶠ n in atTop, f (v n) = 0 := by
        filter_upwards [hvU] with n hn
        exact (hUsub hn).2 (hvAmpNe n)
      have hlim : Tendsto (fun n ↦ f (v n)) atTop (nhds (f x)) :=
        (hUsub hx).1.tendsto.comp hv
      have hlimZero : Tendsto (fun n ↦ f (v n)) atTop (nhds 0) := by
        apply tendsto_const_nhds.congr'
        exact hvZero.mono fun _ hn ↦ hn.symm
      exact tendsto_nhds_unique hlim hlimZero
  exact mem_of_superset (hUopen.mem_nhds hzeroU) hzero

/-- Extend a locally continuous zero identity across the union of the two
coordinate hyperplanes of a surjective pair of scalar linear functionals. -/
theorem eventually_eq_zero_of_eventually_eq_zero_of_two_linear_punctured
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (amp₀ amp₁ : E →L[ℝ] ℝ) (e₀ e₁ : E)
    (h₀₀ : amp₀ e₀ = 1) (h₀₁ : amp₁ e₀ = 0)
    (h₁₀ : amp₀ e₁ = 0) (h₁₁ : amp₁ e₁ = 1)
    (hf : ∀ᶠ x in nhds (0 : E), ContinuousAt f x)
    (hpunctured : ∀ᶠ x in nhds (0 : E),
      amp₀ x ≠ 0 → amp₁ x ≠ 0 → f x = 0) :
    ∀ᶠ x in nhds (0 : E), f x = 0 := by
  have hall : ∀ᶠ x in nhds (0 : E),
      ContinuousAt f x ∧ (amp₀ x ≠ 0 → amp₁ x ≠ 0 → f x = 0) :=
    hf.and hpunctured
  rcases mem_nhds_iff.1 hall with ⟨U, hUsub, hUopen, hzeroU⟩
  have hzero : ∀ x ∈ U, f x = 0 := by
    intro x hx
    by_cases hax₀ : amp₀ x ≠ 0
    · by_cases hax₁ : amp₁ x ≠ 0
      · exact (hUsub hx).2 hax₀ hax₁
      · have hampx₁ : amp₁ x = 0 := not_ne_iff.mp hax₁
        let s : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
        let v : ℕ → E := fun n ↦ x + s n • e₀ + s n • e₁
        have hs : Tendsto s atTop (nhds 0) := by
          simpa only [s, one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hcurve : ContinuousAt
            (fun t : ℝ ↦ x + t • e₀ + t • e₁) 0 := by fun_prop
        have hv : Tendsto v atTop (nhds x) := by
          have ht := hcurve.tendsto.comp hs
          change Tendsto
            ((fun t : ℝ ↦ x + t • e₀ + t • e₁) ∘ s) atTop (nhds x)
          convert ht using 1 <;> simp
        have hvU : ∀ᶠ n in atTop, v n ∈ U :=
          hv.eventually (hUopen.mem_nhds hx)
        have hvAmp₀ : Tendsto (fun n ↦ amp₀ (v n)) atTop
            (nhds (amp₀ x)) := amp₀.continuous.continuousAt.tendsto.comp hv
        have hvAmp₀Ne : ∀ᶠ n in atTop, amp₀ (v n) ≠ 0 :=
          hvAmp₀.eventually (eventually_ne_nhds hax₀)
        have hvAmp₁Ne (n : ℕ) : amp₁ (v n) ≠ 0 := by
          simp only [v, map_add, map_smul, h₀₁, h₁₁, hampx₁,
            smul_eq_mul, zero_add, mul_zero, add_zero, mul_one]
          dsimp only [s]
          positivity
        have hvZero : ∀ᶠ n in atTop, f (v n) = 0 := by
          filter_upwards [hvU, hvAmp₀Ne] with n hnU hn₀
          exact (hUsub hnU).2 hn₀ (hvAmp₁Ne n)
        have hlim : Tendsto (fun n ↦ f (v n)) atTop (nhds (f x)) :=
          (hUsub hx).1.tendsto.comp hv
        have hlimZero : Tendsto (fun n ↦ f (v n)) atTop (nhds 0) := by
          apply tendsto_const_nhds.congr'
          exact hvZero.mono fun _ hn ↦ hn.symm
        exact tendsto_nhds_unique hlim hlimZero
    · have hampx₀ : amp₀ x = 0 := not_ne_iff.mp hax₀
      let s : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
      let v : ℕ → E := fun n ↦ x + s n • e₀ + s n • e₁
      have hs : Tendsto s atTop (nhds 0) := by
        simpa only [s, one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hcurve : ContinuousAt
          (fun t : ℝ ↦ x + t • e₀ + t • e₁) 0 := by fun_prop
      have hv : Tendsto v atTop (nhds x) := by
        have ht := hcurve.tendsto.comp hs
        change Tendsto
          ((fun t : ℝ ↦ x + t • e₀ + t • e₁) ∘ s) atTop (nhds x)
        convert ht using 1 <;> simp
      have hvU : ∀ᶠ n in atTop, v n ∈ U :=
        hv.eventually (hUopen.mem_nhds hx)
      have hvAmp₀Ne (n : ℕ) : amp₀ (v n) ≠ 0 := by
        simp only [v, map_add, map_smul, h₀₀, h₁₀, hampx₀,
          smul_eq_mul, zero_add, mul_one, mul_zero, add_zero]
        dsimp only [s]
        positivity
      have hvAmp₁Ne : ∀ᶠ n in atTop, amp₁ (v n) ≠ 0 := by
        by_cases hax₁ : amp₁ x ≠ 0
        · have ht : Tendsto (fun n ↦ amp₁ (v n)) atTop
              (nhds (amp₁ x)) := amp₁.continuous.continuousAt.tendsto.comp hv
          exact ht.eventually (eventually_ne_nhds hax₁)
        · have hampx₁ : amp₁ x = 0 := not_ne_iff.mp hax₁
          filter_upwards [] with n
          simp only [v, map_add, map_smul, h₀₁, h₁₁, hampx₁,
            smul_eq_mul, zero_add, mul_zero, add_zero, mul_one]
          dsimp only [s]
          positivity
      have hvZero : ∀ᶠ n in atTop, f (v n) = 0 := by
        filter_upwards [hvU, hvAmp₁Ne] with n hnU hn₁
        exact (hUsub hnU).2 (hvAmp₀Ne n) hn₁
      have hlim : Tendsto (fun n ↦ f (v n)) atTop (nhds (f x)) :=
        (hUsub hx).1.tendsto.comp hv
      have hlimZero : Tendsto (fun n ↦ f (v n)) atTop (nhds 0) := by
        apply tendsto_const_nhds.congr'
        exact hvZero.mono fun _ hn ↦ hn.symm
      exact tendsto_nhds_unique hlim hlimZero
  exact mem_of_superset (hUopen.mem_nhds hzeroU) hzero

end

end ProofProject
