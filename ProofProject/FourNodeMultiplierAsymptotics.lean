module

public import ProofProject.RetractedCoefficientLimits

@[expose] public section


/-!
# Uniform asymptotics of the four-node transport multiplier

The multiplier tends to one for a much simpler reason than positivity of the
full return cocycle: its numerator and denominator use nearby parameters, and
the limiting complementary quadratic is uniformly nonzero on the compact
parameter interval.  This module isolates that argument.
-/

namespace ProofProject

noncomputable section

open scoped Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fourNodeLimitTransportFactor_sub
    (lam : ι → ℝ) (S : Finset ι) (a b p₁ p₀ : ℝ) :
    fourNodeLimitTransportFactor lam S a p₁ p₀ -
        fourNodeLimitTransportFactor lam S b p₁ p₀ =
      (a - b) * ((fourNodeNodal lam S).coeff 3 - p₁ + a + b) := by
  unfold fourNodeLimitTransportFactor
  ring

theorem exists_abs_bound_on_compact_real
    {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |x| ≤ B := by
  obtain ⟨x, hx, hmax⟩ :=
    hK.exists_isMaxOn hKne continuous_abs.continuousOn
  exact ⟨|x|, abs_nonneg x, fun y hy ↦ hmax hy⟩

theorem exists_pos_le_abs_fourNodeLimitTransportFactor_on_compact
    {lam : ι → ℝ} {S : Finset ι} {K : Set ℝ} {p₁ p₀ : ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hne : ∀ x ∈ K,
      fourNodeLimitTransportFactor lam S x p₁ p₀ ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K,
      d ≤ |fourNodeLimitTransportFactor lam S x p₁ p₀| := by
  have hcont : Continuous
      (fun x ↦ |fourNodeLimitTransportFactor lam S x p₁ p₀|) := by
    unfold fourNodeLimitTransportFactor
    fun_prop
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
  refine ⟨|fourNodeLimitTransportFactor lam S x p₁ p₀|,
    abs_pos.mpr (hne x hx), fun y hy ↦ hmin hy⟩

theorem eventually_abs_fourNodeLimitTransportFactor_ge
    {lam : ι → ℝ} {S : Finset ι} {K : Set ℝ}
    {b p₁ p₀ : ℕ → ℝ} {p₁Star p₀Star : ℝ}
    (hK : IsCompact K) (hb : ∀ n, b n ∈ K)
    (hp₁ : Tendsto p₁ atTop (nhds p₁Star))
    (hp₀ : Tendsto p₀ atTop (nhds p₀Star))
    (hne : ∀ x ∈ K,
      fourNodeLimitTransportFactor lam S x p₁Star p₀Star ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      d ≤ |fourNodeLimitTransportFactor lam S (b n) (p₁ n) (p₀ n)| := by
  have hKne : K.Nonempty := ⟨b 0, hb 0⟩
  obtain ⟨d, hd, hdK⟩ :=
    exists_pos_le_abs_fourNodeLimitTransportFactor_on_compact hK hKne hne
  refine ⟨d / 2, half_pos hd, ?_⟩
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop,
      ¬ d / 2 ≤
        |fourNodeLimitTransportFactor lam S (b n) (p₁ n) (p₀ n)| :=
    not_eventually.mp hnot
  have hfreq' := hfreq.and_eventually (Eventually.of_forall hb)
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq'
  obtain ⟨x, hx, ψ, hψ, hxlim⟩ := hK.tendsto_subseq
    (x := fun n ↦ b (φ n)) (fun n ↦ (hbad n).2)
  have hindex : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hp₁' : Tendsto (fun n ↦ p₁ ((φ ∘ ψ) n)) atTop (nhds p₁Star) :=
    hp₁.comp hindex.tendsto_atTop
  have hp₀' : Tendsto (fun n ↦ p₀ ((φ ∘ ψ) n)) atTop (nhds p₀Star) :=
    hp₀.comp hindex.tendsto_atTop
  have hb' : Tendsto (fun n ↦ b ((φ ∘ ψ) n)) atTop (nhds x) := by
    simpa [Function.comp_def] using hxlim
  have hL : Tendsto
      (fun n ↦ fourNodeLimitTransportFactor lam S
        (b ((φ ∘ ψ) n)) (p₁ ((φ ∘ ψ) n)) (p₀ ((φ ∘ ψ) n)))
      atTop
      (nhds (fourNodeLimitTransportFactor lam S x p₁Star p₀Star)) := by
    dsimp [fourNodeLimitTransportFactor]
    exact (((((hp₁'.pow 2).sub hp₀').sub
      (((tendsto_const_nhds : Tendsto
          (fun _ : ℕ ↦ (fourNodeNodal lam S).coeff 3) atTop
          (nhds ((fourNodeNodal lam S).coeff 3))).add hb').mul hp₁')).add
        (tendsto_const_nhds : Tendsto
          (fun _ : ℕ ↦ (fourNodeNodal lam S).coeff 2) atTop
          (nhds ((fourNodeNodal lam S).coeff 2)))).add
      ((tendsto_const_nhds : Tendsto
          (fun _ : ℕ ↦ (fourNodeNodal lam S).coeff 3) atTop
          (nhds ((fourNodeNodal lam S).coeff 3))).mul hb')).add (hb'.pow 2)
  have hle :
      |fourNodeLimitTransportFactor lam S x p₁Star p₀Star| ≤ d / 2 := by
    apply le_of_tendsto hL.abs
    exact Eventually.of_forall fun n ↦
      (lt_of_not_ge (hbad (ψ n)).1).le
  linarith [hdK x hx]

theorem fourNode_transport_ratio_tendsto_one
    {lam : ι → ℝ} {S : Finset ι} {K : Set ℝ}
    {a b p₁ p₀ : ℕ → ℝ} {p₁Star p₀Star : ℝ}
    (hK : IsCompact K)
    (ha : ∀ n, a n ∈ K) (hb : ∀ n, b n ∈ K)
    (hp₁ : Tendsto p₁ atTop (nhds p₁Star))
    (hp₀ : Tendsto p₀ atTop (nhds p₀Star))
    (hne : ∀ x ∈ K,
      fourNodeLimitTransportFactor lam S x p₁Star p₀Star ≠ 0)
    (hab : Tendsto (fun n ↦ a n - b n) atTop (nhds 0)) :
    Tendsto
      (fun n ↦
        fourNodeLimitTransportFactor lam S (a n) (p₁ n) (p₀ n) /
          fourNodeLimitTransportFactor lam S (b n) (p₁ n) (p₀ n))
      atTop (nhds 1) := by
  have hKne : K.Nonempty := ⟨a 0, ha 0⟩
  obtain ⟨B, hB, hBK⟩ := exists_abs_bound_on_compact_real hK hKne
  obtain ⟨d, hd, hden⟩ :=
    eventually_abs_fourNodeLimitTransportFactor_ge hK hb hp₁ hp₀ hne
  have hp₁Bound : ∀ᶠ n in atTop, |p₁ n| < |p₁Star| + 1 :=
    hp₁.abs.eventually (eventually_lt_nhds (by linarith [abs_nonneg p₁Star]))
  let Q : ℝ := |(fourNodeNodal lam S).coeff 3| + (|p₁Star| + 1) + 2 * B
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    positivity
  have hfactorBound : ∀ᶠ n in atTop,
      |(fourNodeNodal lam S).coeff 3 - p₁ n + a n + b n| ≤ Q := by
    filter_upwards [hp₁Bound] with n hp
    have haB := hBK (a n) (ha n)
    have hbB := hBK (b n) (hb n)
    calc
      |(fourNodeNodal lam S).coeff 3 - p₁ n + a n + b n| ≤
          |(fourNodeNodal lam S).coeff 3| + |p₁ n| + |a n| + |b n| := by
        calc
          |(fourNodeNodal lam S).coeff 3 - p₁ n + a n + b n| ≤
              |(fourNodeNodal lam S).coeff 3 - p₁ n + a n| + |b n| :=
            abs_add_le _ _
          _ ≤ |(fourNodeNodal lam S).coeff 3 - p₁ n| + |a n| + |b n| := by
            linarith [abs_add_le
              ((fourNodeNodal lam S).coeff 3 - p₁ n) (a n)]
          _ ≤ |(fourNodeNodal lam S).coeff 3| + |p₁ n| + |a n| + |b n| := by
            linarith [abs_sub ((fourNodeNodal lam S).coeff 3) (p₁ n)]
      _ ≤ Q := by dsimp [Q]; linarith
  have hdiffAbs : Tendsto
      (fun n ↦ |fourNodeLimitTransportFactor lam S (a n) (p₁ n) (p₀ n) -
        fourNodeLimitTransportFactor lam S (b n) (p₁ n) (p₀ n)|)
      atTop (nhds 0) := by
    have hupper : Tendsto (fun n ↦ Q * |a n - b n|) atTop (nhds 0) := by
      have habs := hab.abs
      have hc : Tendsto (fun _ : ℕ ↦ Q) atTop (nhds Q) := tendsto_const_nhds
      simpa using hc.mul habs
    apply squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg _) ?_ hupper
    filter_upwards [hfactorBound] with n hn
    rw [fourNodeLimitTransportFactor_sub, abs_mul]
    simpa [mul_comm] using
      (mul_le_mul_of_nonneg_left hn (abs_nonneg (a n - b n)))
  have hratioAbs : Tendsto
      (fun n ↦ |fourNodeLimitTransportFactor lam S (a n) (p₁ n) (p₀ n) /
          fourNodeLimitTransportFactor lam S (b n) (p₁ n) (p₀ n) - 1|)
      atTop (nhds 0) := by
    have hupper : Tendsto
        (fun n ↦
          |fourNodeLimitTransportFactor lam S (a n) (p₁ n) (p₀ n) -
            fourNodeLimitTransportFactor lam S (b n) (p₁ n) (p₀ n)| / d)
        atTop (nhds 0) := by
      simpa using hdiffAbs.div_const d
    apply squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg _) ?_ hupper
    filter_upwards [hden] with n hdn
    have hdenne : fourNodeLimitTransportFactor lam S (b n) (p₁ n) (p₀ n) ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hdn
      linarith
    rw [div_sub_one hdenne, abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hd hdn
  apply tendsto_sub_nhds_zero_iff.mp
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr hratioAbs

end

end ProofProject
