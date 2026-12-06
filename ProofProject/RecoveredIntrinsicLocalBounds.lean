module

public import ProofProject.AnalyticPairSquareIntrinsicCoercivity

@[expose] public section


/-!
# Pointwise uniform bounds for a recovered intrinsic source

The estimates are on a whole neighbourhood, not on a preselected convergent
orbit.  This is the form needed for a finite-cover argument over the fixed
family.  The `v*q^2` coefficient is bounded above rather than fixed to one
particular analytic representative.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

set_option maxHeartbeats 4000000

theorem recovered_rawSource_bounds_of_coefficient_bounds
    {d v a q A M F c Amax Mmax Fmax D : ℝ}
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hvOne : v ≤ 1)
    (hD : 0 ≤ D) (hdD : d ≤ D)
    (hA : A ≤ -c) (hAabs : |A| ≤ Amax)
    (hMabs : |M| ≤ Mmax) (hFabs : |F| ≤ Fmax)
    (hAmax : 0 ≤ Amax) (hMmax : 0 ≤ Mmax) (hFmax : 0 ≤ Fmax) :
    (d * a ^ 2 * A + d * v * a * q * M + v * q ^ 2 * F ≤
      -c * (d * a ^ 2) + Mmax * (v * d * |a * q|) + Fmax * (v * q ^ 2)) ∧
    |d * a ^ 2 * A + d * v * a * q * M + v * q ^ 2 * F| ≤
      (Amax + Mmax * (D + 1) + Fmax) * (d * a ^ 2 + v * q ^ 2) := by
  let b := d * a ^ 2
  let t := v * q ^ 2
  let m := v * d * |a * q|
  have hb : 0 ≤ b := mul_nonneg hd (sq_nonneg _)
  have ht : 0 ≤ t := mul_nonneg hv (sq_nonneg _)
  have hm : 0 ≤ m := mul_nonneg (mul_nonneg hv hd) (abs_nonneg _)
  have habsM : |d * v * a * q * M| = m * |M| := by
    dsimp only [m]
    simp only [abs_mul, abs_of_nonneg hd, abs_of_nonneg hv]
    ring
  have hcross : d * v * a * q * M ≤ Mmax * m := by
    calc
      d * v * a * q * M ≤ |d * v * a * q * M| := le_abs_self _
      _ = m * |M| := habsM
      _ ≤ m * Mmax := mul_le_mul_of_nonneg_left hMabs hm
      _ = Mmax * m := mul_comm _ _
  have hlead : b * A ≤ -c * b := by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hA hb
  have hlast : t * F ≤ Fmax * t := by
    calc
      t * F ≤ t * |F| := mul_le_mul_of_nonneg_left (le_abs_self _) ht
      _ ≤ t * Fmax := mul_le_mul_of_nonneg_left hFabs ht
      _ = Fmax * t := mul_comm _ _
  constructor
  · exact add_le_add (add_le_add hlead hcross) hlast
  have hvSq : v ^ 2 ≤ v := by nlinarith
  have hdvSq : d * v ^ 2 * q ^ 2 ≤ D * t := by
    have hfirst : d * v ^ 2 ≤ D * v :=
      mul_le_mul hdD hvSq (sq_nonneg _) hD
    simpa only [t, mul_assoc] using
      mul_le_mul_of_nonneg_right hfirst (sq_nonneg q)
  have hyoung := two_mul_weighted_mixed_le_sq_add_sq
    (epsilon := (1 : ℝ)) (v := v) (d := d) (a := a) (q := q) hd
  have hmCore : m ≤ b + D * t := by
    dsimp only [m, b] at hyoung ⊢
    nlinarith
  have hmTail : m ≤ (D + 1) * (b + t) := by
    have hDt : D * t ≤ D * (b + t) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb) hD
    nlinarith
  have hleadAbs : |b * A| ≤ Amax * (b + t) := by
    rw [abs_mul, abs_of_nonneg hb]
    calc
      b * |A| ≤ b * Amax := mul_le_mul_of_nonneg_left hAabs hb
      _ ≤ (b + t) * Amax :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht) hAmax
      _ = Amax * (b + t) := mul_comm _ _
  have hcrossAbs : |d * v * a * q * M| ≤ Mmax * (D + 1) * (b + t) := by
    rw [habsM]
    calc
      m * |M| ≤ m * Mmax := mul_le_mul_of_nonneg_left hMabs hm
      _ ≤ ((D + 1) * (b + t)) * Mmax :=
        mul_le_mul_of_nonneg_right hmTail hMmax
      _ = Mmax * (D + 1) * (b + t) := by ring
  have hlastAbs : |t * F| ≤ Fmax * (b + t) := by
    rw [abs_mul, abs_of_nonneg ht]
    calc
      t * |F| ≤ t * Fmax := mul_le_mul_of_nonneg_left hFabs ht
      _ ≤ (b + t) * Fmax :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb) hFmax
      _ = Fmax * (b + t) := mul_comm _ _
  change |b * A + d * v * a * q * M + t * F| ≤ _
  calc
    |b * A + d * v * a * q * M + t * F| ≤
        |b * A + d * v * a * q * M| + |t * F| := abs_add_le _ _
    _ ≤ (|b * A| + |d * v * a * q * M|) + |t * F| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (Amax * (b + t) + Mmax * (D + 1) * (b + t)) +
        Fmax * (b + t) := add_le_add (add_le_add hleadAbs hcrossAbs) hlastAbs
    _ = (Amax + Mmax * (D + 1) + Fmax) * (d * a ^ 2 + v * q ^ 2) := by
      dsimp only [b, t]
      ring

theorem exists_eventually_recovered_rawSource_uniform_bounds
    {E : Type*} [TopologicalSpace E] {x₀ : E}
    {A M F d v a q raw : E → ℝ} {D : ℝ}
    (hA : ContinuousAt A x₀) (hAneg : A x₀ < 0)
    (hM : ContinuousAt M x₀) (hF : ContinuousAt F x₀)
    (hD : 0 ≤ D)
    (hraw : ∀ᶠ x in nhds x₀,
      raw x = d x * a x ^ 2 * A x + d x * v x * a x * q x * M x +
        v x * q x ^ 2 * F x) :
    ∃ c Mbound Fbound K : ℝ,
      0 < c ∧ 0 ≤ Mbound ∧ 0 ≤ Fbound ∧ 0 ≤ K ∧
      ∀ᶠ x in nhds x₀,
        0 ≤ d x → d x ≤ D → 0 ≤ v x → v x ≤ 1 →
        (raw x ≤ -c * (d x * a x ^ 2) +
          Mbound * (v x * d x * |a x * q x|) + Fbound * (v x * q x ^ 2)) ∧
        |raw x| ≤ K * (d x * a x ^ 2 + v x * q x ^ 2) := by
  let c := -A x₀ / 2
  let Amax := |A x₀| + 1
  let Mmax := |M x₀| + 1
  let Fmax := |F x₀| + 1
  have hc : 0 < c := by dsimp only [c]; linarith
  have hAmax : 0 ≤ Amax := by dsimp only [Amax]; positivity
  have hMmax : 0 ≤ Mmax := by dsimp only [Mmax]; positivity
  have hFmax : 0 ≤ Fmax := by dsimp only [Fmax]; positivity
  have hupper : ∀ᶠ x in nhds x₀, A x ≤ -c :=
    ((tendsto_order.1 hA.tendsto).2 _ (by dsimp only [c]; linarith)).mono
      fun _ hx ↦ hx.le
  have habsA : ∀ᶠ x in nhds x₀, |A x| ≤ Amax :=
    ((tendsto_order.1 hA.abs.tendsto).2 _ (by dsimp only [Amax]; linarith)).mono
      fun _ hx ↦ hx.le
  have habsM : ∀ᶠ x in nhds x₀, |M x| ≤ Mmax :=
    ((tendsto_order.1 hM.abs.tendsto).2 _ (by dsimp only [Mmax]; linarith)).mono
      fun _ hx ↦ hx.le
  have habsF : ∀ᶠ x in nhds x₀, |F x| ≤ Fmax :=
    ((tendsto_order.1 hF.abs.tendsto).2 _ (by dsimp only [Fmax]; linarith)).mono
      fun _ hx ↦ hx.le
  refine ⟨c, Mmax, Fmax, Amax + Mmax * (D + 1) + Fmax,
    hc, hMmax, hFmax, by positivity, ?_⟩
  filter_upwards [hraw, hupper, habsA, habsM, habsF] with x hx hAx hAa hMa hFa
  intro hd hdD hv hvOne
  rw [hx]
  exact recovered_rawSource_bounds_of_coefficient_bounds hd hv hvOne hD hdD
    hAx hAa hMa hFa hAmax hMmax hFmax

end

end ProofProject
