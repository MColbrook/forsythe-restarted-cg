module

public import RestartedCG.ComplexMonodromyBoundsStatement
public import RestartedCG.FiniteComplexSpectralSplit
public import RestartedCG.ShadowingSpectral

@[expose] public section


namespace ForsytheCG

private theorem strictSpectralRadiusOfNorm
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (a : A) (r : ℝ) (hr : 0 < r) (h : ∀ z ∈ spectrum ℂ a, ‖z‖ < r) :
    spectralRadius ℂ a < ENNReal.ofReal r := by
  by_cases hs : (spectrum ℂ a).Nonempty
  · obtain ⟨z, hz, hrad⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hs
    rw [← hrad]
    have hz' := (ENNReal.ofReal_lt_ofReal_iff hr).2 (h z hz)
    change ENNReal.ofReal (↑‖z‖₊ : ℝ) < ENNReal.ofReal r at hz'
    simpa only [ENNReal.ofReal_coe_nnreal] using hz'
  · have hs' : spectrum ℂ a = ∅ := Set.not_nonempty_iff_eq_empty.1 hs
    simp [spectralRadius, quasispectrum_eq_spectrum_union_zero, hs',
      ENNReal.ofReal_pos.2 hr]

theorem complexMonodromyBounds : ComplexMonodromyBounds := by
  intro E _ _ _ _ L α hα hα1
  obtain ⟨ρ, p, q, S, hαρ, hρ1, hStableSpec, hOuterSpec, hInner, hOuter⟩ :=
    finiteComplexSpectralSplitting E (L : Module.End ℂ E) α hα hα1
  have hρ : 0 < ρ := hα.trans_lt hαρ
  let P : E →L[ℂ] E := LinearMap.toContinuousLinearMap (S.stable : E →ₗ[ℂ] E)
  let Q : E →L[ℂ] E := LinearMap.toContinuousLinearMap (S.unstable : E →ₗ[ℂ] E)
  let U : E →L[ℂ] E := LinearMap.toContinuousLinearMap (S.backward : E →ₗ[ℂ] E)
  have hPSq : P * P = P := by
    ext x
    exact DFunLike.congr_fun S.stable_idem x
  have hLcomm : Commute L P := by
    show L * P = P * L
    ext x
    exact DFunLike.congr_fun S.commute_stable.eq x
  have hSrad := strictSpectralRadiusOfNorm (L * P) ρ hρ (by
    intro z hz
    rw [ContinuousLinearMap.spectrum_eq] at hz
    change z ∈ spectrum ℂ ((L : Module.End ℂ E) * S.stable) at hz
    rcases hStableSpec z hz with rfl | hRoot
    · simpa using hρ
    · exact hInner z hRoot)
  have hUrad := strictSpectralRadiusOfNorm U ρ⁻¹ (inv_pos.mpr hρ) (by
    intro z hz
    rw [ContinuousLinearMap.spectrum_eq] at hz
    change z ∈ spectrum ℂ S.backward at hz
    by_cases hz0 : z = 0
    · simpa [hz0] using inv_pos.mpr hρ
    · have hi := hOuter z⁻¹ ((hOuterSpec z hz).resolve_left hz0)
      rw [norm_inv, ← one_div] at hi
      rw [← one_div]
      exact (lt_div_iff₀ hρ).2 (by
        simpa [mul_comm] using (lt_div_iff₀ (norm_pos_iff.mpr hz0)).1 hi))
  let s := spectralRadius ℂ (L * P)
  let t := spectralRadius ℂ U
  have hsfinite : s ≠ ⊤ := ne_of_lt (hSrad.trans_le le_top)
  have htfinite : t ≠ ⊤ := ne_of_lt (hUrad.trans_le le_top)
  have hsreal : s.toReal < ρ := by
    simpa only [ENNReal.toReal_ofReal hρ.le] using
      (ENNReal.toReal_lt_toReal hsfinite ENNReal.ofReal_ne_top).2 hSrad
  have htreal : t.toReal < ρ⁻¹ := by
    simpa only [ENNReal.toReal_ofReal (inv_pos.mpr hρ).le] using
      (ENNReal.toReal_lt_toReal htfinite ENNReal.ofReal_ne_top).2 hUrad
  let m := max (s.toReal / ρ) (t.toReal * ρ)
  have hm0 : 0 ≤ m := (div_nonneg ENNReal.toReal_nonneg hρ.le).trans (le_max_left _ _)
  have hm1 : m < 1 := max_lt ((div_lt_one hρ).2 hsreal) (by
    simpa only [one_div] using (lt_div_iff₀ hρ).1 (by simpa only [one_div] using htreal))
  obtain ⟨θ, hmθ, hθ1⟩ := exists_between hm1
  have hθ : 0 < θ := hm0.trans_lt hmθ
  have hsθ : s < ENNReal.ofReal (ρ * θ) := by
    rw [← ENNReal.ofReal_toReal hsfinite]
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hρ hθ)).2
    rw [mul_comm ρ θ]
    exact (div_lt_iff₀ hρ).1 ((le_max_left _ _).trans_lt hmθ)
  have htθ : t < ENNReal.ofReal (θ / ρ) := by
    rw [← ENNReal.ofReal_toReal htfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hθ hρ)).2
      ((lt_div_iff₀ hρ).2 ((le_max_right _ _).trans_lt hmθ))
  obtain ⟨Cs, hCs, hForward⟩ := RestartedCG.shadowingSpectral (E →L[ℂ] E)
    (L * P) (ρ * θ) (mul_pos hρ hθ) hsθ
  obtain ⟨Cu, hCu, hBackward⟩ := RestartedCG.shadowingSpectral (E →L[ℂ] E)
    U (θ / ρ) (div_pos hθ hρ) htθ
  let C := max (Cs * ‖P‖ / ρ) (Cu * (‖U‖ * ‖Q‖))
  have hC0 : 0 ≤ C :=
    (div_nonneg (mul_nonneg (zero_le_one.trans hCs) (norm_nonneg _)) hρ.le).trans
      (le_max_left _ _)
  have hPPow (n : ℕ) : P ^ (n + 1) = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, hPSq]
  have hProjectedPow (n : ℕ) : (L * P) ^ n * P = L ^ n * P := by
    rw [hLcomm.mul_pow, mul_assoc, ← pow_succ, hPPow]
  refine ⟨P, Q, U, ρ, θ, C, hαρ, hρ1, hθ.le, hθ1, hC0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact DFunLike.congr_fun S.sum_eq_one x
  · intro x
    exact DFunLike.congr_fun S.unstable_idem x
  · intro x
    exact DFunLike.congr_fun S.backward_right x
  · intro x
    exact DFunLike.congr_fun S.backward_range x
  · intro n x
    have hX := DFunLike.congr_fun (hProjectedPow n).symm x
    change (L ^ n) (P x) = ((L * P) ^ n) (P x) at hX
    rw [hX]
    calc
      ‖((L * P) ^ n) (P x)‖ ≤ ‖(L * P) ^ n‖ * (‖P‖ * ‖x‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ Cs * (ρ * θ) ^ n * (‖P‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_right (hForward n) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (Cs * ‖P‖ / ρ) * ρ * (ρ * θ) ^ n * ‖x‖ := by
        field_simp [hρ.ne']
      _ ≤ C * ρ * (ρ * θ) ^ n * ‖x‖ := by
        gcongr
        exact le_max_left _ _
  · intro n x
    rw [pow_succ]
    change ‖(U ^ n) (U (Q x))‖ ≤ _
    have hUQ : ‖U (Q x)‖ ≤ ‖U‖ * (‖Q‖ * ‖x‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    calc
      ‖(U ^ n) (U (Q x))‖ ≤ ‖U ^ n‖ * (‖U‖ * (‖Q‖ * ‖x‖)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hUQ (norm_nonneg _))
      _ ≤ Cu * (θ / ρ) ^ n * (‖U‖ * (‖Q‖ * ‖x‖)) :=
        mul_le_mul_of_nonneg_right (hBackward n) (by positivity)
      _ = (Cu * (‖U‖ * ‖Q‖)) * (θ / ρ) ^ n * ‖x‖ := by ring
      _ ≤ C * (θ / ρ) ^ n * ‖x‖ := by
        gcongr
        exact le_max_right _ _

end ForsytheCG
