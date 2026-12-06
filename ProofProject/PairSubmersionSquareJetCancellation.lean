module

public import ProofProject.PairSubmersionSinglePuncturedJet

@[expose] public section


/-!
# Cancelling a squared amplitude from a pair-submersion zero jet

On the common zero set of two transverse normals, a squared linear
amplitude can be cancelled from both the value and the full first jet.
Away from the amplitude hyperplane this is ordinary scalar cancellation;
the punctured-jet theorem extends the result across that hyperplane.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 5000000

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Cancel `amp²` from a value-and-full-first-jet identity on the common
zero set of a pair submersion. -/
theorem eventually_corner_jet_of_pair_submersion_sq_linear_amplitude
    {normalS normalZ b : E → ℝ} {vS vZ eA : E}
    (amp : E →L[ℝ] ℝ)
    (hnormalS : ContDiffAt ℝ 2 normalS 0)
    (hnormalZ : ContDiffAt ℝ 2 normalZ 0)
    (hnormalS0 : normalS 0 = 0)
    (hnormalZ0 : normalZ 0 = 0)
    (hSS : fderiv ℝ normalS 0 vS = 1)
    (hSZ : fderiv ℝ normalS 0 vZ = 0)
    (hZS : fderiv ℝ normalZ 0 vS = 0)
    (hZZ : fderiv ℝ normalZ 0 vZ = 1)
    (hampvS : amp vS = 0) (hampvZ : amp vZ = 0)
    (hampeA : amp eA = 1)
    (hb : ContDiffAt ℝ 2 b 0)
    (hproduct : ∀ᶠ x in nhds 0,
      normalS x = 0 → normalZ x = 0 →
        amp x ^ 2 * b x = 0 ∧
          fderiv ℝ (fun y ↦ amp y ^ 2 * b y) x = 0) :
    ∀ᶠ x in nhds 0, normalS x = 0 → normalZ x = 0 →
      b x = 0 ∧ fderiv ℝ b x = 0 := by
  have hbAround : ∀ᶠ x in nhds 0, ContDiffAt ℝ 2 b x :=
    hb.eventually (by simp)
  have hpunctured : ∀ᶠ x in nhds 0,
      normalS x = 0 → normalZ x = 0 → amp x ≠ 0 →
        b x = 0 ∧ fderiv ℝ b x = 0 := by
    filter_upwards [hproduct, hbAround] with x hx hbx
    intro hs hz hamp
    obtain ⟨hvalueProduct, hjetProduct⟩ := hx hs hz
    have hb0 : b x = 0 := by
      exact (mul_eq_zero.mp hvalueProduct).resolve_left
        (pow_ne_zero 2 hamp)
    have hprodDeriv :=
      (((amp.hasFDerivAt.pow 2).mul
        (hbx.differentiableAt (by norm_num)).hasFDerivAt).fderiv)
    have hscaled : amp x ^ 2 • fderiv ℝ b x = 0 := by
      change fderiv ℝ ((fun y : E ↦ amp y ^ 2) * b) x = 0 at hjetProduct
      rw [hprodDeriv] at hjetProduct
      simpa [hb0] using hjetProduct
    have hscalar : amp x ^ 2 ≠ 0 := pow_ne_zero 2 hamp
    have hbDeriv0 : fderiv ℝ b x = 0 := by
      exact (smul_eq_zero.mp hscaled).resolve_left hscalar
    exact ⟨hb0, hbDeriv0⟩
  exact eventually_corner_jet_of_pair_submersion_punctured_linear_amplitude
    amp hnormalS hnormalZ hnormalS0 hnormalZ0 hSS hSZ hZS hZZ
      hampvS hampvZ hampeA hb hpunctured

end

end ProofProject
