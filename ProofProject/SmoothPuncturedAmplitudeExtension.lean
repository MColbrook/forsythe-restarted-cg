module

public import ProofProject.SixNodeSignedEndpointMovingNormalColon

@[expose] public section


/-!
# Extension from punctured signed amplitudes

Two continuous scalar germs on the zero-normal sheet agree at its
zero-amplitude corner as soon as they agree locally wherever both signed
amplitudes are nonzero.  The proof uses the single diagonal punctured
sequence `(n+1)⁻¹` in both amplitudes.
-/

namespace ProofProject

noncomputable section

open Filter

/-- Continuous equality extends to the zero-amplitude, zero-normal corner
from the locally punctured zero-normal sheet. -/
theorem eq_at_zeroAmplitude_zeroNormal_of_eventually_eq_punctured
    {f g : SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    (hamplitude₀ : target₀.1 = 0)
    (hnormal₀ : target₀.2.2 = 0)
    (hf : ContinuousAt f target₀)
    (hg : ContinuousAt g target₀)
    (heq : ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      t.1.1 ≠ 0 → t.1.2 ≠ 0 → f t = g t) :
    f target₀ = g target₀ := by
  let s : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let v : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
    ((s n, s n), (target₀.2.1, 0))
  have hs : Tendsto s atTop (nhds 0) := by
    simpa only [s, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hvRaw : Tendsto v atTop
      (nhds (((0, 0), (target₀.2.1, 0)) :
        SixNodeSignedEndpointParameterizedTarget)) := by
    exact (hs.prodMk_nhds hs).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
  have hbase : (((0, 0), (target₀.2.1, 0)) :
      SixNodeSignedEndpointParameterizedTarget) = target₀ := by
    apply Prod.ext
    · exact hamplitude₀.symm
    apply Prod.ext
    · rfl
    exact hnormal₀.symm
  have hv : Tendsto v atTop (nhds target₀) := by
    rwa [hbase] at hvRaw
  have heqAlong : ∀ᶠ n in atTop, f (v n) = g (v n) := by
    have hpull := hv.eventually heq
    filter_upwards [hpull] with n hn
    apply hn
    · rfl
    · dsimp [v, s]
      positivity
    · dsimp [v, s]
      positivity
  have hlimF : Tendsto (fun n ↦ f (v n)) atTop (nhds (f target₀)) :=
    hf.tendsto.comp hv
  have hlimG : Tendsto (fun n ↦ f (v n)) atTop (nhds (g target₀)) := by
    apply (hg.tendsto.comp hv).congr'
    exact heqAlong.mono fun _ h ↦ h.symm
  exact tendsto_nhds_unique hlimF hlimG

end

end ProofProject
