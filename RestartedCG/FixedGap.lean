module

public import RestartedCG.ExtremeRoots
public import RestartedCG.RootLimit
public import RestartedCG.FixedGapStatement

@[expose] public section


open Filter
open scoped BigOperators Topology

namespace ForsytheCG

theorem rightGapExtremeRoot_of_rayleigh : FixedGapExtremeRoot := by
  intro X μ a u left α C hgap hinside hμ hmean hden hR hu hC hub hlimit
  let d : ℕ → ℝ := fun n ↦ α - a n
  have hd (n : ℕ) : 0 < d n := sub_pos.mpr (hinside n).2
  have hbound : BddAbove (Set.range d) := by
    refine ⟨α - left, ?_⟩
    rintro x ⟨n, rfl⟩
    exact sub_le_sub_left (hinside n).1.le α
  have hratio (n : ℕ) : d (n + 2) / d (n + 1) ≤ d (n + 1) / d n := by
    apply extremeRootRayleighStep X (μ n) (a n) (a (n + 1)) (a (n + 2)) α
      (hinside n).2 (hinside (n + 1)).2
    · intro x hx
      rcases hgap x hx with hleft | hright
      · exact ne_of_gt (hleft.trans_lt (hinside _).1)
      · exact ne_of_lt ((hinside _).2.trans_le hright)
    · exact hμ n
    · intro x hx
      rcases hgap x hx with hleft | hright
      · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hleft.trans (hinside n).1.le))
          (sub_nonpos.mpr (hleft.trans (hinside (n + 1)).1.le))
      · exact div_nonneg (sub_nonneg.mpr ((hinside n).2.le.trans hright))
          (sub_nonneg.mpr ((hinside (n + 1)).2.le.trans hright))
    · intro x hx
      rcases hgap x hx with hleft | hright
      · have hxα := hleft.trans ((hinside n).1.trans (hinside n).2).le
        exact div_nonneg_of_nonpos (sub_nonpos.mpr hxα)
          (sub_nonpos.mpr (hleft.trans (hinside (n + 1)).1.le))
      · exact div_nonneg (sub_nonneg.mpr hright)
          (sub_nonneg.mpr ((hinside (n + 1)).2.le.trans hright))
    · exact hmean n
    · exact hden n
    · exact hR n
  have hstep (ρ : ℝ) (hρ : ρ < 1) : ∀ᶠ n in atTop, ρ * u n ≤ u (n + 1) := by
    filter_upwards [hlimit.eventually_const_lt hρ] with n hn
    exact ((lt_div_iff₀ (hu n)).mp hn).le
  obtain ⟨hmono, l, hl, ht⟩ := extremeRootDistanceLimit d u C hd hbound hu hC hub hratio hstep
  refine ⟨fun i j hij ↦ ?_, α - l, by linarith, ?_⟩
  · have h := hmono hij
    change α - a i ≤ α - a j at h
    linarith
  · simpa only [d, sub_sub_cancel] using (tendsto_const_nhds (x := α) (f := (atTop : Filter ℕ))).sub ht

end ForsytheCG
