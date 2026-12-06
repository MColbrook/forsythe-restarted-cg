module

public import ProofProject.RestartFourRootBranches

@[expose] public section


/-!
# Monotone inverse collars for the restart-four root branches

This file separates the real-analysis argument from the finite numerical
checks.  Endpoint bracketing and a derivative sign on one closed collar give
unique existence in its interior; the analytic inverse lemma then supplies
the branch regularity required by the specified certificate.
-/

namespace ProofProject

noncomputable section

open Set

structure IncreasingInverseCollarData
    (phi phi' : ℝ → ℝ) (lo hi qlo qhi : ℝ) : Prop where
  lo_lt_hi : lo < hi
  map_lo_lt : phi lo < qlo
  map_hi_gt : qhi < phi hi
  hasDerivAt : ∀ x ∈ Icc lo hi, HasDerivAt phi (phi' x) x
  deriv_pos : ∀ x ∈ Icc lo hi, 0 < phi' x
  analyticAt : ∀ x ∈ Ioo lo hi, AnalyticAt ℝ phi x

structure DecreasingInverseCollarData
    (phi phi' : ℝ → ℝ) (lo hi qlo qhi : ℝ) : Prop where
  lo_lt_hi : lo < hi
  map_lo_gt : qhi < phi lo
  map_hi_lt : phi hi < qlo
  hasDerivAt : ∀ x ∈ Icc lo hi, HasDerivAt phi (phi' x) x
  deriv_neg : ∀ x ∈ Icc lo hi, phi' x < 0
  analyticAt : ∀ x ∈ Ioo lo hi, AnalyticAt ℝ phi x

namespace IncreasingInverseCollarData

theorem continuousOn
    {phi phi' : ℝ → ℝ} {lo hi qlo qhi : ℝ}
    (h : IncreasingInverseCollarData phi phi' lo hi qlo qhi) :
    ContinuousOn phi (Icc lo hi) := by
  intro x hx
  exact (h.hasDerivAt x hx).continuousAt.continuousWithinAt

theorem strictMonoOn
    {phi phi' : ℝ → ℝ} {lo hi qlo qhi : ℝ}
    (h : IncreasingInverseCollarData phi phi' lo hi qlo qhi) :
    StrictMonoOn phi (Icc lo hi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc lo hi) h.continuousOn
  intro x hx
  have hx' : x ∈ Icc lo hi := interior_subset hx
  rw [(h.hasDerivAt x hx').deriv]
  exact h.deriv_pos x hx'

theorem existsUnique_preimage
    {phi phi' : ℝ → ℝ} {lo hi qlo qhi q : ℝ}
    (h : IncreasingInverseCollarData phi phi' lo hi qlo qhi)
    (hq : q ∈ Icc qlo qhi) :
    ∃! x, x ∈ Ioo lo hi ∧ phi x = q := by
  have hqlo : phi lo < q := h.map_lo_lt.trans_le hq.1
  have hqhi : q < phi hi := hq.2.trans_lt h.map_hi_gt
  obtain ⟨x, hx, hfx⟩ :=
    intermediate_value_Icc h.lo_lt_hi.le h.continuousOn
      ⟨hqlo.le, hqhi.le⟩
  have hxlo : lo < x := by
    apply lt_of_le_of_ne hx.1
    intro heq
    rw [heq, hfx] at hqlo
    exact (lt_irrefl q) hqlo
  have hxhi : x < hi := by
    apply lt_of_le_of_ne hx.2
    intro heq
    rw [← heq, hfx] at hqhi
    exact (lt_irrefl q) hqhi
  refine ⟨x, ⟨⟨hxlo, hxhi⟩, hfx⟩, ?_⟩
  intro z hz
  exact h.strictMonoOn.injOn
    ⟨hz.1.1.le, hz.1.2.le⟩ ⟨hxlo.le, hxhi.le⟩
      (hz.2.trans hfx.symm)

theorem injOn_Ioo
    {phi phi' : ℝ → ℝ} {lo hi qlo qhi : ℝ}
    (h : IncreasingInverseCollarData phi phi' lo hi qlo qhi) :
    Set.InjOn phi (Ioo lo hi) := by
  intro x hx y hy hxy
  exact h.strictMonoOn.injOn
    ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy

theorem analyticOnNhd_uniqueInverseIn
    {phi phi' : ℝ → ℝ} {lo hi qlo qhi : ℝ}
    (h : IncreasingInverseCollarData phi phi' lo hi qlo qhi) :
    AnalyticOnNhd ℝ (uniqueInverseIn phi (Ioo lo hi)) (Icc qlo qhi) := by
  apply analyticOnNhd_uniqueInverseIn_of_injOn isOpen_Ioo h.injOn_Ioo
  · intro q hq
    obtain ⟨x, hx, -⟩ := h.existsUnique_preimage hq
    exact ⟨x, hx.1, hx.2⟩
  · exact h.analyticAt
  · intro x hx
    rw [(h.hasDerivAt x ⟨hx.1.le, hx.2.le⟩).deriv]
    exact (h.deriv_pos x ⟨hx.1.le, hx.2.le⟩).ne'

end IncreasingInverseCollarData

namespace DecreasingInverseCollarData

theorem continuousOn
    {phi phi' : ℝ → ℝ} {lo hi qlo qhi : ℝ}
    (h : DecreasingInverseCollarData phi phi' lo hi qlo qhi) :
    ContinuousOn phi (Icc lo hi) := by
  intro x hx
  exact (h.hasDerivAt x hx).continuousAt.continuousWithinAt

theorem strictAntiOn
    {phi phi' : ℝ → ℝ} {lo hi qlo qhi : ℝ}
    (h : DecreasingInverseCollarData phi phi' lo hi qlo qhi) :
    StrictAntiOn phi (Icc lo hi) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc lo hi) h.continuousOn
  intro x hx
  have hx' : x ∈ Icc lo hi := interior_subset hx
  rw [(h.hasDerivAt x hx').deriv]
  exact h.deriv_neg x hx'

theorem existsUnique_preimage
    {phi phi' : ℝ → ℝ} {lo hi qlo qhi q : ℝ}
    (h : DecreasingInverseCollarData phi phi' lo hi qlo qhi)
    (hq : q ∈ Icc qlo qhi) :
    ∃! x, x ∈ Ioo lo hi ∧ phi x = q := by
  have hqlo : q < phi lo := hq.2.trans_lt h.map_lo_gt
  have hqhi : phi hi < q := h.map_hi_lt.trans_le hq.1
  obtain ⟨x, hx, hfx⟩ :=
    intermediate_value_Icc' h.lo_lt_hi.le h.continuousOn
      ⟨hqhi.le, hqlo.le⟩
  have hxlo : lo < x := by
    apply lt_of_le_of_ne hx.1
    intro heq
    rw [heq, hfx] at hqlo
    exact (lt_irrefl q) hqlo
  have hxhi : x < hi := by
    apply lt_of_le_of_ne hx.2
    intro heq
    rw [← heq, hfx] at hqhi
    exact (lt_irrefl q) hqhi
  refine ⟨x, ⟨⟨hxlo, hxhi⟩, hfx⟩, ?_⟩
  intro z hz
  exact h.strictAntiOn.injOn
    ⟨hz.1.1.le, hz.1.2.le⟩ ⟨hxlo.le, hxhi.le⟩
      (hz.2.trans hfx.symm)

theorem injOn_Ioo
    {phi phi' : ℝ → ℝ} {lo hi qlo qhi : ℝ}
    (h : DecreasingInverseCollarData phi phi' lo hi qlo qhi) :
    Set.InjOn phi (Ioo lo hi) := by
  intro x hx y hy hxy
  exact h.strictAntiOn.injOn
    ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy

theorem analyticOnNhd_uniqueInverseIn
    {phi phi' : ℝ → ℝ} {lo hi qlo qhi : ℝ}
    (h : DecreasingInverseCollarData phi phi' lo hi qlo qhi) :
    AnalyticOnNhd ℝ (uniqueInverseIn phi (Ioo lo hi)) (Icc qlo qhi) := by
  apply analyticOnNhd_uniqueInverseIn_of_injOn isOpen_Ioo h.injOn_Ioo
  · intro q hq
    obtain ⟨x, hx, -⟩ := h.existsUnique_preimage hq
    exact ⟨x, hx.1, hx.2⟩
  · exact h.analyticAt
  · intro x hx
    rw [(h.hasDerivAt x ⟨hx.1.le, hx.2.le⟩).deriv]
    exact (h.deriv_neg x ⟨hx.1.le, hx.2.le⟩).ne

end DecreasingInverseCollarData

end

end ProofProject
