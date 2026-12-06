module

public import ProofProject.RestartFourCriticalNumericalPackage

@[expose] public section


/-!
# Exact derivatives of the restart-four inverse root branches
-/

namespace ProofProject

noncomputable section

open Filter Set

theorem hasDerivAt_uniqueInverseIn_of_injOn
    {phi : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hinj : Set.InjOn phi s) {y x phi' : ℝ}
    (hx : x ∈ s) (hxy : phi x = y)
    (hanalytic : AnalyticAt ℝ phi x)
    (hphi : HasDerivAt phi phi' x) (hne : phi' ≠ 0) :
    HasDerivAt (uniqueInverseIn phi s) phi'⁻¹ y := by
  subst y
  have hstrict : HasStrictDerivAt phi phi' x := by
    exact hanalytic.hasStrictDerivAt.congr_deriv hphi.deriv
  let r := hstrict.localInverse phi phi' x hne
  have hrRight : ∀ᶠ z in nhds (phi x), phi (r z) = z := by
    simpa [r] using hstrict.eventually_right_inverse hne
  have hrTendsto : Tendsto r (nhds (phi x)) (nhds x) := by
    have hry : r (phi x) = x := by
      exact HasStrictFDerivAt.localInverse_apply_image _
    have hc := (hstrict.to_localInverse hne).hasDerivAt.continuousAt
    change Tendsto r (nhds (phi x)) (nhds (r (phi x))) at hc
    simpa only [hry] using hc
  have hrMem : ∀ᶠ z in nhds (phi x), r z ∈ s :=
    hrTendsto.eventually (hs.mem_nhds hx)
  have heq : r =ᶠ[nhds (phi x)] uniqueInverseIn phi s := by
    filter_upwards [hrRight, hrMem] with z hz hzs
    exact (uniqueInverseIn_eq_of_injOn hinj hzs hz).symm
  exact (hstrict.to_localInverse hne).hasDerivAt.congr_of_eventuallyEq heq.symm

def restartFourMinusRootQDerivArithmetic (x : ℝ) : ℝ :=
  (restartFourMinusParameterDerivativeArithmetic x)⁻¹

def restartFourPlusRootQDerivArithmetic (x : ℝ) : ℝ :=
  (restartFourPlusParameterDerivativeArithmetic x)⁻¹

theorem restartFourMinusRootBranch_hasDerivAt
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    HasDerivAt (fun t ↦ restartFourMinusRootBranch t i)
      (restartFourMinusRootQDerivArithmetic
        (restartFourMinusRootBranch q i)) q := by
  have hs := restartFourMinusRootBranch_spec hq i
  rcases restartFourMinusRootCollarData i with h | h
  · have hd := h.hasDerivAt _ ⟨hs.1.1.le, hs.1.2.le⟩
    have hne := (h.deriv_pos _ ⟨hs.1.1.le, hs.1.2.le⟩).ne'
    have hi := hasDerivAt_uniqueInverseIn_of_injOn isOpen_Ioo h.injOn_Ioo
      hs.1 hs.2 (h.analyticAt _ hs.1) hd hne
    simpa [restartFourMinusRootBranch, restartFourMinusRootCollar,
      restartFourMinusRootQDerivArithmetic,
      restartFourMinusParameterDerivative_eq_arithmetic] using hi
  · have hd := h.hasDerivAt _ ⟨hs.1.1.le, hs.1.2.le⟩
    have hne := (h.deriv_neg _ ⟨hs.1.1.le, hs.1.2.le⟩).ne
    have hi := hasDerivAt_uniqueInverseIn_of_injOn isOpen_Ioo h.injOn_Ioo
      hs.1 hs.2 (h.analyticAt _ hs.1) hd hne
    simpa [restartFourMinusRootBranch, restartFourMinusRootCollar,
      restartFourMinusRootQDerivArithmetic,
      restartFourMinusParameterDerivative_eq_arithmetic] using hi

theorem restartFourPlusRootBranch_hasDerivAt
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    HasDerivAt (fun t ↦ restartFourPlusRootBranch t i)
      (restartFourPlusRootQDerivArithmetic
        (restartFourPlusRootBranch q i)) q := by
  have hs := restartFourPlusRootBranch_spec hq i
  rcases restartFourPlusRootCollarData i with h | h
  · have hd := h.hasDerivAt _ ⟨hs.1.1.le, hs.1.2.le⟩
    have hne := (h.deriv_pos _ ⟨hs.1.1.le, hs.1.2.le⟩).ne'
    have hi := hasDerivAt_uniqueInverseIn_of_injOn isOpen_Ioo h.injOn_Ioo
      hs.1 hs.2 (h.analyticAt _ hs.1) hd hne
    simpa [restartFourPlusRootBranch, restartFourPlusRootCollar,
      restartFourPlusRootQDerivArithmetic,
      restartFourPlusParameterDerivative_eq_arithmetic] using hi
  · have hd := h.hasDerivAt _ ⟨hs.1.1.le, hs.1.2.le⟩
    have hne := (h.deriv_neg _ ⟨hs.1.1.le, hs.1.2.le⟩).ne
    have hi := hasDerivAt_uniqueInverseIn_of_injOn isOpen_Ioo h.injOn_Ioo
      hs.1 hs.2 (h.analyticAt _ hs.1) hd hne
    simpa [restartFourPlusRootBranch, restartFourPlusRootCollar,
      restartFourPlusRootQDerivArithmetic,
      restartFourPlusParameterDerivative_eq_arithmetic] using hi

end

end ProofProject
