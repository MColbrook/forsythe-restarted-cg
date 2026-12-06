module

public import RestartedCG.PrescribedHopfRayJetStatement
public import RestartedCG.HopfRayArgument
public import RestartedCG.HopfRayDifferentials
public import RestartedCG.PrescribedHopfRayBounds
public import RestartedCG.DirectionalDerivativeBounds
public import RestartedCG.UniformIntervalJet

@[expose] public section


open Set

namespace ForsytheCG

private theorem dyadicPos (n : ℤ) : 0 < supplementDyadic n := zpow_pos (by norm_num) _

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1350000 in
theorem prescribedHopfRayJet : PrescribedHopfRayJet := by
  intro X Z _ _ _ _ _ S p e W₁ W₀ z z₁ z₂ q₀ J J₁ J₂ W q φ g L D w pmax qmax C ray rayD
    hS hp he hW₁ hZ hJ hMeas
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg (mul_nonneg (dyadicPos _).le (add_nonneg (sq_nonneg _) (dyadicPos _).le)) (dyadicPos _).le)
    (mul_nonneg (mul_nonneg (by norm_num) (dyadicPos _).le) (dyadicPos _).le)
  have hCalc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : X) (hx : x ∈ S) :
      HasFDerivAt (g s) (L s x) x ∧
      ∀ u, ‖u‖ ≤ 1 → ∃ A : X →L[ℝ] Z,
        HasFDerivAt (fun y ↦ L s y u) A x ∧ ∀ v, ‖v‖ ≤ 1 → ‖A v‖ ≤ C := by
    obtain ⟨hW,hε,hz,hz₁,hz',hz₂⟩ := hZ x hx
    obtain ⟨hJ₁,hJ₂,hJcap,hJ₂cap⟩ := hJ s hs x hx
    let φ₁ := hopfRayArgumentFirst p e W₁ W₀ z₁ q₀ s
    let φ₂ := hopfRayArgumentSecond p e W₁ z₂ q₀ s
    obtain ⟨hφ,hφCap,hφ₂,hφ₂Cap⟩ :=
      prescribedHopfRayArgument X Z p e W₁ W₀ z z₁ z₂ q₀ s x hs hp he hW₁ hW hε hz hz₁ hz' hz₂
    obtain ⟨⟨A,hA,hApply⟩,hSecond⟩ :=
      hopfRayDifferentials X (ℝ × Z) Z (φ s) φ₁ (φ₂ x) J J₁ (J₂ (φ s x)) W₀ W₁ x
        hφ hφ₂ hJ₁ hJ₂
    have hAL : A = L s x := by
      apply ContinuousLinearMap.ext
      intro u
      rw [hApply]
      change J₁ (φ s x) (φ₁ x u) (W x)+J (φ s x) (W₁ u) =
        J (φ s x) (W₁ u)+J₁ (φ s x) (φ₁ x u) (W x)
      exact add_comm _ _
    rw [hAL] at hA
    refine ⟨hA,?_⟩
    intro u hu
    obtain ⟨B,hB,hApply₂⟩ := hSecond u
    refine ⟨B,?_,?_⟩
    · have hPoint : (fun y ↦ L s y u) =
          fun y ↦ J₁ (φ s y) (φ₁ y u) (W y)+J (φ s y) (W₁ u) := by
        funext y
        change J (φ s y) (W₁ u)+J₁ (φ s y) (φ₁ y u) (W y) = _
        exact add_comm _ _
      rw [hPoint]
      exact hB
    · intro v hv
      rw [hApply₂]
      exact prescribedHopfIntegrandSecondBound X (ℝ × Z) Z (φ₁ x) (φ₂ x) W₁
        (J₁ (φ s x)) (J₂ (φ s x)) (W x)
        hφCap.le (fun u hu ↦ (hφ₂Cap u hu).le) hW₁ hW hJcap hJ₂cap u v hu hv
  have hLip (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∀ x ∈ S, ∀ y ∈ S, ‖L s y-L s x‖ ≤ C*‖y-x‖ := by
    classical
    let A (x u : X) : X →L[ℝ] Z := if h : x ∈ S ∧ ‖u‖ ≤ 1
      then Classical.choose ((hCalc s hs x h.1).2 u h.2) else 0
    have hA (x : X) (hx : x ∈ S) (u : X) (hu : ‖u‖ ≤ 1) :
        HasFDerivWithinAt (fun y ↦ L s y u) (A x u) S x ∧
        ∀ v, ‖v‖ ≤ 1 → ‖A x u v‖ ≤ C := by
      have h : x ∈ S ∧ ‖u‖ ≤ 1 := ⟨hx,hu⟩
      simp only [A,dif_pos h]
      exact ⟨(Classical.choose_spec ((hCalc s hs x hx).2 u hu)).1.hasFDerivWithinAt,
        (Classical.choose_spec ((hCalc s hs x hx).2 u hu)).2⟩
    exact directionalDerivativeBounds X Z S (L s) A C hS hC
      (fun x hx u hu ↦ (hA x hx u hu).1)
      (fun x hx u v hu hv ↦ (hA x hx u hu).2 v hv)
  exact uniformIntervalJet X Z S g L C hS hC hMeas
    (fun s hs x hx ↦ (hCalc s hs x hx).1.hasFDerivWithinAt) hLip

end ForsytheCG
