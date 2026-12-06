module

public import ProofProject.GenericHopfShootingBranch

@[expose] public section


/-!
# A base-preserving generic Hopf shooting branch

The original existential shooting theorem intentionally returns only a
`Nonempty` branch. realization also needs to know
that the branch retained the specifically oriented visible eigenvector. This
variant records those definitional base equalities explicitly.
-/

namespace ProofProject

noncomputable section

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- Invertibility of the divided shooting equation produces a branch whose
three base fields are the prescribed Hopf data. -/
theorem exists_genericHopfShootingBranch_with_base
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0)
    (u v : E) (omega : ℝ) (homega : 0 < omega)
    (hu : fderiv ℝ (fun x : E ↦ G (0, x)) 0 u = -(omega • v))
    (hv : fderiv ℝ (fun x : E ↦ G (0, x)) 0 v = omega • u)
    (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (hinv :
      (fderiv ℝ (amplitudeDividedEquation
          (hopfShootingRaw G hG (by simpa only using hface 0)
            (hopfBasePeriod omega) v ℓ₁ ℓ₂))
          (0, (((0, hopfBasePeriod omega), 0) : HopfShootingUnknown E)) ∘L
        ContinuousLinearMap.inr ℝ ℝ
          (HopfShootingUnknown E)).IsInvertible) :
    ∃ b : GenericHopfShootingBranch G hG hface,
      b.u = u ∧ b.v = v ∧ b.omega = omega := by
  let hzero : G (0, 0) = 0 := by simpa only using hface 0
  let T := hopfBasePeriod omega
  let raw := hopfShootingRaw G hG hzero T v ℓ₁ ℓ₂
  have hraw : ContDiff ℝ 2 raw :=
    hopfShootingRaw_contDiff G hG hzero T v ℓ₁ ℓ₂
  have hrawFace : ∀ w : HopfShootingUnknown E, raw (w, 0) = 0 := by
    intro w
    exact hopfShootingRaw_zeroAmplitude G hG hzero T v ℓ₁ ℓ₂ w
  have hbase : amplitudeDividedEquation raw
      (0, (((0, T), 0) : HopfShootingUnknown E)) = 0 := by
    simpa only [raw, T] using
      amplitudeDividedEquation_hopfShooting_hopf_base
        G hG hzero u v omega homega hu hv ℓ₁ ℓ₂
  have hinv' :
      (fderiv ℝ (amplitudeDividedEquation raw)
          (0, (((0, T), 0) : HopfShootingUnknown E)) ∘L
        ContinuousLinearMap.inr ℝ ℝ
          (HopfShootingUnknown E)).IsInvertible := by
    simpa only [raw, T, hzero] using hinv
  obtain ⟨w, hwZero, hwSmooth, hwRaw⟩ :=
    exists_implicit_raw_zero_branch_of_amplitude_division
      hraw hrawFace hbase hinv'
  refine ⟨{
    u := u
    v := v
    omega := omega
    omega_pos := homega
    u_equation := hu
    v_equation := hv
    gaugeOne := ℓ₁
    gaugeTwo := ℓ₂
    unknown := w
    unknown_zero := by simpa only [T] using hwZero
    unknown_contDiffAt := hwSmooth
    raw_zero := by simpa only [raw, T, hzero] using hwRaw }, rfl, rfl, rfl⟩

end

end ProofProject
