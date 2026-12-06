module

public import RestartedCG.QuarticExampleRealZeroModeInverseStatement
public import RestartedCG.QuarticExampleFourier

@[expose] public section


namespace ForsytheCG

theorem prescribedRealZeroModeInverse : PrescribedRealZeroModeInverse := by
  intro c C Jr hC hReal
  let R := fourierResolvent c.d.omegaStar c.P 0
  let Z := fun k : ℤ ↦ fourierModeValue c.d.omegaStar k •
    ContinuousLinearMap.id ℂ (PeriodicComplexVector 7) - c.J
  have hZero : fourierModeValue c.d.omegaStar 0 = 0 := by
    apply Complex.ext <;> simp [fourierModeValue]
  have hZ (x : PeriodicComplexVector 7) : Z 0 x = -c.J x := by
    simp [Z, hZero]
  obtain ⟨hNorm, hInverse⟩ :=
    (prescribedFourierResolvent c.d c.certificate (PeriodicComplexVector 7) c.J c.P
      c.projector_sum c.J_projector c.projector_J c.projector_norm).1 0 (Or.inl rfl)
  have hR : ‖R‖ ≤ 7 * supplementDyadic 18100000 := by
    simpa only [Int.cast_zero, abs_zero, add_zero, div_one] using hNorm
  have hLeft (x : PeriodicComplexVector 7) : c.J (R x) = -x := by
    have h := (hInverse x).1
    change Z 0 (R x) = x at h
    rw [hZ] at h
    exact neg_eq_iff_eq_neg.mp h
  have hRight (x : PeriodicComplexVector 7) : R (c.J x) = -x := by
    have h := (hInverse x).2
    change R (Z 0 x) = x at h
    rw [hZ, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have hJinj : Function.Injective c.J :=
    (show Function.LeftInverse (fun x ↦ -(R x)) c.J from fun x ↦ by
      change -(R (c.J x)) = x
      rw [hRight, neg_neg]).injective
  have hJconj (x : PeriodicComplexVector 7) : C.conj (c.J x) = c.J (C.conj x) := by
    simpa only [hC] using c.conjugate_J x
  have hRconj (x : PeriodicComplexVector 7) : C.conj (R x) = R (C.conj x) := by
    apply hJinj
    rw [← hJconj, hLeft, hLeft, map_neg]
  have hCReal (x : PeriodicRealVector 7) : C.conj (C.ofReal x) = C.ofReal x := by
    apply WithLp.ofLp_injective
    funext i
    rw [C.conj_apply, C.ofReal_apply]
    simp
  let B := -(C.re.comp ((R.restrictScalars ℝ).comp C.ofReal))
  have hB (x : PeriodicRealVector 7) : C.ofReal (B x) = -(R (C.ofReal x)) := by
    change C.ofReal (-(C.re (R (C.ofReal x)))) = _
    rw [map_neg, C.ofReal_re _ (by rw [hRconj, hCReal])]
  have hOfRealinj : Function.Injective C.ofReal :=
    (show Function.LeftInverse C.re C.ofReal from C.re_ofReal).injective
  refine ⟨B, ?_, ?_, ?_, hB, hRconj⟩
  · apply B.opNorm_le_bound (by unfold supplementDyadic; positivity)
    intro x
    change ‖-(C.re (R (C.ofReal x)))‖ ≤ _
    rw [norm_neg]
    calc
      _ ≤ 1 * ‖R (C.ofReal x)‖ := C.re.le_of_opNorm_le C.re_norm _
      _ = ‖R (C.ofReal x)‖ := one_mul _
      _ ≤ (7 * supplementDyadic 18100000) * ‖C.ofReal x‖ := R.le_of_opNorm_le hR _
      _ = _ := by rw [C.ofReal_isometry]
  · intro x
    apply hOfRealinj
    rw [hB, ← hReal, hRight, neg_neg]
  · intro x
    apply hOfRealinj
    rw [← hReal, hB, map_neg, hLeft, neg_neg]

end ForsytheCG

#print axioms ForsytheCG.prescribedRealZeroModeInverse
