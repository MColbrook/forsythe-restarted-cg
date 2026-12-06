module

public import RestartedCG.HopfRayArgumentStatement
public import RestartedCG.PrescribedHopfRayBounds
public import RestartedCG.DirectionalDerivativeBounds

@[expose] public section


namespace ForsytheCG

private theorem dyadicPos (n : ℤ) : 0 < supplementDyadic n := zpow_pos (by norm_num) _

set_option maxHeartbeats 900000 in
theorem prescribedHopfRayArgument : PrescribedHopfRayArgument := by
  intro X Z _ _ _ _ p e W₁ W₀ z z₁ z₂ q₀ s x q φ φ₁ φ₂ hs hp he hW₁ hW hε hz hz₁ hz' hz₂
  have hq := p.hasFDerivAt (x := x) |>.const_add q₀
  have hW' := W₁.hasFDerivAt (x := x) |>.const_add W₀
  have he' := e.hasFDerivAt (x := x)
  have hZ := hz.hasFDerivAt.comp x hq
  have hZ₁ := hz'.hasFDerivAt.comp x hq
  have hArg : HasFDerivAt φ (φ₁ x) x := by
    have hDev := hq.prodMk (hZ.add ((he'.smul hW').const_smul s))
    convert hDev using 1
    · funext y
      simp only [φ,hopfRayArgument,mul_smul]
      rfl
    · apply ContinuousLinearMap.ext
      intro u
      simp [φ₁,hopfRayArgumentFirst,ContinuousLinearMap.smulRight_apply]
      abel
  have hArg₂ (u : X) : HasFDerivAt (fun y ↦ φ₁ y u) (φ₂ x u) x := by
    have hConst : HasFDerivAt (fun _ : X ↦ W₁ u) (0 : X →L[ℝ] Z) x := hasFDerivAt_const _ _
    have hPconst : HasFDerivAt (fun _ : X ↦ p u) (0 : X →L[ℝ] ℝ) x := hasFDerivAt_const _ _
    have ha : HasFDerivAt (fun y : X ↦ (p u) • z₁ (q₀+p y)) (_ : X →L[ℝ] Z) x :=
      hZ₁.const_smul (p u)
    have hb : HasFDerivAt (fun y : X ↦ (e u) • (W₀+W₁ y)) (_ : X →L[ℝ] Z) x :=
      hW'.const_smul (e u)
    have hc : HasFDerivAt (fun y : X ↦ e y • W₁ u) (_ : X →L[ℝ] Z) x := he'.smul hConst
    have hDev := hPconst.prodMk (ha.add ((hb.add hc).const_smul s))
    convert hDev using 1
    · funext y
      simp [φ₁,hopfRayArgumentFirst,ContinuousLinearMap.smulRight_apply]
    · apply ContinuousLinearMap.ext
      intro v
      simp [φ₂,hopfRayArgumentSecond,ContinuousLinearMap.smulRight_apply,smul_smul,mul_comm]
      abel
  have hUnit {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      (L : X →L[ℝ] A) (hL : ‖L‖ ≤ 1) (u : X) (hu : ‖u‖ ≤ 1) : ‖L u‖ ≤ 1 :=
    (L.le_opNorm _).trans (by simpa only [one_mul] using
      (mul_le_mul hL hu (norm_nonneg _) zero_le_one))
  have hTriangle (v w r : Z) : ‖v+s • (w+r)‖ ≤ ‖v‖+‖w‖+‖r‖ := by
    have hS : ‖s‖ ≤ 1 := by simpa only [Real.norm_of_nonneg hs.1] using hs.2
    calc
      _ ≤ ‖v‖+‖s • (w+r)‖ := norm_add_le _ _
      _ ≤ ‖v‖+(‖w‖+‖r‖) := by
        rw [norm_smul]
        exact add_le_add le_rfl (by simpa only [one_mul] using
          (mul_le_mul hS (norm_add_le _ _) (norm_nonneg _) zero_le_one))
      _ = _ := (add_assoc _ _ _).symm
  have hTerm (u : X) (hu : ‖u‖ ≤ 1) :
      ‖φ₁ x u‖ ≤ 1+supplementDyadic 21200000+supplementDyadic 30002+supplementDyadic (-350000000) := by
    change ‖(p u, p u • z₁ q + s • (e u • (W₀+W₁ x)+e x • W₁ u))‖ ≤ _
    rw [Prod.norm_def]
    apply max_le
    · exact (hUnit p hp u hu).trans (by linarith only [(dyadicPos 21200000).le,
        (dyadicPos 30002).le,(dyadicPos (-350000000)).le])
    · apply (hTriangle _ _ _).trans
      simp only [norm_smul]
      have hε' : ‖e x‖ ≤ supplementDyadic (-350000000) := hε
      have hA : ‖p u‖*‖z₁ q‖ ≤ supplementDyadic 21200000 := by
        simpa only [one_mul] using mul_le_mul (hUnit p hp u hu) hz₁ (norm_nonneg _) zero_le_one
      have hB : ‖e u‖*‖W₀+W₁ x‖ ≤ supplementDyadic 30002 := by
        simpa only [one_mul] using mul_le_mul (hUnit e he u hu) hW (norm_nonneg _) zero_le_one
      have hC : ‖e x‖*‖W₁ u‖ ≤ supplementDyadic (-350000000) := by
        simpa only [mul_one] using
          mul_le_mul hε' (hUnit W₁ hW₁ u hu) (norm_nonneg _) (dyadicPos _).le
      linarith only [hA,hB,hC]
  have hTerm₂ (u v : X) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      ‖φ₂ x u v‖ ≤ supplementDyadic 64000000+2 := by
    change ‖((0 : ℝ), p v • (p u • z₂ q) + s • (e u • W₁ v+e v • W₁ u))‖ ≤ _
    rw [Prod.norm_def,norm_zero]
    apply max_le
    · linarith only [(dyadicPos 64000000).le]
    · apply (hTriangle _ _ _).trans
      simp only [norm_smul]
      have hA₁ : ‖p u‖*‖z₂ q‖ ≤ supplementDyadic 64000000 := by
        simpa only [one_mul] using mul_le_mul (hUnit p hp u hu) hz₂ (norm_nonneg _) zero_le_one
      have hA : ‖p v‖*(‖p u‖*‖z₂ q‖) ≤ supplementDyadic 64000000 := by
        simpa only [one_mul] using mul_le_mul (hUnit p hp v hv) hA₁
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      have hB : ‖e u‖*‖W₁ v‖ ≤ 1 := by simpa only [one_mul] using
        (mul_le_mul (hUnit e he u hu) (hUnit W₁ hW₁ v hv) (norm_nonneg _) zero_le_one)
      have hC : ‖e v‖*‖W₁ u‖ ≤ 1 := by simpa only [one_mul] using
        (mul_le_mul (hUnit e he v hv) (hUnit W₁ hW₁ u hu) (norm_nonneg _) zero_le_one)
      linarith only [hA,hB,hC]
  have hC := prescribedHopfRayBounds
  refine ⟨hArg,?_,hArg₂,?_⟩
  · exact (continuousLinearMap_norm_le_of_unit (φ₁ x) _
      (by linarith only [(dyadicPos 21200000).le,(dyadicPos 30002).le,(dyadicPos (-350000000)).le])
      hTerm).trans_lt hC.1
  · intro u hu
    exact (continuousLinearMap_norm_le_of_unit (φ₂ x u) _
      (by linarith only [(dyadicPos 64000000).le]) (fun v hv ↦ hTerm₂ u v hu hv)).trans_lt hC.2.1

end ForsytheCG
