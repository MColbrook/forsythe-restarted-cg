module

public import Krylov.NormalReal
public import Krylov.NormalRealContract

@[expose] public section
noncomputable section

namespace ForsytheKrylov.NormalReal

theorem realCircles : NormalRealContract.RealCircles := by
  intro s hs
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  let A := NormalMatrix.realMatrix m
  let ι := NormalMatrix.Ix m
  have hc := NormalMatrix.matrix_order m
  refine ⟨ι,inferInstance,inferInstance,A,hc,NormalMatrix.realMatrix_normal m,
    NormalMatrix.realMatrix_nonsingular m,fun v => ?_⟩
  dsimp only
  intro hv
  have hm (v : ι → ℝ) : Normal.mass v = ∑ i, v i^2 := by
    simp only [Normal.mass, Real.norm_eq_abs, sq_abs]
  have hg : FullGrade A v := by simpa only [FullGrade,hc] using hv
  obtain ⟨u,q,hstart,hmin⟩ := exists_realRun v hg
  refine ⟨⟨u,q,hstart,?_⟩,?_⟩
  · simpa only [IsRealRun,hc,hm] using hmin
  · intro r p hrv hr
    have hr' : IsRealRun A r p := by simpa only [IsRealRun,hc,hm] using hr
    have hgr : FullGrade A (r 0) := hrv ▸ hg
    have hgc := (fullGrade_iff_complex (r 0)).mp hgr
    have hC := realRun_to_complex r p hr'
    refine ⟨fun k => ⟨?_,?_⟩,?_⟩
    · have ha := Normal.all_active _ (NormalFamily.nodes_injective m) (NormalFamily.nodes_nonzero m)
        (fun i => NormalMatrix.encode (embed (r i))) _ ((NormalMatrix.matrixRun_iff _ _).mp hC)
        ((NormalMatrix.fullGrade_iff _).mp hgc) k
      have hu : 0 < Normal.mass (NormalMatrix.encode (embed (r k))) := Finset.sum_pos
        (fun i _ => pow_pos (norm_pos_iff.mpr (ha i)) _) Finset.univ_nonempty
      simpa only [NormalMatrix.mass_encode, mass_embed, hm] using hu
    · simpa only [mass_embed,hm] using NormalMatrix.matrix_strict_ratio _ _ hC hgc k
    · simpa only [normalized,hm] using real_circle r p hr' hgr

end ForsytheKrylov.NormalReal
