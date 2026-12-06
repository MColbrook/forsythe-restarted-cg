module

public import Krylov.NormalMatrix
public import Krylov.NormalMatrixContract

@[expose] public section
noncomputable section

namespace ForsytheKrylov.NormalMatrix

theorem leastOrderCircles : NormalContract.LeastOrderCircles := by
  intro s hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  let ι := Ix m
  refine ⟨ι, inferInstance, inferInstance, realMatrix m, matrix_order m,
    realMatrix_normal m, realMatrix_nonsingular m, fun v => ?_⟩
  dsimp only
  intro hv
  have hc := matrix_order m
  have hgrade : FullGrade v := by simpa only [FullGrade, matrix, hc] using hv
  obtain ⟨r0,p0,h₀,hr⟩ := exists_matrixRun v hgrade
  refine ⟨⟨r0,p0,h₀,?_⟩, ?_⟩
  · simpa only [IsMatrixRun, hc, matrix, Normal.mass] using hr
  · intro r p hrv h
    have hr' : IsMatrixRun r p := by simpa only [IsMatrixRun, hc, matrix, Normal.mass] using h
    have hg : FullGrade (r 0) := hrv ▸ hgrade
    refine ⟨fun k => ⟨?_, matrix_strict_ratio r p hr' hg k⟩, ?_⟩
    on_goal 2 => simpa only [normalized, Normal.mass, Complex.ofReal_inv] using matrix_circle r p hr' hg
    have ha := Normal.all_active _ (NormalFamily.nodes_injective m) (NormalFamily.nodes_nonzero m)
      (fun k => encode (r k)) p ((matrixRun_iff r p).mp hr') ((fullGrade_iff _).mp hg) k
    change 0 < Normal.mass (r k)
    rw [← mass_encode]
    exact Finset.sum_pos (fun i _ => pow_pos (norm_pos_iff.mpr (ha i)) _) Finset.univ_nonempty

end ForsytheKrylov.NormalMatrix
