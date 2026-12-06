module
public import Krylov.NormalLowGradeContract
public import Krylov.NormalSpectral

/-! The normalized nodal polynomial kills the residual independently of the
ambient dimension. -/
@[expose] public section
noncomputable section
open Polynomial
namespace ForsytheKrylov.NormalOrbit
open NormalSpectral


theorem firstCycle : NormalLowGradeContract.FirstCycle := by
  intro E _ _ _ _ A hA hunit s r p hr hc
  classical
  let := NormalSpectral.finiteSpectrum A
  let := NormalSpectral.finiteActive A hA (r 0)
  let R := resolution A hA
  let nodes := eigenvalue A hA (r 0)
  have hnodes (i : Active A hA (r 0)) : nodes i ≠ 0 := by
    intro hz
    exact (spectrum.zero_notMem ℂ hunit) (hz ▸ i.val.property)
  have poly : ∃ q : ℂ[X], q.natDegree ≤ s ∧ q.eval 0 = 1 ∧ ∀ i, q.eval (nodes i) = 0 := by
    by_cases h : Nonempty (Active A hA (r 0))
    · exact Normal.annihilator nodes hnodes s hc
    · exact ⟨1, by simp, by simp, fun i ↦ (h ⟨i⟩).elim⟩
  obtain ⟨q,hq,hq0,hzeros⟩ := poly
  have ha : aeval A.toLinearMap q (r 0) = 0 := by
    rw [← R.sum_proj (aeval A.toLinearMap q (r 0))]
    apply Finset.sum_eq_zero
    intro z _
    rw [R.proj_polynomial]
    by_cases hz : projection A hA z (r 0) = 0
    · exact smul_eq_zero_of_right _ hz
    · exact smul_eq_zero_of_left (hzeros ⟨z,hz⟩) _
  obtain ⟨_,_,hmin,hstep⟩ := hr 0
  have hdeg : q.degree ≤ s := (Polynomial.degree_le_natDegree).trans (by exact_mod_cast hq)
  have h := hmin q hdeg hq0
  rw [ha, norm_zero, zero_pow (by omega : 2 ≠ 0), ← hstep] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (r 1)])

end ForsytheKrylov.NormalOrbit
