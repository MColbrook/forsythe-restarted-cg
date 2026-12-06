module

public import Krylov.MixedMeasures

@[expose] public section

namespace KrylovAnalysis.Signed
open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- Sign compatibility for limiting signed measures. Coordinates may vanish. -/
def WeakSign (t μ : ι → ℝ) : Prop :=
  (∀ i, 0≤μ i/t i) ∨ (∀ i, μ i/t i≤0)

theorem total_nonzero_on_boundary {t μ : ι → ℝ} (ht : ∀ i,t i ≠ 0)
    (hm : ∑ i,μ i=1) (hs : WeakSign t μ) : total t μ ≠ 0 := by
  intro hz
  have each (i : ι) : μ i/t i=0 := by
    rcases hs with h|h
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp hz i (Finset.mem_univ i)
    · exact (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp hz i (Finset.mem_univ i)
  have all0 (i : ι) : μ i=0 := (div_eq_zero_iff.mp (each i)).resolve_right (ht i)
  simpa [all0] using hm

theorem boundary_inversion {t μ : ι → ℝ} (ht : ∀ i,t i ≠ 0)
    (hm : ∑ i,μ i=1) (hs : WeakSign t μ) :
    (∀ i,0≤weight t μ i) ∧ (∑ i,weight t μ i)=1 ∧
    (∀ i,t i*weight t μ i/(∑ j,t j*weight t μ j)=μ i) := by
  have tn := total_nonzero_on_boundary ht hm hs
  have p (i : ι) : t i*weight t μ i=μ i/total t μ := by
    simp [weight,mul_div_assoc',ht i]
  have norm : (∑ j,t j*weight t μ j) = 1/total t μ := by rw [show (∑ j,t j*weight t μ j)=∑ j,μ j/total t μ by simp_rw [p], ← Finset.sum_div,hm]
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases hs with h|h
    · exact div_nonneg (h i) (Finset.sum_nonneg (fun i _ => h i))
    · exact div_nonneg_of_nonpos (h i) (Finset.sum_nonpos (fun i _ => h i))
  · simp only [weight,← Finset.sum_div]
    exact div_self tn
  · intro i
    rw [norm,p]
    field_simp [tn]

theorem weight_continuousAt {t μ : ι → ℝ} (hn : total t μ≠0) : ContinuousAt (weight t) μ := by
  apply continuousAt_pi.mpr
  intro i
  have numerator (j : ι) : Continuous (fun b : ι → ℝ => b j/t j) := (continuous_apply j).div_const _
  have denominator : Continuous (total t) := continuous_finset_sum _ (fun i _ => numerator i)
  exact (numerator i).continuousAt.div denominator.continuousAt hn

/-- A pair of different limiting signed measures gives a pair of
different GMRES-weight limits, even with vanishing external masses. -/
theorem differentLimits {t μ ν : ι → ℝ} (ht : ∀ i,t i≠0) (hm : ∑ i,μ i=1) (hn : ∑ i,ν i=1)
    (hμ : WeakSign t μ) (hν : WeakSign t ν) (hne : μ≠ν) {m : Nat → ι → ℝ} {k l : Nat → Nat}
    (e : Tendsto (fun n => m (k n)) atTop (𝓝 μ)) (f : Tendsto (fun n => m (l n)) atTop (𝓝 ν)) :
    weight t μ≠weight t ν ∧ Tendsto (fun n => weight t (m (k n))) atTop (𝓝 (weight t μ)) ∧
    Tendsto (fun n => weight t (m (l n))) atTop (𝓝 (weight t ν)) := by
  have um := boundary_inversion ht hm hμ
  have un := boundary_inversion ht hn hν
  refine ⟨?_,(weight_continuousAt (total_nonzero_on_boundary ht hm hμ)).tendsto.comp e,
    (weight_continuousAt (total_nonzero_on_boundary ht hn hν)).tendsto.comp f⟩
  intro eq
  apply hne
  funext i
  rw [← um.2.2 i,eq,un.2.2]

#print axioms boundary_inversion
#print axioms differentLimits

end KrylovAnalysis.Signed
