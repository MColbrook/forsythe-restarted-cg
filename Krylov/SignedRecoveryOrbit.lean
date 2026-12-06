module
public import Krylov.SignedRecovery
public import Krylov.ShadowObservables

/-! Interleaving the phases and returning from the signed spectral chart
to the real diagonal minimum-residual problem. -/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedRecovery
open KrylovAnalysis ProofProject
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Conditions needed by one signed monic restart. -/
def regular (s : ℕ) (x μ : ι → ℝ) : Prop :=
  Signed.SameSign x μ ∧ (finiteMomentGram s x μ).det≠0 ∧ canonicalMonicEnergy s x μ≠0

/-- Recover all one-restart spectral weights after a sufficiently late even
restart. The output uses the original dimension and the true GMRES objective. -/
theorem spectral_data {s : ℕ} (hs : 0<s) (card : Fintype.card ι=s+4)
    {x : ι → ℝ} (hx : Function.Injective x) (hz : ∀ i, x i≠0)
    (hneg : ∃ i, x i<0) (hpos : ∃ i, 0<x i) (m : ℕ → ι → ℝ)
    (hr : ∀ᶠ k in atTop, regular s x (m k) ∧ regular s x (generalMonicSquaredWeightMap s x (m k)) ∧
      m (k+1)=generalMonicSquaredWeightMap s x (generalMonicSquaredWeightMap s x (m k)))
    (hb : ¬∃ v, Tendsto (fun k ↦ Signed.weight x (m k)) atTop (𝓝 v)) :
    Nonempty (MixedRealization.SpectralData s) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp hr
  let T := generalMonicSquaredWeightMap s x
  let m' k := m (k+N)
  let μ := interleaveSequences m' (T ∘ m')
  have hn (k) := hN (k+N) (by omega)
  have reg (k) : regular s x (μ k) ∧ μ (k+1)=T (μ k) := by
    rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
    · rw [show k=2*j by omega]
      simpa only [μ,interleaveSequences_even,interleaveSequences_odd,Function.comp_apply] using
        And.intro (hn j).1 (rfl : T (m' j)=T (m' j))
    · rw [show k=2*j+1 by omega,show 2*j+1+1=2*(j+1) by omega]
      simpa only [μ,interleaveSequences_even,interleaveSequences_odd,Function.comp_apply,m',Nat.add_right_comm j 1 N] using
        And.intro (hn j).2.1 (hn j).2.2
  let e := (Fintype.equivFinOfCardEq card).symm
  let y k := Signed.weight x (μ k)
  let p k := canonicalResidualPolynomial s x (μ k)
  have actual k := one_step hs (show s<Fintype.card ι by omega) hx hz
    (reg k).1.1 (reg k).1.2.1 (reg k).1.2.2
  have energy (k) (q : ℝ[X]) : Hermitian.energy (x ∘ e) (y k ∘ e) q=Hermitian.energy x (y k) q :=
    e.sum_comp (fun i ↦ y k i*q.eval (x i)^2)
  refine ⟨⟨x ∘ e,fun k ↦ y k ∘ e,p,hx.comp e.injective,fun i ↦ hz _,?_,?_,
    fun k i ↦ Signed.weight_pos (reg k).1.1 _,fun k ↦ (e.sum_comp (y k)).trans (Signed.sum_weight (reg k).1.1),
    fun k ↦ ⟨(actual k).1.1,?_⟩,fun k ↦ (energy k _).symm ▸ (actual k).2.1,?_,?_⟩⟩
  · obtain ⟨i,hi⟩ := hneg
    exact ⟨e.symm i,by simpa using hi⟩
  · obtain ⟨i,hi⟩ := hpos
    exact ⟨e.symm i,by simpa using hi⟩
  · intro q hq
    rw [energy,energy]
    exact (actual k).1.2 q hq
  · intro k i
    rw [energy]
    change Signed.weight x (μ (k+1)) (e i)=_
    rw [(reg k).2]
    exact (actual k).2.2 _
  · rintro ⟨v,hv⟩
    apply hb
    refine ⟨v ∘ e.symm,(tendsto_add_atTop_iff_nat N).mp (tendsto_pi_nhds.mpr fun i ↦ ?_)⟩
    simpa only [Function.comp_apply,y,μ,interleaveSequences_even,m',e.apply_symm_apply] using
      (tendsto_pi_nhds.mp hv (e.symm i))

end ForsytheKrylov.SignedRecovery
