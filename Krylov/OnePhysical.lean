module
public import Krylov.MatrixReduction
/-! The two limiting spectral projections and the norm ratio at restart length one. -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
open scoped Topology BigOperators InnerProductSpace
namespace ForsytheKrylov.OnePhysical
open NormalSpectral NormalProjection
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
attribute [local instance] NormalSpectral.finiteSpectrum NormalSpectral.finiteActive

def support (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (v : E) : Set ℝ :=
  {t | ∃ z : spectrum ℂ A, z.val.re=t ∧ projection A hA.isStarNormal z v ≠ 0}
def surviving (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (r : ℕ → E) : Set ℝ :=
  {t | ∃ z : spectrum ℂ A, z.val.re=t ∧ ∀ k, projection A hA.isStarNormal z (r k) ≠ 0}

theorem one (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hu : IsUnit A) (r : ℕ → E) (p : ℕ → ℂ[X])
    (hr : IsRun A.toLinearMap 1 r p) (hn : ∀ k, r k≠0) :
    (∃ K, ∀ k ≥ K, r k=r K) ∨ ∃ (ρ a b : ℝ) (e o : E),
      0 < ρ ∧ ρ < 1 ∧ Tendsto (fun k => ‖r (k+1)‖/‖r k‖) atTop (𝓝 ρ) ∧
      (∀ k, ‖r k‖ ≤ ρ^k*‖r 0‖) ∧ a<b ∧
      Tendsto (fun k => unitVector (r (2*k))) atTop (𝓝 e) ∧
      Tendsto (fun k => unitVector (r (2*k+1))) atTop (𝓝 o) ∧
      support A hA e = {a,b} ∧ support A hA o = {a,b} ∧
      a ∈ surviving A hA r ∧ b ∈ surviving A hA r ∧
      (((∃ t ∈ surviving A hA r, t < 0) ∧ (∃ t ∈ surviving A hA r, 0 < t)) →
       a<0 ∧ 0<b ∧ (∀ t ∈ surviving A hA r, t<0 → t≤a) ∧ (∀ t ∈ surviving A hA r, 0<t → b≤t)) := by
  classical
  let I := Active A hA.isStarNormal (r 0)
  let t := fun i : I => i.val.val.re
  have ht (i : I) : (t i : ℂ) = i.val.val := HermitianOperator.real_node A hA i.val
  have hx : Function.Injective t := fun i j h => Subtype.ext (Subtype.ext
    ((ht i).symm.trans ((congrArg Complex.ofReal h).trans (ht j))))
  have hx0 (i : I) : t i≠0 := fun h => spectrum.zero_notMem ℂ hu ((ht i ▸ (by simp [h] : (t i:ℂ)=0)) ▸ i.val.property)
  obtain ⟨y,q,v,run,hv,energy,rec,rebuild⟩ := HermitianOperator.signed_norm A hA 1 r p hr hn
  have hnorm k : 0 < ‖r k‖ := norm_pos_iff.mpr (hn k)
  have hratio k : Real.sqrt (Hermitian.energy t (Hermitian.weights y k) (q k)) = ‖r (k+1)‖/‖r k‖ := by
    rw [energy,Real.sqrt_sq (div_pos (hnorm _) (hnorm _)).le]
  have hunit k : (‖r k‖ : ℂ) • unitVector (r k)=r k := by simp [unitVector,smul_smul,(hnorm k).ne']
  have hper : Hermitian.permanent t (Hermitian.weights y) = surviving A hA r := by
    ext w
    constructor
    · rintro ⟨i,hi,hw⟩
      refine ⟨i.val,hi,fun k => ?_⟩
      rw [rec]
      have hy : y k i ≠ 0 := by have := hw k; change 0<y k i^2 at this; exact fun h => by simp [h] at this
      exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (hnorm k).ne' hy))
        (fun h => by simpa [h] using hv i)
    · rintro ⟨z,hz,hh⟩
      let i : I := ⟨z,hh 0⟩
      refine ⟨i,hz,fun k => sq_pos_of_ne_zero fun hy => hh k ?_⟩
      change projection A hA.isStarNormal i.val (r k)=0
      simp [rec,hy]
  obtain ⟨ye,yo,he,ho,stable|moving⟩ := Hermitian.one_parity_and_pair hx hx0 run
  · obtain ⟨K,hK⟩ := stable
    have step (k) (h : K ≤ k) : ‖r (k+1)‖=‖r k‖ := by
      have hrat := hratio k
      have hone : Hermitian.energy t (Hermitian.weights y k) (q k) = 1 := by
        simpa [Hermitian.energy,Hermitian.weights,(hK k h).2] using run.unit k
      rw [hone,Real.sqrt_one,eq_div_iff (hnorm k).ne',one_mul] at hrat
      exact hrat.symm
    refine Or.inl ⟨K,fun k hk => ?_⟩
    have hlen : ‖r k‖=‖r K‖ := by induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih => exact (step k hk).trans ih
    have hdir : unitVector (r k)=unitVector (r K) := by rw [rebuild,rebuild,(hK k hk).1]
    rw [← hunit k,← hunit K,hlen,hdir]
  · obtain ⟨ρ,a,b,hρ,hρ1,hlim,hab,ha,hb,heS,hoS,hmix⟩ := moving
    let F := fun w : I → ℝ => ∑ i, (w i : ℂ) • v i
    have hF : Continuous F := continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp (continuous_apply i)).smul continuous_const
    have normlim : Tendsto (fun k => ‖r (k+1)‖/‖r k‖) atTop (𝓝 ρ) := by simpa only [← hratio] using hlim
    have bounded k : ‖r (k+1)‖ ≤ ρ*‖r k‖ := by
      apply (div_le_iff₀ (hnorm _)).mp
      apply le_of_tendsto_of_tendsto tendsto_const_nhds normlim
      have hmono := (Hermitian.energy_limit (fun k i => sq_nonneg (y k i)) run.unit run.minimum run.positive run.weight_step).1
      exact (eventually_ge_atTop k).mono fun j hj => by
        change ‖r (k+1)‖/‖r k‖ ≤ ‖r (j+1)‖/‖r j‖
        rw [← hratio k,← hratio j]; exact Real.sqrt_le_sqrt (hmono hj)
    have rate k : ‖r k‖ ≤ ρ^k*‖r 0‖ := by
      induction k with
      | zero => simp
      | succ k ih => exact (bounded _).trans (by simpa [pow_succ',mul_assoc] using mul_le_mul_of_nonneg_left ih hρ.le)
    have phase {g : ℕ → ℕ} {w : I → ℝ} (h : Tendsto (y ∘ g) atTop (𝓝 w)) :
        Tendsto (fun k => unitVector (r (g k))) atTop (𝓝 (F w)) ∧
        support A hA (F w) = ↑(Hermitian.activeValues t (fun i => w i^2)) := by
      have hh : Tendsto (fun k => unitVector (r (g k))) atTop (𝓝 (F w)) := by
        simpa only [rebuild,Function.comp_def,F] using hF.continuousAt.tendsto.comp h
      have project (i : I) : projection A hA.isStarNormal i.val (F w) = (w i : ℂ) • v i := by
        have h₁ := (projection A hA.isStarNormal i.val).continuous.continuousAt.tendsto.comp hh
        have h₂ := (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_pi_nhds.mp h i)).smul
          (tendsto_const_nhds (x:=v i))
        apply tendsto_nhds_unique h₁
        apply h₂.congr
        intro k
        simp [unitVector,rec,smul_smul,Complex.ofReal_mul,(hnorm _).ne']
      have lost (z : spectrum ℂ A) (hz : projection A hA.isStarNormal z (r 0)=0) :
          projection A hA.isStarNormal z (F w)=0 := by
        have hzero (j) : projection A hA.isStarNormal z (r j)=0 := by
          induction j with
          | zero => exact hz
          | succ j ih =>
            change (resolution A hA.isStarNormal).proj z _=_
            rw [(hr j).2.2.2,(resolution A hA.isStarNormal).proj_polynomial]; simp [ih,resolution]
        apply tendsto_nhds_unique ((projection A hA.isStarNormal z).continuous.continuousAt.tendsto.comp hh)
        simpa [Function.comp_def,unitVector,hzero] using (tendsto_const_nhds (x:=(0:E)) (f:=atTop (α:=ℕ)))
      refine ⟨hh,Set.ext fun x => ?_⟩
      constructor
      · rintro ⟨z,hz,hnz⟩
        let i : I := ⟨z,fun h => hnz (lost z h)⟩
        refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨by simp,sq_pos_of_ne_zero fun hi => hnz ?_⟩,hz⟩
        change projection A hA.isStarNormal i.val (F w)=0; rw [project,hi]; simp
      · intro hx'
        obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hx'
        refine ⟨i.val,hix,?_⟩
        rw [project]
        have hpos := (Finset.mem_filter.mp hi).2
        exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (fun h => by simp [h] at hpos))
          (fun h => by simpa [h] using hv i)
    obtain ⟨he',hes⟩ := phase (g:=fun k => 2*k) he
    obtain ⟨ho',hos⟩ := phase (g:=fun k => 2*k+1) ho
    refine Or.inr ⟨ρ,a,b,F ye,F yo,hρ,hρ1,normlim,rate,hab,he',ho',?_,?_,hper ▸ ha,hper ▸ hb,hper ▸ hmix⟩
    · simpa [heS] using hes
    · simpa [hoS] using hos

end ForsytheKrylov.OnePhysical
