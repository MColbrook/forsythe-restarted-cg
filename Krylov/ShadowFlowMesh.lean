module
public import Krylov.ShadowFlowBlock
public import Krylov.ShadowMesh
public import RestartedCG.HarmonicPeriodBlockEstimates

@[expose] public section
noncomputable section
open Set
open scoped Topology BigOperators
namespace KrylovAnalysis.FlowComparison
open ForsytheCG
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Harmonic mesh with rounded block endpoints. The estimate holds
uniformly on K, for both the exact map and its derivative at each
initial point of K. The bound and mesh threshold are independent of
the block number and starting index. -/
theorem flowBlock (U : Set E) (G : E → E) (F : ℕ → E → E) (Φ : ℝ → E → E)
    (K : Set E) (T β r M : ℝ) (hU : IsOpen U) (hT : 0<T) (hβ : 0<β) (hβ1 : β≤1)
    (hr : 0<r) (hM : 1≤M) (tube : Tube U G Φ K (T+1) r M) (hf : Consistency U G F β) :
    ∃ (A : ℝ) (N₀ : ℕ), 0<A ∧ 1≤N₀ ∧ ∀ N≥N₀, ∀ j : ℕ,
      let b := fun i : ℕ ↦ ⌊(N : ℝ)*Real.exp ((i : ℝ)*T)⌋₊
      let m := b j
      let f := indexedComposition F m (b (j+1)-m)
      ∀ x∈K, DifferentiableAt ℝ f x ∧ ‖f x-Φ T x‖ ≤ A*((m:ℝ)⁻¹)^β ∧
        ‖fderiv ℝ f x-fderiv ℝ (Φ T) x‖ ≤ A*((m:ℝ)⁻¹)^β := by
  obtain ⟨C,hC,nc,_,hF⟩ := hf
  let H := T+1
  have hH : 0<H := by dsimp [H]; linarith
  have mp : 0<M := zero_lt_one.trans_le hM
  let L := (C*M+M)*H*Real.exp (M*H)
  have lp : 0<L := by dsimp [L]; positivity
  obtain ⟨nt,ht⟩ := tailSmall hβ (div_pos hr lp)
  obtain ⟨ng,hg⟩ := exists_nat_ge (1/(Real.exp T-1))
  let N₀ := max (max 2 nc) (max nt ng)
  have c0 : nc≤N₀ := (le_max_right 2 nc).trans (le_max_left _ _)
  have t0 : nt≤N₀ := (le_max_left nt ng).trans (le_max_right _ _)
  have g0 : ng≤N₀ := (le_max_right nt ng).trans (le_max_right _ _)
  have n0 : 2≤N₀ := (le_max_left 2 nc).trans (le_max_left _ _)
  refine ⟨L+2*M,N₀,by positivity,by omega,?_⟩
  intro N hN j b m f
  let l := b (j+1)-m
  let h i := ((m+i : ℕ) : ℝ)⁻¹
  let R := ((m : ℝ)⁻¹)^β
  have expT : 0<Real.exp T-1 := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr hT)
  have gap : 1≤(N:ℝ)*(Real.exp T-1) := (div_le_iff₀ expT).mp (hg.trans (by exact_mod_cast (g0.trans hN)))
  have ert : Real.exp (-T)<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
  let ρ := (Real.exp (-T)+1)/2
  obtain ⟨mn,invM,_,cl,_,clock,te⟩ := harmonicPeriodBlockEstimates N T ρ (n0.trans hN) hT
    (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith) gap j
  change N ≤ m at mn
  change 0≤(m:ℝ)⁻¹ ∧ (m:ℝ)⁻¹≤1 at invM
  change ∀ i,0≤h i ∧ h i≤(m:ℝ)⁻¹ at cl
  change eulerBlockTime h l≤H at clock
  change |eulerBlockTime h l-T|≤2*(m:ℝ)⁻¹ at te
  have Rn : 0≤R := Real.rpow_nonneg invM.1 _
  have Rle := inv_le_power invM.1 invM.2 hβ.le hβ1
  have size : L*R≤r := by
    rw [mul_comm]
    exact (le_div_iff₀ lp).mp (ht m ((t0.trans hN).trans mn))
  have eq : (C*M+M)*R*H*Real.exp (M*H)=L*R := by dsimp [L]; ring
  have step i (_ : i<l) : 0≤h i ∧ h i≤R := ⟨(cl i).1,(cl i).2.trans Rle⟩
  have data i (_ : i<l) := hF (m+i) (((c0.trans hN).trans mn).trans (Nat.le_add_right _ _))
  have block := finite_block U G Φ K H r M tube hU hM F h m l C R hC Rn step clock (fun i hi ↦ by
    have it := data i hi
    refine ⟨it.1,fun z hz ↦ ?_⟩
    have d := it.2 z hz
    have power : h i^β≤R := Real.rpow_le_rpow (cl i).1 (cl i).2 hβ.le
    have bnd : C*(h i^β*h i)≤C*(R*h i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right power (cl i).1) hC
    exact ⟨d.1.trans bnd,d.2.trans bnd⟩) (eq ▸ size)
  intro x hx
  have hb := block x hx
  have htup : eulerBlockTime h l∈Icc (0:ℝ) H :=
    ⟨Finset.sum_nonneg (fun i _ ↦ (cl i).1),clock⟩
  have time := (tube.time x hx _ htup T ⟨hT.le,by linarith⟩).trans
    (mul_le_mul_of_nonneg_left te mp.le)
  have tdist : ‖(f x,fderiv ℝ f x)-curve Φ T x‖≤(L+2*M)*R :=
    (norm_sub_le_norm_sub_add_norm_sub _ (curve Φ (eulerBlockTime h l) x) _).trans
      ((add_le_add (hb.2.trans_eq eq) time).trans (by nlinarith only [mul_le_mul_of_nonneg_left Rle mp.le]))
  rw [Prod.norm_def,max_le_iff] at tdist
  exact ⟨hb.1,tdist⟩

end KrylovAnalysis.FlowComparison
