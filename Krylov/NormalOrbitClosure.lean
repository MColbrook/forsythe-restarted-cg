module
public import Krylov.NormalOrbitContract
public import Krylov.NormalSpectral
/-! # Powers of the unitary phase operator for a minimal-residual orbit

Compactness of the finite product of phase circles gives simultaneous
return to the identity in operator norm. Hence every point of each
parity orbit is a subsequential limit of later iterates.
-/
@[expose] public section
noncomputable section
open Filter Topology Polynomial Set
open scoped BigOperators ComplexConjugate
namespace ForsytheKrylov.NormalOrbit
open NormalSpectral
attribute [local instance] NormalSpectral.finiteSpectrum NormalSpectral.finiteActive

theorem unitaryOrbit : NormalOrbitContract.UnitaryOrbit := by
  classical
  intro E _ _ _ _ A hA hunit s hs r p hr hc
  let y := fun k => NormalProjection.unitVector (r k)
  let J := Active A hA (r 0)
  let x : J → ℂ := eigenvalue A hA (r 0)
  let L := Normal.cardinal x
  have hne (i : J) : L i≠0 := Normal.cardinal_ne_zero x (Subtype.val_injective.comp Subtype.val_injective)
    (fun j h => (spectrum.zero_notMem ℂ hunit) (h ▸ j.val.property)) i
  let phase (i : J) : Circle := ⟨Normal.phase (L i),mem_sphere_zero_iff_norm.mpr (Normal.norm_phase _ (hne i))⟩
  let ω := fun z : spectrum ℂ A => if h : projection A hA z (r 0)≠0 then phase ⟨z,h⟩ else 1
  let F : C(spectrum ℂ A,ℂ) := ⟨fun z => (ω z : ℂ),continuous_of_discreteTopology⟩
  let V := cfcHom hA F
  let P := resolution A hA
  have left : star F*F=1 := by
    ext z; change conj (ω z : ℂ)*(ω z : ℂ)=1
    rw [←Circle.coe_inv_eq_conj,←Circle.coe_mul,inv_mul_cancel]; rfl
  have right : F*star F=1 := by rw [mul_comm,left]
  have hu : V∈unitary (E →L[ℂ] E) := Unitary.mem_iff.mpr ⟨by
    simpa only [V,map_star,map_mul,map_one] using congrArg (cfcHom hA) left,by
    simpa only [V,map_star,map_mul,map_one] using congrArg (cfcHom hA) right⟩
  have hVF (z : spectrum ℂ A) : V*projection A hA z=(ω z : ℂ) • projection A hA z := by
    have hF : F*atom z=(ω z : ℂ) • atom z := by ext w; by_cases hw : w=z <;> simp [F,atom,hw]
    simpa only [V,projection,map_mul,map_smul] using congrArg (cfcHom hA) hF
  have hProj (z : spectrum ℂ A) (u : E) : V (projection A hA z u)=(ω z : ℂ) • projection A hA z u :=
    congrArg (fun T : E →L[ℂ] E => T u) (hVF z)
  have hdeact (z : spectrum ℂ A) (hz : projection A hA z (r 0)=0) (k : ℕ) : projection A hA z (r k)=0 := by
    induction k with
    | zero => exact hz
    | succ k ih =>
      change P.proj z (r (k+1))=0
      rw [(hr k).2.2.2,P.proj_polynomial,show P.proj z (r k)=0 from ih,smul_zero]
  have hTwo := (normal_operator_law A hA hunit s hs r p hr hc).1
  have hcomp (k) (z : spectrum ℂ A) : projection A hA z (y (k+2))=(ω z : ℂ) • projection A hA z (y k) := by
    by_cases hz : projection A hA z (r 0)≠0
    · exact (hTwo k ⟨z,hz⟩).2.trans (by simp [ω,hz,phase,x,L,y])
    · simp [y,NormalProjection.unitVector,hdeact z (not_ne_iff.mp hz)]
  have hstep k : y (k+2)=V (y k) := by
    calc
      _ = ∑ z, P.proj z (y (k+2)) := (P.sum_proj _).symm
      _ = ∑ z, V (P.proj z (y k)) := Finset.sum_congr rfl fun z _ => (hcomp k z).trans (hProj z _).symm
      _ = V (y k) := by rw [←map_sum,P.sum_proj]
  have horbit j : ∀ k : ℕ, y (2*k+j)=(V^k) (y j) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [show 2*(k+1)+j=(2*k+j)+2 by omega,hstep,ih,pow_succ',ContinuousLinearMap.mul_apply]
  let B := fun t : spectrum ℂ A → Circle => ∑ z, (t z : ℂ) • projection A hA z
  have hB : Continuous B := by
    unfold B
    apply continuous_finsetSum; intro z _; fun_prop
  have hid : B 1=1 := by
    ext u
    simpa only [B,Pi.one_apply,Circle.coe_one,one_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.one_apply] using (show (∑ z,projection A hA z u)=u from P.sum_proj u)
  have hpow : ∀ k : ℕ,B (ω^k)=V^k := by
    intro k; induction k with
    | zero => simpa only [pow_zero] using hid
    | succ k ih =>
      rw [pow_succ' V,←ih]
      change (∑ z, _ • projection A hA z)=V*(∑ z, _ • projection A hA z)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _
      rw [mul_smul_comm,hVF,smul_smul]
      simp [Pi.pow_apply,Circle.coe_pow,pow_succ]
  obtain ⟨φ,hφ,hφt⟩ := (mapClusterPt_one_atTop_pow ω).tendsto_subseq
  have hreturn : Tendsto (fun k => V^(φ k)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,hpow,hid] using (hB.tendsto 1).comp hφt
  refine ⟨V,(Unitary.mem_iff.mp hu).1,(Unitary.mem_iff.mp hu).2,?_,⟨φ,hφ,hreturn⟩,?_⟩
  · intro i u
    have hi : projection A hA i.val (r 0)≠0 := i.property
    apply (hProj i.val u).trans
    dsimp only [ω]
    split <;> rename_i h
    · rfl
    · exact (h hi).elim
  · intro j
    refine ⟨horbit j,?_,?_⟩
    · intro k
      change dist (y (2*(k+1)+j)) (y (2*k+j))=dist (V (y j)) (y j)
      rw [horbit,horbit,pow_succ,ContinuousLinearMap.mul_apply,dist_eq_norm,dist_eq_norm,←map_sub]
      exact ContinuousLinearMap.norm_map_of_mem_unitary (Submonoid.pow_mem _ hu k) _
    · let g := fun k : ℕ => (V^k) (y j)
      have recurrent (m : ℕ) : MapClusterPt (g m) atTop g := by
        have ht := ((ContinuousLinearMap.apply ℂ E (g m)).continuous.tendsto (1 : E →L[ℂ] E)).comp hreturn
        change Tendsto (fun n => (V^(φ n)) (g m)) atTop (𝓝 (g m)) at ht
        have hv : Tendsto (g ∘ (fun k => φ k+m)) atTop (𝓝 (g m)) := by
          simpa only [g,Function.comp_def,pow_add,ContinuousLinearMap.mul_apply,ContinuousLinearMap.one_apply] using ht
        exact MapClusterPt.of_comp ((tendsto_add_atTop_nat m).comp hφ.tendsto_atTop) hv.mapClusterPt
      change {z | ∃ ψ : ℕ → ℕ,StrictMono ψ ∧ Tendsto (fun n => y (2*ψ n+j)) atTop (𝓝 z)}=closure (range g)
      simp only [horbit]
      have sets : {z | ∃ ψ : ℕ → ℕ,StrictMono ψ ∧ Tendsto (fun n => g (ψ n)) atTop (𝓝 z)}={z | MapClusterPt z atTop g} := by
        ext u; constructor
        · rintro ⟨ψ,hψ,ht⟩; exact MapClusterPt.of_comp hψ.tendsto_atTop ht.mapClusterPt
        · intro h; exact h.tendsto_subseq
      change {z | ∃ ψ : ℕ → ℕ,StrictMono ψ ∧ Tendsto (fun n => g (ψ n)) atTop (𝓝 z)}=_
      rw [sets]
      exact Set.Subset.antisymm (fun _ h => isClosed_closure.mem_of_mapClusterPt h
        (Eventually.of_forall fun k => subset_closure (mem_range_self k)))
        (closure_minimal (fun _ ⟨m,hm⟩ => hm ▸ recurrent m) isClosed_setOfPred_clusterPt)

end ForsytheKrylov.NormalOrbit
