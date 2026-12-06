module
public import Krylov.SignedODEContract
public import Krylov.MixedHopfOrbit

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed
open Quartic Filter
open scoped Topology

theorem force_eq (ins : ℕ → ℝ) (z : Fin 3 → ℝ) : physicalForce ins z=SignedODEContract.reduced ins z := by
  funext i
  have ax : physicalX ins z = SignedODEContract.column ins 0 (ins 0+z 0)*((c 0).eval ins*Real.exp (z 1))+
      SignedODEContract.column ins 1 (ins 0+z 0)*((c 1).eval ins*Real.exp (z 2)) := by
    simp [physicalX,SignedODEContract.column,forceColumn,SignedODEContract.product,productAt,mul_assoc]
  have ext' (j : Fin 2) : externalX ins j z =
      (m j.val 0).eval ins*((c 0).eval ins*Real.exp (z 1))+(m j.val 1).eval ins*((c 1).eval ins*Real.exp (z 2)) := by
    simp [externalX,mul_assoc]
  fin_cases i <;> simp [physicalForce,SignedODEContract.reduced,ax,ext']

theorem quarticPeriodic : SignedODEContract.QuarticPeriodic := by
  obtain ⟨a,q,g,ha,hq,gv,ga,hbal,orbit⟩ := signed_quartic_periodic
  let u := fun t i => branch true i t
  let v := fun t i => branch false i t
  refine ⟨a,q,g,u,v,ha,hq,gv,ga,?_,?_,?_⟩
  · filter_upwards [nearby_inputs ha hq g ga.continuousAt gv,hbal] with t boxed bal
    have qb : Holds wholeInputs[1]! t := boxed 1 (by decide)
    have ord (b : Bool) : StrictMono (fun i => branch b i t) := by
      intro i j hij
      have gap : ((boxAt wholeInputs b i).hi:ℝ)<(boxAt wholeInputs b j).lo := by exact_mod_cast wholeOrdered b i j hij
      exact lt_of_mul_lt_mul_right ((branch_spec _ qb b i).1.2.trans_lt (gap.trans_le (branch_spec _ qb b j).1.1)) (by norm_num [scale])
    exact ⟨ord true,ord false,fun i => (branch_spec _ qb true i).2,fun i => (branch_spec _ qb false i).2,bal⟩
  · obtain ⟨h,_,_,h',_⟩ := KrylovAnalysis.quarticValues _ (contained ha hq)
    exact ⟨lt_trans (by norm_num) h,lt_trans h' (by norm_num)⟩
  · intro K hk U V hu hv
    obtain ⟨μ,hm,T,hT,y,hper,hder,hne⟩ := orbit K hk U V hu hv
    refine ⟨μ,hm,T,hT,y,hper,fun t => ⟨(hder t).1,?_⟩,hne⟩
    convert (hder t).2 using 1
    unfold SignedODEContract.field secondOrder combine
    rw [force_eq]
    rfl

#print axioms quarticPeriodic
end KrylovAnalysis.Mixed
