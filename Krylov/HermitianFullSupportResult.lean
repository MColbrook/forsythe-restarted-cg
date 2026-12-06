module
public import Krylov.HermitianFullSupportContract
public import Krylov.HermitianLog
@[expose] public section
noncomputable section
open Filter Polynomial
open scoped Topology BigOperators
namespace ForsytheKrylov.Hermitian

theorem fullSupportExclusion : HermitianContract.FullSupportExclusion := by
  intro I _ s x w p hx hx0 nn unit opt H pos up h Q hh hH hQ seq W hs hW hcard i hp
  classical
  let y : ℕ → I → ℝ := Nat.rec (motive:=fun _ ↦ I → ℝ) (fun i ↦ Real.sqrt (w 0 i))
    (fun k v i ↦ (p k).eval (x i)*v i/Real.sqrt (H k))
  have sq (k i) : y k i^2=w k i := by
    induction k with
    | zero => exact Real.sq_sqrt (nn 0 i)
    | succ k ih =>
      change ((p k).eval (x i)*y k i/Real.sqrt (H k))^2=w (k+1) i
      rw [div_pow,mul_pow,ih,Real.sq_sqrt (pos k).le,up,mul_comm]
  have wy k : weights y k=w k := funext (sq k)
  have run : SignedRun s x y p :=
    ⟨fun k ↦ by simpa only [sq] using unit k,
      fun k ↦ wy k ▸ opt k,fun k ↦ wy k ▸ pos k,
      fun k i ↦ by rw [wy]; rfl⟩
  have extract : ∃ (t : ℕ → ℕ) (b : ℕ), StrictMono t ∧ ∀ k, seq (t k)%2=b := by
    by_cases even : ∃ᶠ k in atTop,seq k%2=0
    · obtain ⟨t,ht,hp⟩ := extraction_of_frequently_atTop even
      exact ⟨t,0,ht,hp⟩
    · have odd : ∃ᶠ k in atTop,seq k%2=1 := ((not_frequently.mp even).mono (fun k hk ↦ by omega)).frequently
      obtain ⟨t,ht,hp⟩ := extraction_of_frequently_atTop odd
      exact ⟨t,1,ht,hp⟩
  obtain ⟨t,b,ht,par⟩ := extract
  let j k := seq (t k)/2
  have eq k : seq (t k)=2*j k+b := by dsimp [j]; have := par k; omega
  have sj : StrictMono j := fun k l hkl ↦ by
    have h := hs (ht hkl)
    rw [eq k,eq l] at h; omega
  have lim : Tendsto (fun k ↦ weights y (2*j k+b)) atTop (𝓝 W) :=
    (hW.comp ht.tendsto_atTop).congr (fun k ↦ by simp only [Function.comp_apply,wy,eq])
  have every (k) : 0<w k i := by
    by_contra! hbad
    have van (l) : w (k+l) i=0 := by
      induction l with
      | zero => simpa using le_antisymm hbad (nn k i)
      | succ l ih => rw [show k+(l+1)=(k+l)+1 by omega,up,ih,zero_mul,zero_div]
    obtain ⟨u,hu,uk⟩ := (hp.and (eventually_ge_atTop k)).exists
    exact hu.ne' (by simpa only [Nat.add_sub_of_le uk] using van (u-k))
  have henergy : Tendsto (fun k ↦ energy x (weights y k) (p k)) atTop (𝓝 h) := by
    simp only [wy]
    exact hH
  apply full_support_no_negative hx hx0 run hh henergy hQ sj lim
    (by simpa only [activeValues,Finset.card_image_of_injective _ hx] using hcard) i
  simpa only [wy] using every

#print axioms fullSupportExclusion
end ForsytheKrylov.Hermitian
