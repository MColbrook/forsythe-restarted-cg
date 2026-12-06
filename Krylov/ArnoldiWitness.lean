module
public import Krylov.ArnoldiPhysical
public import Krylov.HermitianDimension

/-! # Sharp examples of symmetric restarted Arnoldi in every prescribed order -/
@[expose] public section
noncomputable section
open Polynomial Filter ProofProject
open scoped BigOperators Topology
namespace ForsytheKrylov.Arnoldi
open Hermitian (energy)

theorem orthogonal_monic_minimum {ι : Type*} [Fintype ι] {s : ℕ} {x w : ι → ℝ} {P : ℝ[X]}
    (hw : ∀ i, 0 ≤ w i) (hm : P.Monic) (hd : P.natDegree = s)
    (horth : ∀ q : ℝ[X], q.degree < s → ∑ i, w i*P.eval (x i)*q.eval (x i) = 0) :
    monicMinimum s x w P := by
  refine ⟨hm,hd,?_⟩
  intro q hq hqd
  have hdiff : (q-P).degree < s := by
    have h : q.degree=P.degree := by rw [degree_eq_natDegree hq.ne_zero,degree_eq_natDegree hm.ne_zero,hqd,hd]
    have hc : q.leadingCoeff=P.leadingCoeff := hq.trans hm.symm
    simpa only [degree_eq_natDegree hq.ne_zero,hqd] using degree_sub_lt_left h hq.ne_zero hc
  have ho := horth (q-P) hdiff
  have identity : energy x w q = energy x w P + energy x w (q-P) +
      2*∑ i, w i*P.eval (x i)*(q-P).eval (x i) := by
    simp only [energy,eval_sub,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [identity,ho,mul_zero,add_zero]
  exact le_add_of_nonneg_right (Hermitian.energy_nonneg hw _)

theorem monic_orbit_of_data {s : ℕ} (d : SquaredWeightPolynomialCounterexampleData s) :
    ∃ (y : ℕ → Fin (s+4) → ℝ) (P : ℕ → ℝ[X]), MonicRun s d.lam y P ∧
      ¬ ∃ v, Tendsto (fun k ↦ y (2*k)) atTop (𝓝 v) := by
  let p := d.polynomial
  let w := d.weight
  let x := d.lam
  have ho (k : ℕ) (q : ℝ[X]) (hq : q.degree < s) :
      ∑ i, w k i*(p k).eval (x i)*q.eval (x i) = 0 := by
    by_cases hq0 : q=0
    · simp [hq0]
    have hcoef := (natDegree_lt_iff_degree_lt hq0).mpr hq
    simp_rw [q.eval_eq_sum_range' hcoef,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j hj
    have hh := d.galerkin k ⟨j,Finset.mem_range.mp hj⟩
    calc
      _ = q.coeff j * (∑ i, d.weight k i*(d.polynomial k).eval (d.lam i)*(d.lam i)^j) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp [x,w,p]; ring
      _ = 0 := by rw [hh,mul_zero]
  have pnon k : p k ≠ 0 := fun h ↦ one_ne_zero
    ((d.polynomial_zero k).symm.trans (by change (p k).eval 0 = 0; rw [h,eval_zero]))
  have deg k : (p k).natDegree = s := by
    apply le_antisymm (d.polynomial_degree k)
    by_contra! hn
    have h := ho k (p k) ((natDegree_lt_iff_degree_lt (pnon k)).mp hn)
    have he : energy x (w k) (p k)=0 := by simpa [energy,pow_two,mul_assoc] using h
    exact (d.energy_pos k).ne' he
  let c k := (p k).leadingCoeff⁻¹
  let P k := C (c k)*(p k)
  have hc k : c k ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr (pnon k))
  have hP k : (P k).Monic := by
    change (C (p k).leadingCoeff⁻¹*(p k)).leadingCoeff=1
    simp [leadingCoeff_mul,pnon]
  have hd k : (P k).natDegree=s := by rw [show P k=C (c k)*(p k) from rfl,natDegree_C_mul (hc k),deg]
  have hmin k : monicMinimum s x (w k) (P k) := by
    apply orthogonal_monic_minimum (d.weight_nonneg k) (hP k) (hd k)
    intro q hq
    have hh := ho k q hq
    simp only [P,eval_mul,eval_C]
    calc
      _ = c k*∑ i, w k i*(p k).eval (x i)*q.eval (x i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := by rw [hh,mul_zero]
  have henergy k : energy x (w k) (P k) = (c k)^2*energy x (w k) (p k) := by
    simp only [P,energy,eval_mul,eval_C,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have hp k : 0 < energy x (w k) (P k) := henergy k ▸ mul_pos (sq_pos_of_ne_zero (hc k)) (d.energy_pos k)
  let y : ℕ → Fin (s+4) → ℝ := Nat.rec (fun i ↦ Real.sqrt (w 0 i))
    (fun k v i ↦ (P k).eval (x i)*v i/Real.sqrt (energy x (w k) (P k)))
  have hs (k i) : y (k+1) i = (P k).eval (x i)*y k i/Real.sqrt (energy x (w k) (P k)) := rfl
  have hsq (k i) : y k i^2 = w k i := by
    induction k with
    | zero => exact Real.sq_sqrt (d.weight_nonneg 0 i)
    | succ k ih =>
      rw [hs,div_pow,mul_pow,ih,Real.sq_sqrt (hp k).le,henergy]
      change (C (c k)*(p k)).eval (x i)^2*w k i/((c k)^2*energy x (w k) (p k)) = w (k+1) i
      rw [eval_mul,eval_C,show w (k+1) i = w k i*(p k).eval (x i)^2/energy x (w k) (p k) from d.weight_step k i]
      field_simp [hc k,(d.energy_pos k).ne']
  have hw k : (fun i ↦ y k i^2) = w k := funext fun i ↦ hsq k i
  refine ⟨y,P,⟨fun k ↦ by simp only [hsq]; exact d.weight_sum k,fun k ↦ (hw k).symm ▸ hmin k,
    fun k ↦ (hw k).symm ▸ hp k,fun k i ↦ (hw k).symm ▸ hs k i⟩,?_⟩
  rintro ⟨v,hv⟩
  exact d.even_weight_nonconvergent ⟨fun i ↦ v i^2,tendsto_pi_nhds.mpr (fun i ↦ by
    simpa only [hsq] using (tendsto_pi_nhds.mp hv i).pow 2)⟩

theorem MonicRun.pad {s n : ℕ} {x : Fin n → ℝ} {y : ℕ → Fin n → ℝ}
    {P : ℕ → ℝ[X]} (r : MonicRun s x y P) (m : ℕ) :
    MonicRun s (Fin.append x (fun _ : Fin m ↦ 0))
      (fun k ↦ Fin.append (y k) (fun _ : Fin m ↦ 0)) P := by
  let t := Fin.append x (fun _ : Fin m ↦ 0)
  let v k := Fin.append (y k) (fun _ : Fin m ↦ 0)
  have he k (q : ℝ[X]) : energy t (fun i ↦ v k i^2) q = energy x (fun i ↦ y k i^2) q := by
    unfold energy; rw [Fin.sum_univ_add]; simp [t,v]
  change MonicRun s t v P
  refine ⟨fun k ↦ by rw [Fin.sum_univ_add]; simp [v,r.unit k],fun k ↦ ⟨(r.minimum k).1,(r.minimum k).2.1,?_⟩,
    fun k ↦ (he k _).symm ▸ r.positive k,?_⟩
  · intro q hq hd; rw [he,he]; exact (r.minimum k).2.2 q hq hd
  · intro k i; rw [he]
    induction i using Fin.addCases with
    | left i => simpa [t,v] using r.step k i
    | right i => simp [t,v]

private theorem diagonal_action {n : ℕ} (x v : Fin n → ℝ) (P : ℝ[X]) (i) :
    ArnoldiSymmetricContract.act (Matrix.diagonal x) P v i = P.eval (x i)*v i := by
  simp only [ArnoldiSymmetricContract.act,Finset.sum_apply,Pi.smul_apply,Matrix.diagonal_pow,
    Matrix.mulVec_diagonal,Pi.pow_apply,smul_eq_mul]
  rw [P.eval_eq_sum_range' (Nat.lt_succ_self _) _,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _; ring

theorem diagonal_run {n s : ℕ} {x : Fin n → ℝ} {y : ℕ → Fin n → ℝ} {P : ℕ → ℝ[X]}
    (r : MonicRun s x y P) (cross : Bool) : ArnoldiSymmetricContract.run s cross (Matrix.diagonal x) y P := by
  have he k (q : ℝ[X]) :
      ArnoldiSymmetricContract.length (ArnoldiSymmetricContract.act (Matrix.diagonal x) q (y k)) =
      Real.sqrt (energy x (fun i ↦ y k i^2) q) := by
    unfold ArnoldiSymmetricContract.length energy
    congr 1; apply Finset.sum_congr rfl; intro i _
    rw [diagonal_action]; ring
  refine ⟨by simp [ArnoldiSymmetricContract.length,r.unit],?_⟩
  intro k _
  have ht : (Matrix.diagonal x).transpose=Matrix.diagonal x := Matrix.isSymm_diagonal x
  simp only [ht,ite_self]
  refine ⟨(r.minimum k).1,(r.minimum k).2.1,?_,?_⟩
  · intro q hq hd; rw [he,he]; exact Real.sqrt_le_sqrt ((r.minimum k).2.2 q hq hd)
  · funext i; rw [r.step k i,he]; change _ = _ * (ArnoldiSymmetricContract.act (Matrix.diagonal x) (P k) (y k)) i
    rw [diagonal_action]; ring

theorem witness {s n : ℕ} (hs : 4 ≤ s) (hn : s+4 ≤ n) (cross : Bool) :
    ∃ (A : ArnoldiSymmetricContract.Mat n) (v : ℕ → ArnoldiSymmetricContract.Vec n) (P : ℕ → ℝ[X]),
      A.IsSymm ∧ ArnoldiSymmetricContract.run s cross A v P ∧ ArnoldiSymmetricContract.bad v := by
  obtain ⟨d⟩ := Hermitian.exists_weight_data hs
  obtain ⟨y,P,ry,hy⟩ := monic_orbit_of_data d
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  let t := Fin.append d.lam (fun _ : Fin m ↦ 0)
  let v := fun k ↦ Fin.append (y k) (fun _ : Fin m ↦ 0)
  have rv : MonicRun s t v P := ry.pad m
  refine ⟨Matrix.diagonal t,v,P,Matrix.isSymm_diagonal _,diagonal_run rv cross,?_,?_⟩
  · intro k h; have hu := rv.unit k; simp [h] at hu
  · rintro ⟨w,hw⟩
    exact hy ⟨fun i ↦ w (Fin.castAdd m i),tendsto_pi_nhds.mpr (fun i ↦ by
      simpa [v] using tendsto_pi_nhds.mp hw (Fin.castAdd m i))⟩

theorem symmetricClassification : ArnoldiSymmetricContract.Classification := by
  intro n s cross hs
  refine ⟨fun A v P hA hr h ↦ matrix_good hs hA hr (h.imp_right Or.inl),⟨?_,fun ⟨a,b⟩ ↦ witness a b cross⟩⟩
  rintro ⟨A,v,P,hA,hr,hnever,hbad⟩
  by_contra! h
  have outside : s ≤ 3 ∨ n ≤ s+3 := by omega
  rcases matrix_good hs hA hr (outside.imp_right Or.inr) with ⟨k,hk⟩ | hpar
  · exact hnever k hk
  · exact hbad (by simpa using hpar 0)

end ForsytheKrylov.Arnoldi
