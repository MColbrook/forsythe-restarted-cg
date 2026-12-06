module
public import Krylov.HermitianLimits
public import ProofProject.AsymptoticFinite

/-! # Parity convergence when every limiting support is minimal

Each active eigenspace contributes one real coordinate along the initial projection. This
retains the sign of each coordinate as well as its weight. The compactness argument on the
unit sphere is due to Colbrook, Stepaniants and Townsend.
-/
@[expose] public section
noncomputable section
open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace ForsytheKrylov.Hermitian
variable {ι : Type*} [Fintype ι]

def weights (y : ℕ → ι → ℝ) (k : ℕ) (i : ι) := y k i ^ 2

structure SignedRun (s : ℕ) (x : ι → ℝ) (y : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) : Prop where
  unit : ∀ k, ∑ i, y k i^2 = 1
  minimum : ∀ k, minimizes s x (weights y k) (p k)
  positive : ∀ k, 0 < energy x (weights y k) (p k)
  step : ∀ k i, y (k+1) i = (p k).eval (x i)*y k i/Real.sqrt (energy x (weights y k) (p k))

theorem SignedRun.weight_step {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (r : SignedRun s x y p) (k i) :
    weights y (k+1) i = weights y k i*(p k).eval (x i)^2/energy x (weights y k) (p k) := by
  unfold weights
  rw [r.step,div_pow,mul_pow,Real.sq_sqrt (r.positive k).le,mul_comm]
  rfl

/-- The residual normal equations reproduce evaluation at zero against
every test polynomial of degree at most the restart length. -/
theorem evaluation_identity {s : ℕ} {x w : ι → ℝ} {p : ℝ[X]}
    (hp : minimizes s x w p) (q : ℝ[X]) (hq : q.natDegree ≤ s) :
    (∑ i, w i * p.eval (x i) * q.eval (x i)) = energy x w p * q.eval 0 := by
  have ho := orthogonality hp (v := q-C (q.eval 0)*p) (by simp [hp.1.1])
    ((natDegree_sub_le _ _).trans (max_le hq ((natDegree_C_mul_le _ _).trans hp.1.2)))
  apply sub_eq_zero.mp
  rw [energy,Finset.sum_mul,← Finset.sum_sub_distrib]
  convert ho using 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [eval_sub,eval_mul,eval_C]
  ring

theorem SignedRun.angle {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (r : SignedRun s x y p) (k : ℕ) :
    let H := fun k ↦ energy x (weights y k) (p k)
    (∑ i, y (k+2) i*y k i) = H k / (Real.sqrt (H k)*Real.sqrt (H (k+1))) := by
  intro H
  have hmean := (variance_identity (r.unit k) (r.minimum k) (r.minimum (k+1)).1 (r.positive k).ne').1
  calc
    _ = (∑ i, weights y k i * ((p k).eval (x i)*(p (k+1)).eval (x i))) /
        (Real.sqrt (H k)*Real.sqrt (H (k+1))) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [r.step (k+1),r.step k]
      dsimp only [weights, H]
      ring
    _ = _ := congrArg (fun a ↦ a/(Real.sqrt (H k)*Real.sqrt (H (k+1)))) hmean

theorem SignedRun.two_step_dist {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (r : SignedRun s x y p) : Tendsto (fun k ↦ dist (y (k+2)) (y k)) atTop (𝓝 0) := by
  let H := fun k ↦ energy x (weights y k) (p k)
  obtain ⟨_,h,hh,_,hHt⟩ := energy_limit (fun k i ↦ sq_nonneg _) r.unit r.minimum r.positive r.weight_step
  have ht : Tendsto H atTop (𝓝 h) := hHt
  have hangle : Tendsto (fun k ↦ ∑ i, y (k+2) i*y k i) atTop (𝓝 1) := by
    have hnext := ht.comp (tendsto_add_atTop_nat 1)
    have hrat := ht.div (ht.sqrt.mul hnext.sqrt) (mul_ne_zero (Real.sqrt_pos.mpr hh).ne'
      (Real.sqrt_pos.mpr hh).ne')
    have hr : Tendsto (fun k : ℕ ↦ H k / (Real.sqrt (H k)*Real.sqrt (H (k+1))))
        atTop (𝓝 (h / (Real.sqrt h * Real.sqrt h))) := hrat
    rw [Real.mul_self_sqrt hh.le, div_self hh.ne'] at hr
    exact hr.congr (fun k ↦ (r.angle k).symm)
  have hsum (k) : (∑ i, (y (k+2) i-y k i)^2) = 2-2*∑ i, y (k+2) i*y k i := by
    calc
      _ = (∑ i, y (k+2) i^2)+(∑ i, y k i^2)-2*∑ i, y (k+2) i*y k i := by
        simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _; ring
      _ = _ := by rw [r.unit,r.unit]; ring
  have htotal : Tendsto (fun k ↦ ∑ i, (y (k+2) i-y k i)^2) atTop (𝓝 0) := by
    simp only [hsum]
    simpa using (tendsto_const_nhds (x := (2:ℝ))).sub (hangle.const_mul 2)
  have hd : Tendsto (fun k ↦ y (k+2)-y k) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr; intro i
    have hsq : Tendsto (fun k ↦ (y (k+2) i-y k i)^2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ Finset.single_le_sum
        (f := fun j ↦ (y (k+2) j-y k j)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) htotal
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa [Real.dist_eq, Real.sqrt_sq_eq_abs] using hsq.sqrt
  simpa only [dist_eq_norm,norm_zero] using hd.norm

private theorem eval_from_coeff {s : ℕ} {p : ℕ → ℝ[X]} {P : ℝ[X]}
    (hd : ∀ k, (p k).natDegree ≤ s) (hP : P.natDegree ≤ s)
    (h : ∀ j, Tendsto (fun k ↦ (p k).coeff j) atTop (𝓝 (P.coeff j))) (t : ℝ) :
    Tendsto (fun k ↦ (p k).eval t) atTop (𝓝 (P.eval t)) := by
  have hval (k) := (p k).eval_eq_sum_range' (Nat.lt_succ_of_le (hd k)) t
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp only [hval]
  exact tendsto_finsetSum _ fun j _ ↦ (h j).mul_const _

private theorem phase_if_minimal {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (r : SignedRun s x y p)
    (ind : ℕ → ℕ) (hind : StrictMono ind) (hreg : Tendsto
      (fun k ↦ dist (y (ind (k+1))) (y (ind k))) atTop (𝓝 0))
    (P : ℝ[X]) (hP : P.natDegree ≤ s)
    (hlim : ∀ j, Tendsto (fun k ↦ (p (ind k)).coeff j) atTop (𝓝 (P.coeff j)))
    (h : ℝ) (hh : 0 < h)
    (hH : Tendsto (fun k ↦ energy x (weights y k) (p k)) atTop (𝓝 h))
    (hmin : ∀ (seq : ℕ → ℕ) (u : ι → ℝ), StrictMono seq →
      Tendsto (y ∘ seq) atTop (𝓝 u) → (activeValues x (fun i ↦ u i^2)).card ≤ s+1) :
    ∃ u, Tendsto (y ∘ ind) atTop (𝓝 u) := by
  classical
  apply unitSequence_tendsto_of_finite_clusterSet (fun k ↦ r.unit (ind k)) hreg
  let F (a : Finset ι × (ι → Bool)) (i : ι) : ℝ :=
    if i ∈ a.1 then (if a.2 i then 1 else -1) *
      Real.sqrt (h*(Lagrange.basis a.1 x i).eval 0 / P.eval (x i)) else 0
  apply (Set.finite_range F).subset
  rintro u ⟨seq,hseq,hu⟩
  have hindex := hind.comp hseq
  let σ := ind ∘ seq
  have hY : Tendsto (y ∘ σ) atTop (𝓝 u) := hu
  let J := Finset.univ.filter (fun i ↦ u i ≠ 0)
  have hcard : J.card ≤ s+1 := by
    have hs := hmin σ u hindex hY
    simpa [J,activeValues,sq_pos_iff,Finset.card_image_of_injective _ hx] using hs
  have hmoment (q : ℝ[X]) (hq : q.natDegree ≤ s) :
      (∑ i, u i^2*P.eval (x i)*q.eval (x i)) = h*q.eval 0 := by
    have hphase i := (eval_from_coeff (fun k ↦ (r.minimum (ind k)).1.2) hP hlim (x i)).comp
      hseq.tendsto_atTop
    have hS := tendsto_finsetSum Finset.univ (fun i _ ↦
      (((tendsto_pi_nhds.mp hY i).pow 2).mul (hphase i)).mul_const (q.eval (x i)))
    have hR := (hH.comp hindex.tendsto_atTop).mul_const (q.eval 0)
    apply tendsto_nhds_unique hS
    apply hR.congr'
    exact Eventually.of_forall fun k ↦ (evaluation_identity (r.minimum (σ k)) q hq).symm
  refine ⟨(J,fun i ↦ decide (0 ≤ u i)),funext fun i ↦ ?_⟩
  by_cases hi : i ∈ J
  · let L := Lagrange.basis J x i
    have hd : L.natDegree ≤ s := by
      change (Lagrange.basis J x i).natDegree ≤ s
      have hb := Lagrange.natDegree_basis hx.injOn hi
      rw [hb]; omega
    have hLi : L.eval (x i) = 1 := Lagrange.eval_basis_self hx.injOn hi
    have hL0 : L.eval 0 ≠ 0 := by
      rw [show L = Lagrange.basis J x i from rfl, Lagrange.eval_basis_not_at_node hi (hx0 i).symm,
        Lagrange.eval_nodal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hx0 j).symm)
        (mul_ne_zero (Lagrange.nodalWeight_ne_zero hx.injOn hi)
          (inv_ne_zero (sub_ne_zero.mpr (hx0 i).symm)))
    have hsum := hmoment L hd
    rw [Finset.sum_eq_single i] at hsum
    · rw [hLi,mul_one] at hsum
      have hnon : P.eval (x i) ≠ 0 := fun hp ↦ (mul_ne_zero hh.ne' hL0)
        (by rw [← hsum,hp,mul_zero])
      have hsqrt : Real.sqrt (h*L.eval 0/P.eval (x i)) = |u i| := by
        rw [← (eq_div_iff hnon).mpr hsum, Real.sqrt_sq_eq_abs]
      change (if i ∈ J then (if decide (0 ≤ u i) then 1 else -1) *
        Real.sqrt (h*L.eval 0/P.eval (x i)) else 0) = u i
      by_cases hu : 0 ≤ u i
      · simp [hi,hu,hsqrt,abs_of_nonneg hu]
      · simp [hi,hu,hsqrt,abs_of_neg (lt_of_not_ge hu)]
    · intro j _ hji
      by_cases hj : j ∈ J
      · rw [show L = Lagrange.basis J x i from rfl, Lagrange.eval_basis_of_ne hji.symm hj,mul_zero]
      · have hz : u j = 0 := by simpa [J] using hj
        simp [hz]
    · simp
  · have hz : u i = 0 := by simpa [J] using hi
    simp [F,hi,hz]

/-- Both signed residual parities converge if each limiting spectral measure
has the minimum possible number of active nodes. The supports may differ
from one limiting measure to another. -/
theorem minimal_support_parity {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (r : SignedRun s x y p)
    (hmin : ∀ (seq : ℕ → ℕ) (u : ι → ℝ), StrictMono seq →
      Tendsto (y ∘ seq) atTop (𝓝 u) → (activeValues x (fun i ↦ u i^2)).card ≤ s+1) :
    ∃ ye yo, Tendsto (fun k ↦ y (2*k)) atTop (𝓝 ye) ∧
      Tendsto (fun k ↦ y (2*k+1)) atTop (𝓝 yo) := by
  obtain ⟨h,_,Pe,Po,hh,_,hH,_,he,ho,hpe,hpo,_⟩ := polynomial_limits hx hx0
    (fun k i ↦ sq_nonneg _) r.unit r.minimum r.positive r.weight_step
  have hi (j : ℕ) : StrictMono (fun k : ℕ ↦ 2*k+j) := strictMono_nat_of_lt_succ (by intro n; omega)
  have hreg (j : ℕ) : Tendsto (fun k ↦ dist (y (2*(k+1)+j)) (y (2*k+j))) atTop (𝓝 0) := by
    apply (r.two_step_dist.comp (hi j).tendsto_atTop).congr
    intro k
    dsimp
    congr 2; omega
  obtain ⟨ye,hye⟩ := phase_if_minimal hx hx0 r (fun k ↦ 2*k)
    (by simpa using hi 0) (by simpa using hreg 0) Pe he.2 hpe h hh hH hmin
  obtain ⟨yo,hyo⟩ := phase_if_minimal hx hx0 r (fun k ↦ 2*k+1)
    (hi 1) (hreg 1) Po ho.2 hpo h hh hH hmin
  exact ⟨ye,yo,hye,hyo⟩

end ForsytheKrylov.Hermitian
