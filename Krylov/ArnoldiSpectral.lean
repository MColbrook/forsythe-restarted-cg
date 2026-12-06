module
public import Krylov.ArnoldiSign
public import Krylov.GradeMatrix
public import ProofProject.PolynomialOrbitRealization

/-! # Spectral Arnoldi cycles and conjugate gradients after a real shift -/
@[expose] public section
noncomputable section
open Polynomial Filter ProofProject
open scoped BigOperators Topology
namespace ForsytheKrylov.Arnoldi
open Hermitian (energy)

structure MonicRun {ι : Type*} [Fintype ι] (s : ℕ) (x : ι → ℝ)
    (y : ℕ → ι → ℝ) (P : ℕ → ℝ[X]) : Prop where
  unit : ∀ k, ∑ i, y k i^2=1
  minimum : ∀ k, monicMinimum s x (fun i ↦ y k i^2) (P k)
  positive : ∀ k, 0 < energy x (fun i ↦ y k i^2) (P k)
  step : ∀ k i, y (k+1) i = (P k).eval (x i)*y k i/Real.sqrt (energy x (fun i ↦ y k i^2) (P k))

theorem MonicRun.shift {ι : Type*} [Fintype ι] {s : ℕ} {x : ι → ℝ}
    {y : ℕ → ι → ℝ} {P : ℕ → ℝ[X]} (r : MonicRun s x y P) (a : ℝ) :
    MonicRun s (fun i ↦ a+x i) y (fun k ↦ transform a 1 (P k)) := by
  have he (p : ℝ[X]) i : (transform a 1 p).eval (a+x i) = p.eval (x i) := by
    simpa using transform_eval a 1 (x i) p
  have hv (w : ι → ℝ) (p : ℝ[X]) :
      energy (fun i ↦ a+x i) w (transform a 1 p) = energy x w p := by simp only [energy,he]
  refine ⟨r.unit,?_,fun k ↦ (hv _ _).symm ▸ r.positive k,?_⟩
  · intro k
    refine ⟨transform_monic _ _ (r.minimum k).1,(transform_degree ..).trans (r.minimum k).2.1,?_⟩
    intro q hq hd
    let Q := transform (-a/1) (1:ℝ)⁻¹ q
    have h := (r.minimum k).2.2 Q (transform_monic _ _ hq) ((transform_degree ..).trans hd)
    rw [←transform_inverse a 1 one_ne_zero q,hv,hv]; exact h
  · intro k i; rw [he,hv,r.step k i]

theorem positive_orbit {n s : ℕ} {x : Fin n → ℝ} {y : ℕ → Fin n → ℝ} {P : ℕ → ℝ[X]}
    (hs : 1 ≤ s) (hx : ∀ i, 0 < x i) (r : MonicRun s x y P) (b : RealVector n) :
    ∃ u : ℕ → RealVector n,
      IsRestartedCGTrajectory s (Matrix.diagonal x) b (u 0) u ∧
      residual (Matrix.diagonal x) b (u 0) = y 0 ∧
      (∀ k, residual (Matrix.diagonal x) b (u k) ≠ 0) ∧
      (∀ k, normalizedResidual (Matrix.diagonal x) b (u k) = ((-1:ℝ)^(k*s)) • y k) ∧
      ∀ k i, residual (Matrix.diagonal x) b (u (k+1)) i =
        (P k).eval (x i)/(P k).eval 0 * residual (Matrix.diagonal x) b (u k) i := by
  classical
  let H k := energy x (fun i ↦ y k i^2) (P k)
  let c k := (P k).eval 0
  let p k := C (c k)⁻¹ * P k
  let T (k : ℕ) := ∏ l ∈ Finset.range k, Real.sqrt (H l)/c l
  let raw (k : ℕ) := T k • y k
  have hc k := sign_zero hs (r.minimum k) hx (fun i ↦ sq_nonneg _) (r.positive k)
  have cn k : c k ≠ 0 := fun h ↦ by change (P k).eval 0 = 0 at h; have := hc k; rw [h,mul_zero] at this; exact lt_irrefl _ this
  have Hpos k : 0 < Real.sqrt (H k) := Real.sqrt_pos.mpr (r.positive _)
  have Tstep k : T (k+1) = T k * (Real.sqrt (H k)/c k) := Finset.prod_range_succ ..
  have hsg k : 0 < (-1:ℝ)^(k*s)*T k := by
    induction k with
    | zero => simp [T]
    | succ k ih =>
      have h : 0 < (-1:ℝ)^s*(Real.sqrt (H k)/c k) := by
        have ha : 0 < ((-1:ℝ)^s*c k)*Real.sqrt (H k)/c k^2 :=
          div_pos (mul_pos (hc k) (Hpos k)) (sq_pos_of_ne_zero (cn k))
        convert ha using 1; field_simp [cn k]
      rw [Nat.succ_mul,pow_add,Tstep]
      convert mul_pos ih h using 1; ring
  have Tn k : T k ≠ 0 := (mul_ne_zero_iff.mp (hsg k).ne').2
  have yn k : euclideanNorm (y k) = 1 := by
    simp only [euclideanNorm,dotProduct,←pow_two,r.unit,Real.sqrt_one]
  have hraw k : raw k ≠ 0 := smul_ne_zero (Tn k) (fun h ↦ by have := yn k; simp [h,euclideanNorm] at this)
  have step k i : raw (k+1) i = (p k).eval (x i)*raw k i := by
    change T (k+1)*y (k+1) i = (p k).eval (x i)*(T k*y k i)
    rw [Tstep,r.step]; simp only [p,eval_mul,eval_C]
    change _ * (_ / Real.sqrt (H k)) = _
    field_simp [(Hpos k).ne',cn k]
  have mom k (j : Fin s) : ∑ i, raw (k+1) i*raw k i*x i^(j:ℕ) = 0 := by
    have ho := monic_orth (r.minimum k) (X^j.val)
      (by simp)
    calc
      _ = (c k)⁻¹ * (T k)^2 * ∑ i, y k i^2*(P k).eval (x i)*(X^j.val : ℝ[X]).eval (x i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl
        intro i _
        rw [step]; simp only [p,eval_mul,eval_C,raw,Pi.smul_apply,smul_eq_mul,eval_pow,eval_X]; ring
      _ = 0 := by rw [ho,mul_zero]
  have pp0 k : (p k).eval 0 = 1 := by simp [p,←show c k=(P k).eval 0 from rfl,cn]
  have ppd k : (p k).natDegree ≤ s := (natDegree_C_mul_le ..).trans_eq (r.minimum k).2.1
  obtain ⟨u,hrun,hcg⟩ := exists_restartedCGTrajectory_diagonal_of_polynomial_sequence
    hx b raw p pp0 ppd step mom
  refine ⟨u,hcg,by simpa [raw,T] using hrun 0,fun k => (hrun k).symm ▸ hraw k,?_,?_⟩
  · intro k
    let sg := (-1:ℝ)^(k*s)
    have hp : 0 < sg*T k := hsg k
    have hsq : sg^2=1 := by
      change ((-1:ℝ)^(k*s))^2=1
      rw [←pow_mul,Nat.mul_comm _ 2,pow_mul]; norm_num
    have hab : |T k|=sg*T k := by
      have hsabs : |sg|=1 := by simp [sg,abs_pow]
      have h := abs_of_pos hp
      rwa [abs_mul,hsabs,one_mul] at h
    rw [normalizedResidual,hrun]
    change (euclideanNorm (T k • y k))⁻¹ • (T k • y k) = sg • y k
    rw [euclideanNorm_smul,yn,mul_one,smul_smul]
    congr 1
    rw [hab]; field_simp [Tn k,(mul_ne_zero_iff.mp hp.ne').1]
    linear_combination -hsq
  · intro k i
    rw [hrun,hrun,step]
    simp only [p,c,eval_mul,eval_C,div_eq_mul_inv]
    ring

theorem positive_convergence {n s : ℕ} {x : Fin n → ℝ} {y : ℕ → Fin n → ℝ} {P : ℕ → ℝ[X]}
    (hs : 1 ≤ s) (hout : ¬(4 ≤ s ∧ s+4 ≤ n)) (hx : ∀ i, 0 < x i)
    (r : MonicRun s x y P) :
    ∀ j : Fin 2, ∃ v, Tendsto (fun k ↦ y (2*k+j.val)) atTop (𝓝 v) := by
  obtain ⟨u,hcg,_,hnon,hsign,_⟩ := positive_orbit hs hx r 0
  have hA := posDef_diagonal_of_pos hx
  rcases (GradeMatrix.positiveClassification s n hs false).2 hout _ 0 (u 0) u hA hcg with
    ⟨k,hz⟩ | hpar
  · exact (hnon k hz).elim
  · intro j
    obtain ⟨w,hw⟩ := hpar j
    let sg : ℝ := (-1)^(j.val*s)
    have hsq : sg^2=1 := by
      change ((-1:ℝ)^(j.val*s))^2=1
      rw [←pow_mul,Nat.mul_comm _ 2,pow_mul]; norm_num
    have hphase k : (-1:ℝ)^((2*k+j.val)*s) = sg := by
      rw [Nat.add_mul,pow_add,Nat.mul_assoc,pow_mul]; simp [sg]
    have hdir k : normalizedResidual (Matrix.diagonal x) 0 (u (2*k+j.val)) = sg • y (2*k+j.val) := by
      rw [hsign,hphase]
    refine ⟨sg • w,?_⟩
    have hl := (RealSystems.converges.mp hw).const_smul sg
    change Tendsto (fun k ↦ sg • normalizedResidual (Matrix.diagonal x) 0 (u (2*k+j.val))) atTop (𝓝 (sg • w)) at hl
    simpa only [hdir,smul_smul,←pow_two,hsq,one_smul] using hl

end ForsytheKrylov.Arnoldi
