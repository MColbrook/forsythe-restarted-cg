module
public import Mathlib

/-! Power-weighted GMRES on distinct nonzero real nodes. The proof of the
interpolation constraint follows the Lagrange interpolation argument in Normal.lean. -/

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Adaptive
open Finset Polynomial Filter
open scoped Topology BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cardinal (x : ι → ℝ) (i : ι) : ℝ := (Lagrange.basis univ x i).eval 0

theorem cardinal_ne_zero (x : ι → ℝ) (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) (i : ι) : cardinal x i ≠ 0 := by
  unfold cardinal
  rw [Lagrange.eval_basis_not_at_node (mem_univ i) (h0 i).symm, Lagrange.eval_nodal]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (h0 j).symm)
    (mul_ne_zero (Lagrange.nodalWeight_ne_zero hx.injOn (mem_univ i))
      (inv_ne_zero (sub_ne_zero.mpr (h0 i).symm)))

private theorem interp (x u : ι → ℝ) :
    (Lagrange.interpolate univ x u).eval 0 = ∑ i, cardinal x i * u i := by
  simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, cardinal, mul_comm]

theorem values (x u : ι → ℝ) (hx : Function.Injective x) :
    (∃ p : ℝ[X], p.degree < Fintype.card ι ∧ p.eval 0 = 1 ∧ ∀ i, p.eval (x i) = u i)
      ↔ ∑ i, cardinal x i * u i = 1 := by
  constructor
  · rintro ⟨p, hd, hp, hv⟩
    have h := Lagrange.eq_interpolate_of_eval_eq (s := univ) (v := x) (r := u)
      hx.injOn (by simpa using hd) (fun i _ ↦ hv i)
    simpa only [h, interp] using hp
  · intro hu
    exact ⟨Lagrange.interpolate univ x u, (by
      simpa using Lagrange.degree_interpolate_lt u (s := univ) (v := x) hx.injOn), (interp x u).trans hu,
      fun i ↦ Lagrange.eval_interpolate_at_node u hx.injOn (mem_univ i)⟩

def denominator (L w : ι → ℝ) := ∑ i, (L i)^2 / w i
def candidate (L w : ι → ℝ) (i : ι) := L i / (denominator L w * w i)
def energy (w v : ι → ℝ) := ∑ i, w i * (v i)^2

variable [Nonempty ι]
omit [DecidableEq ι] in
theorem den_pos (L w : ι → ℝ) (hL : ∀ i, L i ≠ 0) (hw : ∀ i, 0 < w i) :
    0 < denominator L w :=
  sum_pos (fun i _ ↦ div_pos (sq_pos_of_ne_zero (hL i)) (hw i)) univ_nonempty

/-- The unique weighted least-squares values on the interpolation hyperplane. -/
theorem minimize (L w u : ι → ℝ) (hL : ∀ i, L i ≠ 0) (hw : ∀ i, 0 < w i)
    (hu : ∑ i, L i*u i = 1)
    (hm : ∀ v : ι → ℝ, (∑ i, L i*v i) = 1 → energy w u ≤ energy w v) :
    u = candidate L w := by
  let D := denominator L w
  have hD : D ≠ 0 := (den_pos L w hL hw).ne'
  have hf (i : ι) : L i*candidate L w i = D⁻¹ * ((L i)^2 / w i) := by
    unfold candidate; change _ = (denominator L w)⁻¹ * _; ring
  have hcan : ∑ i, L i*candidate L w i = 1 := by
    simp_rw [hf]; rw [← mul_sum]; exact inv_mul_cancel₀ hD
  have hcross : ∑ i, L i*(u i-candidate L w i) = 0 := by simp only [mul_sub, sum_sub_distrib, hu, hcan, sub_self]
  have he : energy w u = energy w (candidate L w) + energy w (fun i ↦ u i - candidate L w i) := by
    have hpoint (i : ι) : w i*(u i)^2 =
      w i*(candidate L w i)^2 + w i*(u i-candidate L w i)^2 +
        (2/D)*(L i*(u i-candidate L w i)) := by
      unfold candidate
      change w i*(u i)^2 = w i*(L i/(D*w i))^2 + w i*(u i - L i/(D*w i))^2 +
        (2/D)*(L i*(u i - L i/(D*w i)))
      field_simp [hD, (hw i).ne']; ring
    unfold energy
    simp_rw [hpoint]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hcross]; ring
  have hle := hm _ hcan
  have hnn (i : ι) : 0 ≤ w i * (u i-candidate L w i)^2 := mul_nonneg (hw i).le (sq_nonneg _)
  have hz : ∑ i, w i * (u i-candidate L w i)^2 = 0 :=
    le_antisymm (by change energy w (fun i ↦ u i-candidate L w i) ≤ 0; linarith) (sum_nonneg fun i _ ↦ hnn i)
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnn i)).mp hz i (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne'))

def powerWeight (α : ℝ) (r : ι → ℝ) (i : ι) := |r i| ^ (2+α)
def logState (α : ℝ) (L r : ι → ℝ) (i : ι) := Real.log |r i| - Real.log |L i| / (2+α)

/-- Ordinary polynomials at the real diagonal nodes with a new power weight
at each restart. The Euclidean residual itself is not rescaled. -/
def Run (x : ι → ℝ) (α : ℝ) (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) : Prop :=
  ∀ k, (p k).degree < Fintype.card ι ∧ (p k).eval 0 = 1 ∧
    (∀ q : ℝ[X], q.degree < Fintype.card ι → q.eval 0 = 1 →
      energy (powerWeight α (r k)) (fun i ↦ (p k).eval (x i)) ≤
      energy (powerWeight α (r k)) (fun i ↦ q.eval (x i))) ∧
    ∀ i, r (k+1) i = (p k).eval (x i) * r k i

theorem exactFormula (x : ι → ℝ) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (α : ℝ) (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) (h0 : ∀ i, r 0 i ≠ 0) (hr : Run x α r p) :
    ∀ k, (∀ i, r k i ≠ 0) ∧
      (∀ i, (p k).eval (x i) = candidate (cardinal x) (powerWeight α (r k)) i) := by
  have next (k : ℕ) (hk : ∀ i, r k i ≠ 0) :
      ∀ i, (p k).eval (x i) = candidate (cardinal x) (powerWeight α (r k)) i := by
    have hw (i : ι) : 0 < powerWeight α (r k) i := Real.rpow_pos_of_pos (abs_pos.mpr (hk i)) _
    obtain ⟨hd,hp,hm,_⟩ := hr k
    have hu := (values x _ hx).1 ⟨p k,hd,hp,fun _ ↦ rfl⟩
    apply congrFun (minimize _ _ _ (cardinal_ne_zero x hx hx0) hw hu ?_)
    intro v hv
    obtain ⟨q,hqd,hq0,hq⟩ := (values x v hx).2 hv
    simpa only [hq] using hm q hqd hq0
  intro k
  have active (j : ℕ) : ∀ i, r j i ≠ 0 := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      intro i
      have hw (v : ι) : 0 < powerWeight α (r j) v := Real.rpow_pos_of_pos (abs_pos.mpr (ih v)) _
      rw [(hr j).2.2.2, next j ih, candidate]
      exact mul_ne_zero (div_ne_zero (cardinal_ne_zero x hx hx0 i)
        (mul_ne_zero (den_pos _ _ (cardinal_ne_zero x hx hx0) hw).ne' (hw i).ne')) (ih i)
  exact ⟨active k, next k (active k)⟩

/-- The differences of logarithmic amplitudes satisfy an exact scalar
recurrence. The common, cycle-dependent normalization cancels. -/
theorem logDifference (x : ι → ℝ) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (α : ℝ) (hα : 0 ≤ α) (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) (h0 : ∀ i, r 0 i ≠ 0)
    (hr : Run x α r p) (i j : ι) (k : ℕ) :
    logState α (cardinal x) (r k) i - logState α (cardinal x) (r k) j =
      (-(1+α))^k * (logState α (cardinal x) (r 0) i - logState α (cardinal x) (r 0) j) := by
  let L := cardinal x
  have hL := cardinal_ne_zero x hx hx0
  have hrec := exactFormula x hx hx0 α r p h0 hr
  have he (n : ℕ) (l : ι) :
      Real.log |r (n+1) l| = Real.log |L l| -
        Real.log (denominator L (powerWeight α (r n))) - (1+α)*Real.log |r n l| := by
    have hw (v : ι) : 0 < powerWeight α (r n) v := Real.rpow_pos_of_pos (abs_pos.mpr ((hrec n).1 v)) _
    have hD := den_pos L _ hL hw
    rw [(hr n).2.2.2, (hrec n).2, candidate, abs_mul, abs_div, abs_of_pos (mul_pos hD (hw l))]
    rw [Real.log_mul (div_ne_zero (abs_ne_zero.mpr (hL l)) (mul_pos hD (hw l)).ne')
      (abs_ne_zero.mpr ((hrec n).1 l)), Real.log_div (abs_ne_zero.mpr (hL l)) (mul_pos hD (hw l)).ne',
      Real.log_mul hD.ne' (hw l).ne', powerWeight, Real.log_rpow (abs_pos.mpr ((hrec n).1 l))]
    ring
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = -(1+α) * (logState α L (r k) i - logState α L (r k) j) := by
        unfold logState; rw [he k i, he k j]; field_simp [show 2+α ≠ 0 by linarith]; ring
      _ = _ := by rw [ih, pow_succ']; ring

/-- The ratio of two component magnitudes is explicit at each restart. -/
theorem magnitudeRatio (x : ι → ℝ) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (α : ℝ) (hα : 0 ≤ α) (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) (h0 : ∀ i, r 0 i ≠ 0)
    (hr : Run x α r p) (i j : ι) (k : ℕ) :
    |r k i|/|r k j| = (|cardinal x i|/|cardinal x j|) ^ (1/(2+α)) *
      Real.exp ((-(1+α))^k * (logState α (cardinal x) (r 0) i -
        logState α (cardinal x) (r 0) j)) := by
  have hl := logDifference x hx hx0 α hα r p h0 hr i j k
  have ha := (exactFormula x hx hx0 α r p h0 hr k).1
  have hc := cardinal_ne_zero x hx hx0
  have hpos := div_pos (abs_pos.mpr (hc i)) (abs_pos.mpr (hc j))
  rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_log
    (div_pos (abs_pos.mpr (ha i)) (abs_pos.mpr (ha j)))]
  apply congrArg Real.exp
  rw [Real.log_div (abs_ne_zero.mpr (ha i)) (abs_ne_zero.mpr (ha j)),
    Real.log_div (abs_ne_zero.mpr (hc i)) (abs_ne_zero.mpr (hc j)), ← hl]
  unfold logState
  ring

theorem relativeLimits (x : ι → ℝ) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (α : ℝ) (hα : 0 < α) (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) (h0 : ∀ i, r 0 i ≠ 0)
    (hr : Run x α r p) (i j : ι) :
    let u := logState α (cardinal x) (r 0)
    let tie := (|cardinal x i|/|cardinal x j|)^(1/(2+α))
    (u i = u j → ∀ k, |r k i|/|r k j| = tie) ∧
    (u i < u j → Tendsto (fun k ↦ |r (2*k) i|/|r (2*k) j|) atTop (𝓝 0)) ∧
    (u j < u i → Tendsto (fun k ↦ |r (2*k+1) i|/|r (2*k+1) j|) atTop (𝓝 0)) := by
  intro u tie
  have hformula := magnitudeRatio x hx hx0 α hα.le r p h0 hr i j
  have htop : Tendsto (fun k : ℕ ↦ ((1+α)^2)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by nlinarith [sq_nonneg α])
  have heven (k : ℕ) : (-(1+α))^(2*k) = ((1+α)^2)^k := by rw [pow_mul, neg_sq]
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : logState α (cardinal x) (r 0) i = logState α (cardinal x) (r 0) j := h
    simpa only [h', sub_self, mul_zero, Real.exp_zero, mul_one, tie] using hformula k
  · have hl := Real.tendsto_exp_atBot.comp (htop.atTop_mul_const_of_neg (sub_neg.mpr h))
    have he : (fun k ↦ |r (2*k) i|/|r (2*k) j|) = fun k ↦
        tie * Real.exp (((1+α)^2)^k * (u i-u j)) :=
      funext fun k ↦ by rw [hformula, heven]
    rw [he]; simpa only [Function.comp_def, mul_zero] using hl.const_mul tie
  · have hc : -(1+α) * (u i-u j) < 0 := mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr h)
    have hl := Real.tendsto_exp_atBot.comp (htop.atTop_mul_const_of_neg hc)
    have he : (fun k ↦ |r (2*k+1) i|/|r (2*k+1) j|) = fun k ↦
        tie * Real.exp (((1+α)^2)^k * (-(1+α) * (u i-u j))) := by
      funext k
      rw [hformula, pow_succ, heven, mul_assoc]
    rw [he]; simpa only [Function.comp_def, mul_zero] using hl.const_mul tie

def signUnit (v : ℝ) := v / |v|

theorem signFormula (x : ι → ℝ) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (α : ℝ) (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) (h0 : ∀ i, r 0 i ≠ 0)
    (hr : Run x α r p) (k : ℕ) (i : ι) :
    signUnit (r k i) = signUnit (cardinal x i)^k * signUnit (r 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := exactFormula x hx hx0 α r p h0 hr k
    have hw (j : ι) : 0 < powerWeight α (r k) j := Real.rpow_pos_of_pos (abs_pos.mpr (h.1 j)) _
    have hD := den_pos _ _ (cardinal_ne_zero x hx hx0) hw
    have hsg : signUnit (r (k+1) i) = signUnit (cardinal x i) * signUnit (r k i) := by
      rw [(hr k).2.2.2, h.2, candidate]
      unfold signUnit
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hD (hw i))]
      field_simp [hD.ne', (hw i).ne', abs_ne_zero.mpr (h.1 i), abs_ne_zero.mpr (cardinal_ne_zero x hx hx0 i)]
    rw [hsg, ih, pow_succ']; ring

def length (v : ι → ℝ) := Real.sqrt (∑ i, (v i)^2)
def direction (v : ι → ℝ) (i : ι) := v i / length v

private theorem normScaled (u : ι → ℝ) (a : ℝ) (ha : 0 < a) :
    length (fun i ↦ u i/a) = length u/a := by
  unfold length
  simp_rw [div_pow]
  rw [← Finset.sum_div, Real.sqrt_div (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)),
    Real.sqrt_sq ha.le]

private theorem direction_continuous {z : ℕ → ι → ℝ} {y : ι → ℝ}
    (hy : ∀ i, Tendsto (fun k ↦ z k i) atTop (𝓝 (y i)))
    (hne : ∃ j, y j ≠ 0) :
    Tendsto (fun k ↦ direction (z k)) atTop (𝓝 (direction y)) := by
  obtain ⟨j,hj⟩ := hne
  have hh : 0 < length y := Real.sqrt_pos.mpr <| (sq_pos_of_ne_zero hj).trans_le
    (Finset.single_le_sum (f := fun i ↦ (y i)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  have hn : Tendsto (fun k ↦ length (z k)) atTop (𝓝 (length y)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_finsetSum _ (fun i _ ↦ (hy i).pow 2))
  exact tendsto_pi_nhds.2 fun i ↦ (hy i).div hn hh.ne'

/-- For even restarts choose a maximizer of the initial transformed logarithms,
and for odd restarts a minimizer. All ties are retained, with their initial
signs (and on the odd subsequence the additional cardinal sign). -/
theorem parityLimit (x : ι → ℝ) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (α : ℝ) (hα : 0 < α) (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) (h0 : ∀ i, r 0 i ≠ 0)
    (hr : Run x α r p) (b : ℕ) (hb : b ≤ 1) (j : ι)
    (hbest : ∀ i, if b=0 then logState α (cardinal x) (r 0) i ≤ logState α (cardinal x) (r 0) j
      else logState α (cardinal x) (r 0) j ≤ logState α (cardinal x) (r 0) i) :
    let u := logState α (cardinal x) (r 0)
    let v := fun i ↦ if u i = u j then
      (signUnit (cardinal x i)^b * signUnit (r 0 i)) *
      (|cardinal x i|/|cardinal x j|) ^ (1/(2+α)) else 0
    Tendsto (fun k ↦ direction (r (2*k+b))) atTop (𝓝 (direction v)) := by
  intro u v
  have hc := cardinal_ne_zero x hx hx0
  have ha := exactFormula x hx hx0 α r p h0 hr
  let w (k : ℕ) (i : ι) := r (2*k+b) i / |r (2*k+b) j|
  have hSigned (k : ℕ) (i : ι) : w k i = (signUnit (cardinal x i)^b*signUnit (r 0 i)) *
      (|r (2*k+b) i|/|r (2*k+b) j|) := by
    have hc2 : (signUnit (cardinal x i))^2 = 1 := by
      rw [signUnit, div_pow, sq_abs, div_self (pow_ne_zero 2 (hc i))]
    have hsg := signFormula x hx hx0 α r p h0 hr (2*k+b) i
    rw [pow_add, pow_mul, hc2, one_pow, one_mul] at hsg
    rw [← hsg]; unfold signUnit w
    field_simp [abs_ne_zero.mpr ((ha _).1 i), abs_ne_zero.mpr ((ha _).1 j)]
  have hw (i : ι) : Tendsto (fun k ↦ w k i) atTop (𝓝 (v i)) := by
    obtain ⟨ht, he, ho⟩ := relativeLimits x hx hx0 α hα r p h0 hr i j
    by_cases h : u i = u j
    · simp only [hSigned, ht h, v, if_pos h]
      exact tendsto_const_nhds
    · have hh : Tendsto (fun k : ℕ ↦ |r (2*k+b) i|/|r (2*k+b) j|) atTop (𝓝 0) := by
        rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
        · have hi : u i ≤ u j := by simpa using hbest i
          simpa using he (lt_of_le_of_ne hi h)
        · have hi : u j ≤ u i := by simpa using hbest i
          exact ho (lt_of_le_of_ne hi (Ne.symm h))
      simpa only [hSigned, v, if_neg h, mul_zero] using hh.const_mul
        (signUnit (cardinal x i)^b * signUnit (r 0 i))
  have hj : v j ≠ 0 := by
    simp [v, signUnit, hc j, h0 j]
  apply (direction_continuous hw ⟨j,hj⟩).congr'
  exact .of_forall fun k ↦ by
    funext i
    have hp := abs_pos.mpr ((ha (2*k+b)).1 j)
    dsimp only [direction, w]
    rw [normScaled _ _ hp]
    exact div_div_div_cancel_right₀ hp.ne' _ _

theorem updateBound (L w r : ι → ℝ) (α : ℝ) (hα : 0 ≤ α) (hL : ∀ i, L i ≠ 0)
    (hr : ∀ i, r i ≠ 0) (hw : ∀ i, w i = |r i|^(2+α)) (i j : ι) :
    |candidate L w i * r i| ≤ max (1/|L i|) (|L i|/(L j)^2) * |r j| := by
  let D := denominator L w
  have hwpos (z : ι) : 0 < w z := hw z ▸ Real.rpow_pos_of_pos (abs_pos.mpr (hr z)) _
  have hD := den_pos L w hL hwpos
  have lower (z : ι) : (L z)^2 ≤ D*w z :=
    (div_le_iff₀ (hwpos z)).1 (single_le_sum (f := fun z ↦ (L z)^2/w z)
      (fun z _ ↦ div_nonneg (sq_nonneg _) (hwpos z).le) (mem_univ z))
  have he : |candidate L w i * r i| = |L i| * |r i|/(D*w i) := by
    rw [candidate, abs_mul, abs_div, abs_of_pos (mul_pos hD (hwpos i))]
    ring
  rw [he]
  by_cases h : |r i| ≤ |r j|
  · calc
      _ ≤ |L i| * |r i|/(L i)^2 := div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_ne_zero (hL i)) (lower i)
      _ = (1/|L i|)*|r i| := by rw [← sq_abs (L i)]; field_simp [abs_ne_zero.mpr (hL i)]
      _ ≤ _ := mul_le_mul (le_max_left _ _) h (abs_nonneg _) ((by positivity : 0 ≤ 1/|L i|).trans (le_max_left _ _))
  · have hij := le_of_not_ge h
    have hwp (z : ι) : w z = (|r z|^(1+α))*|r z| := by
      rw [hw, show 2+α = (1+α)+1 by ring, Real.rpow_add_one (abs_ne_zero.mpr (hr z))]
    have hs : w j * |r i| ≤ w i * |r j| := by
      rw [hwp, hwp]
      have hpow := Real.rpow_le_rpow (abs_nonneg _) hij (show 0 ≤ 1+α by linarith)
      nlinarith only [mul_le_mul_of_nonneg_right hpow (mul_nonneg (abs_nonneg (r i)) (abs_nonneg (r j)))]
    calc
      _ ≤ (|L i|/(L j)^2) * |r j| := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hD (hwpos i)) (sq_pos_of_ne_zero (hL j))]
        have hp := (mul_le_mul_of_nonneg_right (lower j) (abs_nonneg (r i))).trans
          (show D*w j*|r i| ≤ D*w i*|r j| by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs hD.le)
        nlinarith only [mul_le_mul_of_nonneg_left hp (abs_nonneg (L i))]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- A nonzero spread in the initial transformed logarithms forces the
ordinary Euclidean cycle norm ratio to zero, even though the minimization
used a changing weighted norm. -/
theorem vanishingRatio (x : ι → ℝ) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (α : ℝ) (hα : 0 < α) (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) (h0 : ∀ i, r 0 i ≠ 0)
    (hr : Run x α r p) (a b : ι)
    (hab : logState α (cardinal x) (r 0) a < logState α (cardinal x) (r 0) b) :
    Tendsto (fun k ↦ length (r (k+1))/length (r k)) atTop (𝓝 0) := by
  have hF := exactFormula x hx hx0 α r p h0 hr
  have hl (k : ℕ) (i : ι) : |r k i| ≤ length (r k) := by
    rw [length, Real.le_sqrt (abs_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _), sq_abs]
    exact single_le_sum (f := fun i ↦ (r k i)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  have hlen (k : ℕ) : 0 < length (r k) := (abs_pos.mpr ((hF k).1 a)).trans_le (hl k a)
  have branch (e f : ι) (j : ℕ) (hlim : Tendsto (fun k ↦ |r (2*k+j) e|/|r (2*k+j) f|)
      atTop (𝓝 0)) : Tendsto (fun k ↦ length (r (2*k+j+1))/length (r (2*k+j))) atTop (𝓝 0) := by
    have hc (i : ι) : Tendsto (fun k ↦ r (2*k+j+1) i / length (r (2*k+j))) atTop (𝓝 0) := by
      let C := max (1/|cardinal x i|) (|cardinal x i|/(cardinal x e)^2)
      apply (tendsto_zero_iff_abs_tendsto_zero _).2
      apply squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (by simpa using hlim.const_mul C)
      let t := 2*k+j
      rw [abs_div, abs_of_pos (hlen _), (hr t).2.2.2, (hF t).2]
      calc
        _ ≤ (C*|r t e|) / length (r t) := div_le_div_of_nonneg_right
          (updateBound _ _ _ α hα.le (cardinal_ne_zero x hx hx0) (hF t).1 (fun _ ↦ rfl) i e) (hlen t).le
        _ ≤ (C*|r t e|) / |r t f| := div_le_div_of_nonneg_left
          (mul_nonneg ((by positivity : 0 ≤ 1/|cardinal x i|).trans (le_max_left _ _)) (abs_nonneg _))
          (abs_pos.mpr ((hF t).1 f)) (hl t f)
        _ = _ := by ring
    have ht : Tendsto (fun k ↦ length (fun i ↦ r (2*k+j+1) i / length (r (2*k+j))))
        atTop (𝓝 0) := by
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_finsetSum Finset.univ fun i _ ↦ (hc i).pow 2)
      simpa [Function.comp_def, length] using h
    simpa only [normScaled _ _ (hlen _)] using ht
  have even := branch a b 0 (by simpa using (relativeLimits x hx hx0 α hα r p h0 hr a b).2.1 hab)
  have odd := branch b a 1 ((relativeLimits x hx hx0 α hα r p h0 hr b a).2.2 hab)
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.1 even ε hε
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.1 odd ε hε
  refine ⟨2 * max K J, fun n hn ↦ ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · simpa only [show 2*(n/2)+0=n by omega] using hK (n/2) (by omega)
  · simpa only [show 2*(n/2)+1=n by omega] using hJ (n/2) (by omega)

/-- At zero weighting exponent the signed directions repeat exactly. -/
theorem unweightedPeriod (x : ι → ℝ) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) (h0 : ∀ i, r 0 i ≠ 0)
    (hr : Run x 0 r p) (k : ℕ) : direction (r (k+2)) = direction (r k) := by
  let j : ι := Classical.arbitrary ι
  have ha := exactFormula x hx hx0 0 r p h0 hr
  have hlen (n : ℕ) :
      direction (fun i ↦ r n i / |r n j|) = direction (r n) := by
    funext i
    unfold direction
    rw [normScaled _ _ (abs_pos.mpr ((ha n).1 j))]
    exact div_div_div_cancel_right₀ (abs_ne_zero.mpr ((ha n).1 j)) _ _
  rw [← hlen, ← hlen k]
  apply congrArg direction
  funext i
  have hm := magnitudeRatio x hx hx0 0 le_rfl r p h0 hr i j
  have hratio : |r (k+2) i|/|r (k+2) j| = |r k i|/|r k j| := by
    rw [hm, hm, pow_add]; norm_num
  have hc := cardinal_ne_zero x hx hx0 i
  have hsign := signFormula x hx hx0 0 r p h0 hr
  have h2 : signUnit (cardinal x i)^2 = 1 := by
    rw [signUnit, div_pow, sq_abs, div_self (pow_ne_zero 2 hc)]
  have hs : signUnit (r (k+2) i) = signUnit (r k i) := by rw [hsign (k+2) i, hsign k i, pow_add, h2, mul_one]
  have hd (n : ℕ) : r n i / |r n j| = signUnit (r n i) * (|r n i|/|r n j|) := by
    unfold signUnit
    field_simp [abs_ne_zero.mpr ((ha n).1 i), abs_ne_zero.mpr ((ha n).1 j)]
  rw [hd, hd k, hs, hratio]

end KrylovAnalysis.Adaptive
