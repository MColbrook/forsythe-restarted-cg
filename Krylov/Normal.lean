module

public import Mathlib

/-! # Restarted minimum residual iteration on a normal spectrum of grade s+1

The cardinal values are the Lagrange basis polynomials evaluated at zero.
The squared residual norm is the weighted sum of the squared polynomial values.
The variational argument below uses these squared norms directly.
-/

@[expose] public section
noncomputable section

open Finset Polynomial ComplexConjugate
open scoped BigOperators

namespace ForsytheKrylov.Normal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At grade s+1 the degree restriction is degree strictly less than the number of nodes. -/
def cardinal (x : ι → ℂ) (i : ι) : ℂ := (Lagrange.basis univ x i).eval 0

theorem cardinal_ne_zero (x : ι → ℂ) (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) (i : ι) : cardinal x i ≠ 0 := by
  unfold cardinal
  rw [Lagrange.eval_basis_not_at_node (mem_univ i) (h0 i).symm,
    Lagrange.eval_nodal]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (h0 j).symm)
    (mul_ne_zero (Lagrange.nodalWeight_ne_zero hx.injOn (mem_univ i))
      (inv_ne_zero (sub_ne_zero.mpr (h0 i).symm)))

private theorem eval_interpolant (x u : ι → ℂ) :
    (Lagrange.interpolate univ x u).eval 0 = ∑ i, cardinal x i * u i := by
  simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, cardinal, mul_comm]

/-- Characterization of all attainable polynomial values, including values at zero. -/
theorem admissible_iff (x u : ι → ℂ) (hx : Function.Injective x) :
    (∃ p : ℂ[X], p.degree < Fintype.card ι ∧ p.eval 0 = 1 ∧
      ∀ i, p.eval (x i) = u i) ↔ ∑ i, cardinal x i * u i = 1 := by
  constructor
  · rintro ⟨p, hp, hp0, hpu⟩
    have heq := Lagrange.eq_interpolate_of_eval_eq (s := univ) (v := x)
      (r := u) hx.injOn (by simpa using hp) (fun i _ => hpu i)
    simpa only [heq, eval_interpolant] using hp0
  · intro hu
    exact ⟨Lagrange.interpolate univ x u, by
      simpa using Lagrange.degree_interpolate_lt u
        (s := univ) (v := x) hx.injOn,
      (eval_interpolant x u).trans hu,
      fun i => Lagrange.eval_interpolate_at_node u hx.injOn (mem_univ i)⟩

def denominator (L : ι → ℂ) (w : ι → ℝ) : ℝ := ∑ i, Complex.normSq (L i) / w i

def energy (w : ι → ℝ) (u : ι → ℂ) : ℝ := ∑ i, w i * Complex.normSq (u i)

def minimizer (L : ι → ℂ) (w : ι → ℝ) (i : ι) : ℂ :=
  conj (L i) * (↑((denominator L w * w i)⁻¹) : ℂ)

def nextWeight (L : ι → ℂ) (w : ι → ℝ) (i : ι) : ℝ :=
  Complex.normSq (L i) / (denominator L w * w i)

variable [Nonempty ι]

omit [DecidableEq ι] in
theorem denominator_pos (L : ι → ℂ) (w : ι → ℝ)
    (hL : ∀ i, L i ≠ 0) (hw : ∀ i, 0 < w i) : 0 < denominator L w :=
  Finset.sum_pos (fun i _ => div_pos (Complex.normSq_pos.mpr (hL i)) (hw i))
    Finset.univ_nonempty

theorem minimizer_admissible (L : ι → ℂ) (w : ι → ℝ)
    (hL : ∀ i, L i ≠ 0) (hw : ∀ i, 0 < w i) :
    ∑ i, L i * minimizer L w i = 1 := by
  have hD := (denominator_pos L w hL hw).ne'
  calc
    ∑ i, L i * minimizer L w i =
      ∑ i, (↑(denominator L w)⁻¹ : ℂ) * (↑(Complex.normSq (L i) / w i) : ℂ) := by
      apply sum_congr rfl
      intro i _
      simp only [minimizer, ← mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul]
      apply congrArg Complex.ofReal
      ring
    _ = 1 := by rw [← mul_sum, ← Complex.ofReal_sum]; change _ * (↑(denominator L w) : ℂ) = _
                simp [hD]

private theorem point_completion (z p : ℂ) (d w : ℝ) (hd : d ≠ 0) (hw : w ≠ 0) :
    w * Complex.normSq (p - conj z * (↑((d*w)⁻¹) : ℂ)) =
      w * Complex.normSq p - (2/d) * (z*p).re + (1/d^2) * (Complex.normSq z / w) := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  field_simp
  ring

/-- Exact difference of the objective values, valid for every admissible competitor. -/
theorem completion (L : ι → ℂ) (w : ι → ℝ) (u : ι → ℂ)
    (hL : ∀ i, L i ≠ 0) (hw : ∀ i, 0 < w i) (hu : ∑ i, L i * u i = 1) :
    energy w (fun i => u i - minimizer L w i) = energy w u - 1 / denominator L w := by
  have hD := (denominator_pos L w hL hw).ne'
  have hre : ∑ i, (L i * u i).re = 1 := by
    simpa using congrArg Complex.re hu
  unfold energy
  simp_rw [minimizer, point_completion _ _ _ _ hD (hw _).ne']
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hre]
  change _ - _ * 1 + _ * denominator L w = _
  field_simp
  ring

theorem minimizer_energy (L : ι → ℂ) (w : ι → ℝ)
    (hL : ∀ i, L i ≠ 0) (hw : ∀ i, 0 < w i) :
    energy w (minimizer L w) = 1 / denominator L w := by
  have h := completion L w (minimizer L w) hL hw (minimizer_admissible L w hL hw)
  simpa [energy, sub_eq_zero] using h.symm

/-- Unique least-squares values, characterized by the actual GMRES minimization problem. -/
theorem minimizer_iff (L : ι → ℂ) (w : ι → ℝ) (u : ι → ℂ)
    (hL : ∀ i, L i ≠ 0) (hw : ∀ i, 0 < w i) (hu : ∑ i, L i * u i = 1) :
    (∀ v, (∑ i, L i * v i) = 1 → energy w u ≤ energy w v) ↔ u = minimizer L w := by
  have hnonneg (v : ι → ℂ) : 0 ≤ energy w v :=
    sum_nonneg fun i _ => mul_nonneg (hw i).le (Complex.normSq_nonneg _)
  constructor
  · intro hbest
    have hle := hbest _ (minimizer_admissible L w hL hw)
    rw [minimizer_energy L w hL hw] at hle
    have hz : energy w (fun i => u i - minimizer L w i) = 0 :=
      le_antisymm (by rw [completion L w u hL hw hu]; linarith) (hnonneg _)
    funext i
    have hterm := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hw j).le (Complex.normSq_nonneg (u j - minimizer L w j)))).mp hz i (mem_univ i)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (hw i).ne'))
  · rintro rfl v hv
    rw [minimizer_energy L w hL hw]
    have h := hnonneg (fun i => v i - minimizer L w i)
    rwa [completion L w v hL hw hv, sub_nonneg] at h

theorem nextWeight_pos (L : ι → ℂ) (w : ι → ℝ)
    (hL : ∀ i, L i ≠ 0) (hw : ∀ i, 0 < w i) (i : ι) :
    0 < nextWeight L w i :=
  div_pos (Complex.normSq_pos.mpr (hL i)) (mul_pos (denominator_pos L w hL hw) (hw i))

omit [Nonempty ι] in
theorem denominator_next (L : ι → ℂ) (w : ι → ℝ)
    (hL : ∀ i, L i ≠ 0) (hsum : ∑ i, w i = 1) :
    denominator L (nextWeight L w) = denominator L w := by
  calc
    denominator L (nextWeight L w) = ∑ i, denominator L w * w i := by
      apply sum_congr rfl
      intro i _
      unfold nextWeight
      have h := (Complex.normSq_pos.mpr (hL i)).ne'
      field_simp
    _ = denominator L w := by rw [← mul_sum, hsum, mul_one]

theorem weights_two (L : ι → ℂ) (w : ι → ℝ)
    (hL : ∀ i, L i ≠ 0) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) :
    nextWeight L (nextWeight L w) = w := by
  funext i
  rw [nextWeight, denominator_next L w hL hsum, nextWeight]
  have h := (Complex.normSq_pos.mpr (hL i)).ne'
  have hD := (denominator_pos L w hL hw).ne'
  field_simp

def unitFactor (L : ι → ℂ) (w : ι → ℝ) (i : ι) : ℂ :=
  (↑(Real.sqrt (denominator L w)) : ℂ) * minimizer L w i

def phase (z : ℂ) : ℂ := conj z / z

theorem unitFactor_weight (L : ι → ℂ) (w : ι → ℝ)
    (hL : ∀ i, L i ≠ 0) (hw : ∀ i, 0 < w i) (i : ι) :
    Complex.normSq (unitFactor L w i) * w i = nextWeight L w i := by
  have hD := denominator_pos L w hL hw
  simp only [unitFactor, minimizer, map_mul, Complex.normSq_ofReal, Complex.normSq_conj,
    nextWeight]
  have hs := Real.sq_sqrt hD.le
  field_simp [(hw i).ne', hD.ne']
  linear_combination Complex.normSq (L i) * hs

theorem nextWeight_sum (L : ι → ℂ) (w : ι → ℝ)
    (hL : ∀ i, L i ≠ 0) (hw : ∀ i, 0 < w i) :
    ∑ i, nextWeight L w i = 1 := by
  have hD := (denominator_pos L w hL hw).ne'
  calc
    ∑ i, nextWeight L w i =
      ∑ i, (denominator L w)⁻¹ * (Complex.normSq (L i) / w i) := by
      apply sum_congr rfl
      intro i _
      rw [nextWeight]
      ring
    _ = 1 := by rw [← mul_sum]; exact inv_mul_cancel₀ hD

/-- The phase is that of two ordinary cycles on the same matrix. -/
theorem unitFactor_two (L : ι → ℂ) (w : ι → ℝ)
    (hL : ∀ i, L i ≠ 0) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (i : ι) :
    unitFactor L (nextWeight L w) i * unitFactor L w i = phase (L i) := by
  have hD := denominator_pos L w hL hw
  have hD' : (↑(denominator L w) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hw' : (↑(w i) : ℂ) ≠ 0 := by exact_mod_cast (hw i).ne'
  have hnorm : (↑(Complex.normSq (L i)) : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr (hL i)).ne'
  have hsq : (↑(Real.sqrt (denominator L w)) : ℂ)^2 = ↑(denominator L w) := by
    exact_mod_cast Real.sq_sqrt hD.le
  simp only [unitFactor, minimizer, denominator_next L w hL hsum, nextWeight, phase,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_div]
  field_simp [hD', hw', hnorm, hL i]
  linear_combination L i * conj (L i) * hsq +
    (↑(denominator L w) : ℂ) * Complex.mul_conj (L i)

/-- The minimizer for every restart, with the input and the result in spectral coordinates. -/
theorem polynomial_cycle (x : ι → ℂ) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (p : ℂ[X])
    (hd : p.degree < Fintype.card ι) (hp : p.eval 0 = 1) :
    (∀ q : ℂ[X], q.degree < Fintype.card ι → q.eval 0 = 1 →
      energy w (fun i => p.eval (x i)) ≤ energy w (fun i => q.eval (x i))) ↔
    (fun i => p.eval (x i)) = minimizer (cardinal x) w := by
  let L := cardinal x
  have hL : ∀ i, L i ≠ 0 := cardinal_ne_zero x hx h0
  have hpu := (admissible_iff x (fun i => p.eval (x i)) hx).mp ⟨p, hd, hp, fun _ => rfl⟩
  rw [← minimizer_iff L w _ hL hw hpu]
  constructor
  · intro hq v hv
    obtain ⟨q, hqd, hq0, hqv⟩ := (admissible_iff x v hx).mpr hv
    simpa only [hqv] using hq q hqd hq0
  · intro hv q hqd hq0
    exact hv _ ((admissible_iff x _ hx).mp ⟨q, hqd, hq0, fun _ => rfl⟩)

/-- A nonreal cardinal makes the common norm ratio strictly less than one. -/
theorem denominator_gt_one (x : ι → ℂ) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hnr : ∃ i, (cardinal x i).im ≠ 0) : 1 < denominator (cardinal x) w := by
  have hL := cardinal_ne_zero x hx h0
  have hD := denominator_pos _ _ hL hw
  have hc : ∑ i, cardinal x i * 1 = 1 := (admissible_iff x (fun _ => 1) hx).mp
    ⟨1, by simpa using (Fintype.card_pos : 0 < Fintype.card ι), by simp, by simp⟩
  have he : energy w (fun _ => 1) = 1 := by simpa [energy] using hs
  have hmin := (minimizer_iff (cardinal x) w _ hL hw (minimizer_admissible _ _ hL hw)).mpr rfl
  have hminE := minimizer_energy _ _ hL hw
  have hle := hmin (fun _ => 1) hc
  rw [hminE, he] at hle
  have h' : 1 ≤ denominator (cardinal x) w := by
    simpa using (div_le_iff₀ hD).mp hle
  refine lt_of_le_of_ne h' ?_
  intro h1
  have hm : (fun _ : ι => (1 : ℂ)) = minimizer (cardinal x) w :=
    (minimizer_iff _ _ _ hL hw hc).mp (by
      intro v hv
      simpa [he, hminE, ← h1] using hmin v hv)
  obtain ⟨i, hi⟩ := hnr
  have hp := congrArg Complex.im (congrFun hm i)
  simp [minimizer, Complex.mul_im, ← h1] at hp
  exact hi (hp.resolve_right (hw i).ne')

/-- Whenever the grade is at most the restart length, an admissible polynomial
    annihilates the residual at the first cycle. -/
theorem annihilator (x : ι → ℂ) (h0 : ∀ i, x i ≠ 0) (s : ℕ) (hs : Fintype.card ι ≤ s) :
    ∃ p : ℂ[X], p.natDegree ≤ s ∧ p.eval 0 = 1 ∧ ∀ i, p.eval (x i) = 0 := by
  let q := Lagrange.nodal univ x
  have hq : q.eval 0 ≠ 0 := Lagrange.eval_nodal_not_at_node fun i _ => (h0 i).symm
  refine ⟨C (q.eval 0)⁻¹ * q, ?_, by simp [hq], fun i => ?_⟩
  · simpa [q, Lagrange.natDegree_nodal, hq] using
      (Polynomial.natDegree_C_mul_le (q.eval 0)⁻¹ q).trans
        ((show q.natDegree = Fintype.card ι by simp [q, Lagrange.natDegree_nodal]) ▸ hs)
  · simp [q, Lagrange.eval_nodal_at_node]

theorem norm_phase (z : ℂ) (hz : z ≠ 0) : ‖phase z‖ = 1 := by
  simp [phase, hz]

theorem phase_eq_one_iff (z : ℂ) (hz : z ≠ 0) : phase z = 1 ↔ z.im = 0 := by
  rw [phase, div_eq_one_iff_eq hz]
  constructor
  · intro h
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  · intro h
    apply Complex.ext <;> simp [h]

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A unitary scalar orbit in an eigenspace converges precisely when it is constant. -/
theorem parity_converges_iff (z : ℂ) (v : E) (hz : z ≠ 0) (hv : v ≠ 0) :
    (∃ l : E, Tendsto (fun k : ℕ => (phase z)^k • v) atTop (𝓝 l)) ↔ z.im = 0 := by
  constructor
  · rintro ⟨l, hl⟩
    have hnorm (k : ℕ) : ‖(phase z)^k • v‖ = ‖v‖ := by
      simp [norm_smul, norm_pow, norm_phase z hz]
    have hlv : ‖l‖ = ‖v‖ := tendsto_nhds_unique hl.norm (by simpa only [hnorm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖v‖) atTop (𝓝 ‖v‖)))
    have hl0 : l ≠ 0 := norm_ne_zero_iff.mp (hlv ▸ norm_ne_zero_iff.mpr hv)
    have hsucc : Tendsto (fun k : ℕ => (phase z)^k.succ • v) atTop (𝓝 l) :=
      hl.comp (tendsto_add_atTop_nat 1)
    have hmul : Tendsto (fun k : ℕ => (phase z)^k.succ • v) atTop (𝓝 (phase z • l)) := by
      simpa only [pow_succ', mul_smul] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => phase z) atTop (𝓝 (phase z))).smul hl)
    have he : (phase z - 1) • l = 0 := by
      rw [sub_smul, one_smul, ← tendsto_nhds_unique hsucc hmul, sub_self]
    exact (phase_eq_one_iff z hz).mp (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hl0))
  · intro h
    refine ⟨v, ?_⟩
    simp [(phase_eq_one_iff z hz).mpr h]

/-- Squared norm of a residual expressed in mutually orthogonal eigenspaces. -/
def mass (r : ι → E) : ℝ := ∑ i, ‖r i‖^2

def weight (r : ι → E) (i : ι) : ℝ := ‖r i‖^2 / mass r

def direction (r : ι → E) (i : ι) : E := (↑(Real.sqrt (mass r))⁻¹ : ℂ) • r i

/-- Polynomial minimum-residual restarts, expressed on the active orthogonal spectral summands.
    The polynomial may be chosen afresh at each cycle among all admissible minimizers. -/
def IsSpectralRun (x : ι → ℂ) (r : ℕ → ι → E) (p : ℕ → ℂ[X]) : Prop :=
  ∀ k, (p k).degree < Fintype.card ι ∧ (p k).eval 0 = 1 ∧
    (∀ q : ℂ[X], q.degree < Fintype.card ι → q.eval 0 = 1 →
      mass (fun i => (p k).eval (x i) • r k i) ≤ mass (fun i => q.eval (x i) • r k i)) ∧
    ∀ i, r (k+1) i = (p k).eval (x i) • r k i

private theorem mass_pos (r : ι → E) (hr : ∀ i, r i ≠ 0) : 0 < mass r :=
  sum_pos (fun i _ => pow_pos (norm_pos_iff.mpr (hr i)) _) univ_nonempty

private theorem weight_pos (r : ι → E) (hr : ∀ i, r i ≠ 0) (i : ι) : 0 < weight r i :=
  div_pos (pow_pos (norm_pos_iff.mpr (hr i)) _) (mass_pos r hr)

private theorem weight_sum (r : ι → E) (hr : ∀ i, r i ≠ 0) : ∑ i, weight r i = 1 := by
  simp only [weight, ← sum_div]
  exact div_self (mass_pos r hr).ne'

private theorem weighted_mass (r : ι → E) (u : ι → ℂ) :
    energy (weight r) u = mass (fun i => u i • r i) / mass r := by
  unfold energy mass
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  simp only [norm_smul, mul_pow, weight, mass, Complex.sq_norm]
  ring

section Run

variable (x : ι → ℂ) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (r : ℕ → ι → E) (p : ℕ → ℂ[X]) (hr : IsSpectralRun x r p) (hr0 : ∀ i, r 0 i ≠ 0)

include hx h0 hr in
private theorem restart_values (k : ℕ) (hactive : ∀ i, r k i ≠ 0) :
    (fun i => (p k).eval (x i)) = minimizer (cardinal x) (weight (r k)) := by
  obtain ⟨hd, hp, hbest, _⟩ := hr k
  apply (polynomial_cycle x hx h0 _ (weight_pos _ hactive) (p k) hd hp).mp
  intro q hqd hq
  simpa only [weighted_mass] using
    div_le_div_of_nonneg_right (hbest q hqd hq) (mass_pos _ hactive).le

include hx h0 hr hr0 in
theorem all_active (k : ℕ) : ∀ i, r k i ≠ 0 := by
  induction k with
  | zero => exact hr0
  | succ k hk =>
    intro i
    have he := congrFun (restart_values x hx h0 r p hr k hk) i
    rw [(hr k).2.2.2 i, he]
    apply smul_ne_zero _ (hk i)
    unfold minimizer
    apply mul_ne_zero
    · simpa using cardinal_ne_zero x hx h0 i
    · exact_mod_cast inv_ne_zero (mul_pos
        (denominator_pos _ _ (cardinal_ne_zero x hx h0) (weight_pos _ hk))
        (weight_pos _ hk i)).ne'

include hx h0 hr hr0 in
private theorem mass_next (k : ℕ) :
    mass (r (k+1)) = mass (r k) / denominator (cardinal x) (weight (r k)) := by
  have hk := all_active x hx h0 r p hr hr0 k
  have he : (fun i => (p k).eval (x i) • r k i) = r (k+1) :=
    funext fun i => ((hr k).2.2.2 i).symm
  have hu := weighted_mass (r k) (fun i => (p k).eval (x i))
  rw [he] at hu
  have hv := minimizer_energy _ _ (cardinal_ne_zero x hx h0) (weight_pos _ hk)
  rw [restart_values x hx h0 r p hr k hk, hv] at hu
  have hm := (mass_pos _ hk).ne'
  have hD := (denominator_pos _ _ (cardinal_ne_zero x hx h0) (weight_pos _ hk)).ne'
  field_simp [hm, hD] at hu ⊢
  linarith

include hx h0 hr hr0 in
theorem weights_next (k : ℕ) :
    weight (r (k+1)) = nextWeight (cardinal x) (weight (r k)) := by
  have hk := all_active x hx h0 r p hr hr0 k
  have hD := denominator_pos _ _ (cardinal_ne_zero x hx h0) (weight_pos _ hk)
  funext i
  have hw := weight_pos _ hk i
  have hf := congrFun (restart_values x hx h0 r p hr k hk) i
  have hg := unitFactor_weight _ _ (cardinal_ne_zero x hx h0) (weight_pos _ hk) i
  rw [← hg]
  simp only [unitFactor, map_mul, Complex.normSq_ofReal]
  rw [← hf, weight, (hr k).2.2.2 i, norm_smul, mul_pow, Complex.sq_norm,
    mass_next x hx h0 r p hr hr0 k]
  rw [weight]
  have hs := Real.sq_sqrt hD.le
  field_simp [(mass_pos _ hk).ne', hD.ne']
  linear_combination -Complex.normSq ((p k).eval (x i)) * ‖r k i‖^2 * hs

include hx h0 hr hr0 in
private theorem denominator_invariant (k : ℕ) :
    denominator (cardinal x) (weight (r k)) = denominator (cardinal x) (weight (r 0)) := by
  induction k with
  | zero => rfl
  | succ k ih => rwa [weights_next x hx h0 r p hr hr0 k, denominator_next _ _
      (cardinal_ne_zero x hx h0) (weight_sum _ (all_active x hx h0 r p hr hr0 k))]

include hx h0 hr hr0 in
theorem run_ratio (k : ℕ) :
    Real.sqrt (mass (r (k+1))) / Real.sqrt (mass (r k)) =
      (Real.sqrt (denominator (cardinal x) (weight (r 0))))⁻¹ := by
  have hk := all_active x hx h0 r p hr hr0 k
  rw [mass_next x hx h0 r p hr hr0 k, denominator_invariant x hx h0 r p hr hr0 k,
    Real.sqrt_div (mass_pos _ hk).le]
  field_simp [(Real.sqrt_pos.mpr (mass_pos _ hk)).ne']

include hx h0 hr hr0 in
theorem run_weights_two (k : ℕ) : weight (r (k+2)) = weight (r k) := by
  rw [weights_next x hx h0 r p hr hr0 (k+1), weights_next x hx h0 r p hr hr0 k]
  have hk := all_active x hx h0 r p hr hr0 k
  exact weights_two _ _ (cardinal_ne_zero x hx h0) (weight_pos _ hk) (weight_sum _ hk)

include hx h0 hr hr0 in
private theorem directions_next (k : ℕ) (i : ι) : direction (r (k+1)) i =
    unitFactor (cardinal x) (weight (r k)) i • direction (r k) i := by
  have hk := all_active x hx h0 r p hr hr0 k
  rw [direction, (hr k).2.2.2 i, congrFun (restart_values x hx h0 r p hr k hk) i,
    direction, smul_smul, smul_smul, mass_next x hx h0 r p hr hr0 k,
    Real.sqrt_div (mass_pos _ hk).le, unitFactor]
  congr 1
  push_cast
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

include hx h0 hr hr0 in
theorem run_phases_two (k : ℕ) (i : ι) :
    direction (r (k+2)) i = phase (cardinal x i) • direction (r k) i := by
  rw [directions_next x hx h0 r p hr hr0 (k+1), directions_next x hx h0 r p hr hr0 k,
    weights_next x hx h0 r p hr hr0 k, smul_smul]
  have hk := all_active x hx h0 r p hr hr0 k
  rw [unitFactor_two _ _ (cardinal_ne_zero x hx h0) (weight_pos _ hk) (weight_sum _ hk)]

include hx h0 hr hr0 in
theorem run_phase_power (j k : ℕ) (i : ι) :
    direction (r (2*k+j)) i = (phase (cardinal x i))^k • direction (r j) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+j = 2*k+j+2 by omega, run_phases_two x hx h0 r p hr hr0,
      ih, pow_succ', mul_smul]

include hx h0 hr hr0 in
theorem run_parity_convergence (j : ℕ) :
    (∃ y : ι → E, Tendsto (fun k : ℕ => direction (r (2*k+j))) atTop (𝓝 y)) ↔
      ∀ i, (cardinal x i).im = 0 := by
  have he (k : ℕ) : direction (r (2*k+j)) =
      fun i => phase (cardinal x i)^k • direction (r j) i :=
    funext (run_phase_power x hx h0 r p hr hr0 j k)
  simp only [he]
  constructor
  · rintro ⟨y, hy⟩ i
    apply (parity_converges_iff (cardinal x i) _ (cardinal_ne_zero x hx h0 i) _).mp
      ⟨y i, (tendsto_pi_nhds.mp hy) i⟩
    apply smul_ne_zero _ (all_active x hx h0 r p hr hr0 j i)
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr (mass_pos _ (all_active x hx h0 r p hr hr0 j))).ne'
  · intro hi
    refine ⟨direction (r j), tendsto_pi_nhds.mpr fun i => ?_⟩
    simp [(phase_eq_one_iff _ (cardinal_ne_zero x hx h0 i)).mpr (hi i)]

end Run

/-- Every full-grade initial residual has a nonterminating minimum-residual trajectory.
    The minimizing polynomial is constructed by Lagrange interpolation at every step. -/
theorem exists_run (x : ι → ℂ) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (u : ι → E) (hactive : ∀ i, u i ≠ 0) :
    ∃ (r : ℕ → ι → E) (p : ℕ → ℂ[X]), r 0 = u ∧ IsSpectralRun x r p := by
  let values := fun v : ι → E => minimizer (cardinal x) (weight v)
  let step := fun (v : ι → E) (i : ι) => values v i • v i
  let r : ℕ → ι → E := fun k => step^[k] u
  let p := fun k => Lagrange.interpolate univ x (values (r k))
  have hstep (k : ℕ) : r (k+1) = step (r k) := Function.iterate_succ_apply' _ _ _
  have hn (k : ℕ) : ∀ i, r k i ≠ 0 := by
    induction k with
    | zero => exact hactive
    | succ k hk =>
      intro i
      rw [hstep]
      apply smul_ne_zero _ (hk i)
      exact mul_ne_zero (by simpa using cardinal_ne_zero x hx h0 i)
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (mul_pos (denominator_pos _ _
          (cardinal_ne_zero x hx h0) (weight_pos _ hk)) (weight_pos _ hk i)).ne'))
  refine ⟨r, p, rfl, fun k => ?_⟩
  have hd : (p k).degree < Fintype.card ι :=
    by simpa [p] using Lagrange.degree_interpolate_lt (values (r k)) (s := univ) (v := x) hx.injOn
  have hp : (p k).eval 0 = 1 := by
    rw [show p k = _ from rfl, eval_interpolant]
    exact minimizer_admissible _ _ (cardinal_ne_zero x hx h0) (weight_pos _ (hn k))
  have hvalues (i : ι) : (p k).eval (x i) = values (r k) i :=
    Lagrange.eval_interpolate_at_node _ hx.injOn (mem_univ i)
  have hbest := (polynomial_cycle x hx h0 _ (weight_pos _ (hn k)) (p k) hd hp).mpr (funext hvalues)
  refine ⟨hd, hp, fun q hqd hq => ?_, fun i => ?_⟩
  · have hh := hbest q hqd hq
    simp only [weighted_mass] at hh
    exact (div_le_div_iff_of_pos_right (mass_pos _ (hn k))).mp hh
  · rw [hvalues, hstep]

end ForsytheKrylov.Normal
