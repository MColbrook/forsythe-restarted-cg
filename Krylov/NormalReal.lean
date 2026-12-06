module

public import Krylov.NormalMatrix

/-! # Real and complex polynomial minimization for real input data

Taking real parts of polynomial coefficients gives the real part of the updated
residual. Thus a real least-squares cycle also minimizes over complex competitors.
-/

@[expose] public section
noncomputable section
open Polynomial Matrix ComplexConjugate
open scoped BigOperators

namespace ForsytheKrylov.NormalReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def embed (v : ι → ℝ) : ι → ℂ := fun i => ↑(v i)

def coeffRe (q : ℂ[X]) : ℝ[X] :=
  q.sum fun k a => monomial k a.re

@[simp] theorem coeffRe_coeff (q : ℂ[X]) (i : ℕ) : (coeffRe q).coeff i = (q.coeff i).re := by
  classical
  unfold coeffRe Polynomial.sum
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; simp [Polynomial.notMem_support_iff.mp hi]

theorem coeffRe_degree (q : ℂ[X]) : (coeffRe q).degree ≤ q.degree := by
  apply (Polynomial.degree_le_iff_coeff_zero _ _).mpr
  intro i hi
  simp [Polynomial.coeff_eq_zero_of_degree_lt hi]

theorem coeffRe_add (p q : ℂ[X]) : coeffRe (p+q) = coeffRe p + coeffRe q := by ext; simp

theorem coeffRe_monomial (k : ℕ) (a : ℂ) : coeffRe (monomial k a) = monomial k a.re := by
  ext i
  by_cases h : k = i <;> simp [Polynomial.coeff_monomial, h]

theorem coeffRe_zero (q : ℂ[X]) (h : q.eval 0 = 1) : (coeffRe q).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeffRe_coeff, Polynomial.coeff_zero_eq_eval_zero, h]
  rfl

private theorem cast_power (A : Matrix ι ι ℝ) (k : ℕ) (v : ι → ℝ) (i : ι) :
    ((A.map Complex.ofRealHom)^k *ᵥ embed v) i = (↑((A^k *ᵥ v) i) : ℂ) := by
  have hh := Complex.ofRealHom.map_mulVec (A^k) v i
  have hm : (A^k).map Complex.ofRealHom = (A.map Complex.ofRealHom)^k :=
    map_pow (Complex.ofRealHom.mapMatrix (m := ι)) A k
  change ((A.map Complex.ofRealHom)^k *ᵥ (fun j => (v j : ℂ))) i = _
  simpa only [hm, embed, Function.comp_def, Complex.ofRealHom_eq_coe] using hh.symm

theorem action_re (A : Matrix ι ι ℝ) (v : ι → ℝ) (q : ℂ[X]) (i : ι) :
    (((aeval (A.map Complex.ofRealHom) q) *ᵥ embed v) i).re =
      ((aeval A (coeffRe q)) *ᵥ v) i := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [coeffRe_add, Matrix.add_mulVec, hp, hq]
  | monomial k a =>
    rw [coeffRe_monomial]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, cast_power]
    simp [Complex.mul_re]

theorem cast_action (A : Matrix ι ι ℝ) (v : ι → ℝ) (q : ℝ[X]) :
    (aeval (A.map Complex.ofRealHom) (q.map Complex.ofRealHom)) *ᵥ embed v =
      embed ((aeval A q) *ᵥ v) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, Matrix.add_mulVec, hp, hq]
    funext i
    simp [embed]
  | monomial k a =>
    funext i
    rw [Polynomial.map_monomial]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, cast_power, embed]
    simp

theorem mass_embed (v : ι → ℝ) : Normal.mass (embed v) = Normal.mass v := by
  simp [Normal.mass, embed]

theorem mass_realPart_le (A : Matrix ι ι ℝ) (v : ι → ℝ) (q : ℂ[X]) :
    Normal.mass ((aeval A (coeffRe q)) *ᵥ v) ≤
      Normal.mass ((aeval (A.map Complex.ofRealHom) q) *ᵥ embed v) := by
  apply Finset.sum_le_sum
  intro i _
  rw [← action_re, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

def IsRealRun (A : Matrix ι ι ℝ) (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) : Prop :=
  ∀ k, (p k).degree < Fintype.card ι ∧ (p k).eval 0 = 1 ∧
    (∀ q : ℝ[X], q.degree < Fintype.card ι → q.eval 0 = 1 →
      Normal.mass ((aeval A (p k)) *ᵥ r k) ≤ Normal.mass ((aeval A q) *ᵥ r k)) ∧
    r (k+1) = (aeval A (p k)) *ᵥ r k

theorem realRun_to_complex {m : ℕ} (r : ℕ → NormalMatrix.Ix m → ℝ) (p : ℕ → ℝ[X])
    (h : IsRealRun (NormalMatrix.realMatrix m) r p) :
    NormalMatrix.IsMatrixRun (fun k => embed (r k)) (fun k => (p k).map Complex.ofRealHom) := by
  intro k
  obtain ⟨hd,h0,hmin,hrec⟩ := h k
  refine ⟨(Polynomial.degree_map_le).trans_lt hd, ?_, ?_, ?_⟩
  · simpa using congrArg Complex.ofReal h0
  · intro q hqd hq0
    change Normal.mass ((aeval ((NormalMatrix.realMatrix m).map Complex.ofRealHom)
      ((p k).map Complex.ofRealHom)) *ᵥ embed (r k)) ≤ _
    rw [cast_action, mass_embed]
    exact (hmin (coeffRe q) ((coeffRe_degree q).trans_lt hqd) (coeffRe_zero q hq0)).trans
      (mass_realPart_le _ _ q)
  · simpa [NormalMatrix.matrix, cast_action] using congrArg embed hrec

def FullGrade (A : Matrix ι ι ℝ) (v : ι → ℝ) : Prop :=
  ∀ q : ℝ[X], q.degree < Fintype.card ι → (aeval A q) *ᵥ v = 0 → q = 0

theorem fullGrade_iff_complex {m : ℕ} (v : NormalMatrix.Ix m → ℝ) :
    FullGrade (NormalMatrix.realMatrix m) v ↔ NormalMatrix.FullGrade (embed v) := by
  let A := NormalMatrix.realMatrix m
  constructor
  · intro hv q hd hkill
    have re_zero (q : ℂ[X]) (hqd : q.degree < Fintype.card (NormalMatrix.Ix m))
        (h : (aeval (A.map Complex.ofRealHom) q) *ᵥ embed v = 0) : coeffRe q = 0 := by
      apply hv _ ((coeffRe_degree q).trans_lt hqd)
      funext i
      rw [← action_re, h]; rfl
    have hre := re_zero q hd hkill
    have hq' : (aeval (A.map Complex.ofRealHom) (C (-Complex.I)*q)) *ᵥ embed v = 0 := by
      rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mulVec]
      change _ • ((aeval (NormalMatrix.matrix m) q) *ᵥ embed v) = _
      rw [hkill, smul_zero]
    have hdeg : (C (-Complex.I)*q).degree = q.degree :=
      Polynomial.degree_C_mul (neg_ne_zero.mpr Complex.I_ne_zero)
    have him := re_zero _ (hdeg.trans_lt hd) hq'
    ext i
    apply Complex.ext
    · simpa using congrArg (fun a : ℝ[X] => a.coeff i) hre
    · simpa [Complex.mul_re] using congrArg (fun a : ℝ[X] => a.coeff i) him
  · intro hv q hd hkill
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [Polynomial.map_zero]
    apply hv _ (Polynomial.degree_map_le.trans_lt hd)
    change ((aeval (A.map Complex.ofRealHom) (q.map Complex.ofRealHom)) *ᵥ embed v) = _
    rw [cast_action, hkill]
    funext i; simp [embed]

def normalized (v : ι → ℝ) := (Real.sqrt (Normal.mass v))⁻¹ • v

private theorem normalized_cast {m : ℕ} (v : NormalMatrix.Ix m → ℝ) :
    NormalMatrix.normalized (embed v) = embed (normalized v) := by
  funext i
  simp [NormalMatrix.normalized, normalized, mass_embed, embed]

theorem real_circle {m : ℕ} (r : ℕ → NormalMatrix.Ix m → ℝ) (p : ℕ → ℝ[X])
    (hr : IsRealRun (NormalMatrix.realMatrix m) r p) (hg : FullGrade (NormalMatrix.realMatrix m) (r 0))
    (j : ℕ) :
    ∃ g : Circle → (NormalMatrix.Ix m → ℝ), Continuous g ∧ Function.Injective g ∧
      {y | ∃ f : ℕ → ℕ, StrictMono f ∧
        Filter.Tendsto (fun k => normalized (r (2*f k+j))) Filter.atTop (nhds y)} = Set.range g := by
  let u := fun k => embed (r k)
  have hc := realRun_to_complex r p hr
  have hg' := (fullGrade_iff_complex (r 0)).mp hg
  obtain ⟨g,hgcont,hginj,hset⟩ := NormalMatrix.matrix_circle u _ hc hg' j
  have hy (k : ℕ) : NormalMatrix.normalized (u k) = embed (normalized (r k)) := normalized_cast _
  have hreal (z : Circle) (i : NormalMatrix.Ix m) : (g z i).im = 0 := by
    have hmem : g z ∈ Set.range g := ⟨z,rfl⟩
    rw [← hset] at hmem
    obtain ⟨f,_,ht⟩ := hmem
    have hit := Complex.continuous_im.tendsto (g z i) |>.comp ((tendsto_pi_nhds.mp ht) i)
    exact tendsto_nhds_unique hit (by simpa only [Function.comp_def, hy, embed, Complex.ofReal_im]
      using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0)))
  let gR := fun (z : Circle) i => (g z i).re
  have hem (z : Circle) : embed (gR z) = g z := by
    funext i
    apply Complex.ext <;> simp [embed, gR, hreal]
  refine ⟨gR,continuous_pi fun i => Complex.continuous_re.comp ((continuous_apply i).comp hgcont),
    fun a b h => hginj ((hem a).symm.trans ((congrArg embed h).trans (hem b))), ?_⟩
  ext y
  constructor
  · rintro ⟨f,hf,ht⟩
    have hce : embed y ∈ Set.range g := by
      rw [← hset]
      refine ⟨f,hf,tendsto_pi_nhds.mpr fun i => ?_⟩
      simpa only [hy, embed, Function.comp_def] using
        Complex.continuous_ofReal.tendsto (y i) |>.comp ((tendsto_pi_nhds.mp ht) i)
    obtain ⟨z,hz⟩ := hce
    exact ⟨z, funext fun i => by simpa [gR,embed] using congrArg Complex.re (congrFun hz i)⟩
  · rintro ⟨z,rfl⟩
    have hh : g z ∈ Set.range g := ⟨z,rfl⟩
    rw [← hset] at hh
    obtain ⟨f,hf,ht⟩ := hh
    refine ⟨f,hf,tendsto_pi_nhds.mpr fun i => ?_⟩
    simpa only [hy, embed, Function.comp_def, gR, Complex.ofReal_re] using
      Complex.continuous_re.tendsto (g z i) |>.comp ((tendsto_pi_nhds.mp ht) i)

private theorem mass_parts (z : ι → ℂ) :
    Normal.mass z = Normal.mass (fun i => (z i).re) + Normal.mass (fun i => (z i).im) := by
  unfold Normal.mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  ring

theorem exists_realRun {m : ℕ} (v : NormalMatrix.Ix m → ℝ) (hg : FullGrade (NormalMatrix.realMatrix m) v) :
    ∃ (r : ℕ → NormalMatrix.Ix m → ℝ) (p : ℕ → ℝ[X]), r 0 = v ∧
      IsRealRun (NormalMatrix.realMatrix m) r p := by
  let A := NormalMatrix.realMatrix m
  obtain ⟨u,q,hu,hr⟩ := NormalMatrix.exists_matrixRun (embed v) ((fullGrade_iff_complex v).mp hg)
  let r := fun k i => (u k i).re
  let p := fun k => coeffRe (q k)
  have hstart : r 0 = v := by funext i; simp [r,hu,embed]
  have hp (k) : (p k).degree < Fintype.card (NormalMatrix.Ix m) :=
    (coeffRe_degree _).trans_lt (hr k).1
  have h0 (k) : (p k).eval 0 = 1 := coeffRe_zero _ (hr k).2.1
  have hpC (k) : ((p k).map Complex.ofRealHom).eval 0 = 1 := by simpa using congrArg Complex.ofReal (h0 k)
  have hrec (k) (hk : u k = embed (r k)) : r (k+1) = ((aeval A (p k)) *ᵥ r k) := by
    funext i
    change (u (k+1) i).re = _
    rw [(hr k).2.2.2,hk]
    exact action_re A (r k) (q k) i
  have hall (k : ℕ) : u k = embed (r k) := by
    induction k with
    | zero => rw [hstart,hu]
    | succ k ih =>
      have hmin := (hr k).2.2.1 ((p k).map Complex.ofRealHom) (Polynomial.degree_map_le.trans_lt (hp k)) (hpC k)
      rw [← (hr k).2.2.2, ih] at hmin
      change Normal.mass (u (k+1)) ≤ Normal.mass ((aeval (A.map Complex.ofRealHom)
        ((p k).map Complex.ofRealHom)) *ᵥ embed (r k)) at hmin
      rw [cast_action, mass_embed, ← hrec k ih, mass_parts] at hmin
      have hmass : Normal.mass (fun i => (u (k+1) i).im) ≤ 0 := by
        change _ + _ ≤ Normal.mass (fun i => (u (k+1) i).re) at hmin
        linarith
      funext i
      apply Complex.ext
      · rfl
      · change (u (k+1) i).im = 0
        have hterm := Finset.single_le_sum (f := fun i => ‖(u (k+1) i).im‖^2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i)
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (u (k+1) i).im, hterm.trans hmass])
  refine ⟨r,p,hstart,fun k => ⟨hp k,h0 k,fun t htd ht0 => ?_, hrec k (hall k)⟩⟩
  have htC : (t.map Complex.ofRealHom).eval 0 = 1 := by simpa using congrArg Complex.ofReal ht0
  have hmin := (hr k).2.2.1 (t.map Complex.ofRealHom) (Polynomial.degree_map_le.trans_lt htd) htC
  rw [← (hr k).2.2.2,hall (k+1),hall k,mass_embed] at hmin
  change Normal.mass (r (k+1)) ≤ Normal.mass ((aeval (A.map Complex.ofRealHom)
      (t.map Complex.ofRealHom)) *ᵥ embed (r k)) at hmin
  rw [cast_action,mass_embed,hrec k (hall k)] at hmin
  exact hmin

end ForsytheKrylov.NormalReal
