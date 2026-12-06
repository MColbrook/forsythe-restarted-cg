module
public import Krylov.HermitianInterpolator
public import RestartedCG.SixNodeOuterLogCancellation
public import RestartedCG.SixNodeConvergenceCluster

/-! # The six positive-level reciprocal nodes at restart length three

The two reflected residual cubics have product equal to a convex
combination of the nodal polynomial and the sixth power. Reflection in
the interpolation identity changes each cardinal coefficient by a
strictly positive sixth power. Thus the signs in the outer-gap
logarithmic comparison are the signs of the usual cardinal polynomials.
-/
@[expose] public section
noncomputable section
open Filter Polynomial RestartedCG Set
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian

theorem six_reflected_factor (e : Fin 6 → ℝ) (he : StrictMono e) (Pe Po : ℝ[X])
    (hp : admissible 3 Pe) (hq : admissible 3 Po) (h : ℝ) (he0 : ∀ i, e i ≠ 0)
    (hJ : ∀ i, (Pe*Po).eval (e i)⁻¹=h) :
    reflect 3 Pe * reflect 3 Po =
      C h * X^6 + C (1-h) * Lagrange.nodal Finset.univ e := by
  let D := Lagrange.nodal Finset.univ e
  have hD : D.IsMonicOfDegree 6 := ⟨by simp [D,Lagrange.natDegree_nodal], Lagrange.nodal_monic⟩
  have hP : (reflect 3 Pe*reflect 3 Po).IsMonicOfDegree 6 :=
    (show (reflect 3 Pe).IsMonicOfDegree 3 from ⟨(reflected_monic hp).2,(reflected_monic hp).1⟩).mul
      (show (reflect 3 Po).IsMonicOfDegree 3 from ⟨(reflected_monic hq).2,(reflected_monic hq).1⟩)
  have hM : (C h*X^6+C (1-h)*D).IsMonicOfDegree 6 := by
    apply (isMonicOfDegree_iff _ _).mpr
    refine ⟨(natDegree_add_le _ _).trans (max_le ?_ ?_),?_⟩
    · exact (natDegree_mul_le.trans (by simp))
    · exact natDegree_mul_le.trans (by simp [hD.natDegree_eq])
    · rw [coeff_add,coeff_C_mul,coeff_C_mul,((isMonicOfDegree_iff _ _).mp hD).2]; simp
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ he.injective
  · intro i
    simp only [eval_sub,eval_mul,eval_add,eval_C,eval_pow,eval_X,Lagrange.eval_nodal_at_node (Finset.mem_univ i),mul_zero,add_zero,
      reverse_eval hp.2 (he0 i),reverse_eval hq.2 (he0 i)]
    have hl := hJ i
    rw [eval_mul] at hl
    linear_combination (e i)^6 * hl
  · simpa using hP.natDegree_sub_lt (by decide) hM

/-- At an exterior reciprocal node and at any zero of either reflected
phase polynomial the six-node nodal product is strictly negative. -/
theorem six_nodal_negative (e : Fin 6 → ℝ) (he : StrictMono e) (Pe Po : ℝ[X])
    (hp : admissible 3 Pe) (hq : admissible 3 Po) {h : ℝ} (hh : 0 < h) (hh1 : h < 1)
    (he0 : ∀ i, e i ≠ 0) (hJ : ∀ i, (Pe*Po).eval (e i)⁻¹=h) :
    let D := Lagrange.nodal Finset.univ e
    (∀ g, g≠0 → (Pe*Po).eval g⁻¹ = -h → D.eval g < 0) ∧
    (∀ g, ((reflect 3 Pe).IsRoot g ∨ (reflect 3 Po).IsRoot g) → D.eval g < 0) := by
  intro D
  have hid g := congrArg (Polynomial.eval g) (six_reflected_factor e he Pe Po hp hq h he0 hJ)
  change ∀ g, _ at hid
  simp only [eval_mul,eval_add,eval_C,eval_pow,eval_X] at hid
  have heq (g : ℝ) : (reflect 3 Pe).eval g*(reflect 3 Po).eval g=h*g^6+(1-h)*D.eval g := hid g
  constructor
  · intro g hg hg'
    have hv := heq g
    rw [reverse_eval hp.2 hg,reverse_eval hq.2 hg] at hv
    rw [eval_mul] at hg'
    by_contra! hn
    have ha := mul_nonneg (sub_nonneg.mpr hh1.le) hn
    have hb := mul_pos hh (by positivity : 0 < g^6)
    nlinarith only [hv,ha,hb,show (g^3*Pe.eval g⁻¹)*(g^3*Po.eval g⁻¹)= -h*g^6 by
      linear_combination g^6*hg']
  · intro g hg
    have hv := heq g
    have hr : (reflect 3 Pe).eval g*(reflect 3 Po).eval g=0 := mul_eq_zero.mpr hg
    rw [hr] at hv
    have hg0 : g≠0 := by
      rintro rfl
      have hd0 : D.eval 0≠0 := by
        rw [show D=Lagrange.nodal Finset.univ e from rfl,Lagrange.eval_nodal]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (he0 i).symm
      have h1 := mul_ne_zero (sub_ne_zero.mpr hh1.ne') hd0
      simp only [zero_pow (by decide : (6:ℕ)≠0),mul_zero,zero_add] at hv
      exact h1 hv.symm
    by_contra! hn
    have ha := mul_nonneg (sub_nonneg.mpr hh1.le) hn
    have hb := mul_pos hh (by positivity : 0 < g^6)
    linarith

theorem six_outer_loss {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ}
    {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]} (hx : Function.Injective x)
    (hx0 : ∀ i, x i≠0) (r : SignedRun 3 x y p) (hp : ∀ k i, 0 < weights y k i)
    {Q : ℝ[X]} {h : ℝ} (hh1 : h < 1)
    (hH : Tendsto (fun k => energy x (weights y k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j, Tendsto (fun k => (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j)))
    (f : Fin 6 ↪ ι) (g : ι) (hg : g ∉ range f)
    (hJ : ∀ i, Q.eval (x (f i))=h) (hgQ : Q.eval (x g) = -h)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {b : ℕ} {W : ι → ℝ}
    (hW : Tendsto (fun k => weights y (2*φ k+b)) atTop (𝓝 W)) :
    let e := fun i => (x (f i))⁻¹
    let t := (x g)⁻¹
    let D := Lagrange.nodal Finset.univ e
    StrictMono e → D.eval t < 0 →
    (t ∈ Ioo (e 0) (e 1) → W (f 2)=0 ∨ W (f 4)=0) ∧
    (t ∈ Ioo (e 4) (e 5) → W (f 1)=0 ∨ W (f 3)=0) := by
  intro e t D he hd
  let J := Finset.univ.image f
  let L := fun i => D.eval t/((t-e i)*D.derivative.eval (e i))
  let jof := Function.invFun f
  let a := fun i => if i=g then (1:ℝ) else (e (jof i)/t)^6*L (jof i)
  have hi (i : Fin 6) : f i ≠g := fun h => hg ⟨i,h⟩
  have ha i : a (f i)=(e i/t)^6*L i := by simp [a,hi i,jof,Function.leftInverse_invFun f.injective i]
  have hag : a g=1 := by simp [a]
  have ht : t ≠ 0 := inv_ne_zero (hx0 g)
  have he0 i : e i ≠0 := inv_ne_zero (hx0 (f i))
  have htg i : t ≠ e i := fun h => hi i (hx (inv_injective h).symm)
  have hcancel (F : ℝ[X]) (h0 : F.eval 0=0) (hdeg : F.natDegree ≤ 6) :
      (∑ i∈J,a i*F.eval (x i))=∑ i∈({g} : Finset ι),a i*F.eval (x i) := by
    rw [Finset.sum_singleton,hag,one_mul]
    simp only [J,Finset.sum_image f.injective.injOn,ha]
    have hc := sixNodeCardinalReproduction e t (reflect 6 F) he htg (reflect_variation (by decide) F h0 hdeg)
    have hrev (i : Fin 6) : (reflect 6 F).eval (e i)=e i^6*F.eval (x (f i)) := by
      simpa [e] using reverse_eval hdeg (he0 i)
    have hrev' : (reflect 6 F).eval t=t^6*F.eval (x g) := by simpa [t] using reverse_eval hdeg ht
    change (∑ i, L i*(reflect 6 F).eval (e i))=(reflect 6 F).eval t at hc
    simp only [hrev,hrev'] at hc
    apply (mul_right_cancel₀ (pow_ne_zero 6 ht))
    rw [Finset.sum_mul]
    convert hc.trans (mul_comm _ _) using 1
    apply Finset.sum_congr rfl; intro i _
    field_simp
  have hdis : Disjoint J ({g}:Finset ι) := by
    apply Finset.disjoint_left.mpr
    intro i h1 h2
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h1
    exact hi j (Finset.mem_singleton.mp h2)
  obtain ⟨i,hiJ,hneg,hzero⟩ := interpolation_log_obstruction hx hx0 r hh1 hH hQ J {g} a hdis
    (by intro i h1; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h1; exact hJ j)
    (by simpa only [Finset.mem_singleton,forall_eq] using hgQ)
    (fun k i _ => hp k i) (by simp [hag]) (by simp [hag]) hcancel hφ hW
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hiJ
  rw [ha] at hneg
  have hn : L j<0 := neg_of_mul_neg_right hneg
    (by positivity : 0 ≤ (e j/t)^6)
  obtain ⟨hl,hr⟩ := sixNodeOuterLagrangeSigns e t he hd
  constructor
  · intro h
    rcases (hl h j).mp hn with rfl | rfl
    · exact Or.inl hzero
    · exact Or.inr hzero
  · intro h
    rcases (hr h j).mp hn with rfl | rfl
    · exact Or.inl hzero
    · exact Or.inr hzero

end ForsytheKrylov.Hermitian
