module
public import Krylov.HermitianReciprocalSet
public import Krylov.HermitianInterpolator
public import RestartedCG.FiveNodeTestIntervalStatement
/-! # Physical weights and the reflected cubic residual polynomial -/
@[expose] public section
noncomputable section
open RestartedCG Filter Set Polynomial
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian

theorem coefficient_le_euclidean (d : ℕ) (p : ℝ[X]) (hp : p.natDegree≤d) (j : ℕ) :
    |p.coeff j| ≤ euclideanCoefficientNorm d p := by
  by_cases hj : j∈Finset.range (d+1)
  · have ht : 0 ≤ ∑ j∈Finset.range (d+1),p.coeff j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs := Finset.single_le_sum (f:=fun j => p.coeff j^2) (fun _ _ => sq_nonneg _) hj
    change |p.coeff j| ≤ Real.sqrt _
    nlinarith [Real.sq_sqrt ht,sq_abs (p.coeff j),abs_nonneg (p.coeff j), Real.sqrt_nonneg (∑ j∈Finset.range (d+1),p.coeff j^2)]
  · have h : ¬j<d+1 := fun ht => hj (Finset.mem_range.mpr ht)
    rw [coeff_eq_zero_of_natDegree_lt (by omega),abs_zero]
    exact Real.sqrt_nonneg _

theorem tilt_identity (t u : ℝ) (F : ℝ[X]) (hp : admissible 3 F) (ht : t≠0) :
    ((t⁻¹)^6*u)*(reflect 3 F).eval t=u*F.eval t⁻¹*(t⁻¹)^3 := by
  rw [reverse_eval hp.2 ht]; field_simp

theorem reflected_product_eval (t : ℝ) (ht : t≠0) (p q : ℝ[X]) (hp : admissible 3 p) (hq : admissible 3 q) :
    (reflect 3 p*reflect 3 q).eval t = (p*q).eval t⁻¹*t^6 := by
  rw [eval_mul,eval_mul,reverse_eval hp.2 ht,reverse_eval hq.2 ht]; ring

theorem five_physical_common (J A : Finset ℝ) (w : ℕ → ℝ → ℝ) (p K : ℕ → ℝ[X])
    (Pe Po : ℝ[X]) (H : ℕ → ℝ) (h : ℝ) (hPe : admissible 3 Pe) (hPo : admissible 3 Po) :
    let S := J∪A
    let D := Lagrange.nodal S id
    Disjoint J A → J.card=5 → (∀ t∈S, t≠0) → 0<h →
    (∀ k,H k≠0) → (∀ k, (K k).IsMonicOfDegree (A.card+1)) →
    (∀ k t,t∈S → w k t∈Icc 0 1) →
    (∀ k t,t∈S → w k t*(p k).eval t⁻¹*(t⁻¹)^3=H k*(K k).eval t/D.derivative.eval t) →
    (∀ k t,t∈S → w (k+1) t=w k t*((p k).eval t⁻¹)^2/H k) →
    Tendsto H atTop (𝓝 h) →
    (∀ t∈S,Tendsto (fun k => (p (2*k)).eval t⁻¹) atTop (𝓝 (Pe.eval t⁻¹))) →
    (∀ t∈S,Tendsto (fun k => (p (2*k+1)).eval t⁻¹) atTop (𝓝 (Po.eval t⁻¹))) →
    (∀ t∈A,Tendsto (fun k => w k t) atTop (𝓝 0)) →
    (∀ t∈J,Pe.eval t⁻¹*Po.eval t⁻¹=h) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (u : ℝ → ℝ) (R F : ℝ[X]),
      StrictMono ψ ∧ R.IsMonicOfDegree 1 ∧ (F=reflect 3 Pe ∨ F=reflect 3 Po) ∧ (∀ t∈J,0≤u t) ∧
      (∀ t∈J,Tendsto (fun k => (t⁻¹)^6*w (φ (ψ k)) t) atTop (𝓝 (u t))) ∧
      (∀ t∈J,u t*F.eval t=h*R.eval t/(Lagrange.nodal J id).derivative.eval t) ∧
      tendstoPolynomialCoefficients (fun k => K (φ (ψ k))) (Lagrange.nodal A id*R) ∧
      tendstoPolynomialCoefficients (fun k => K (φ (ψ k)+1)) (Lagrange.nodal A id*R) := by
  intro S D hDis hcard hnz hh hHne hK hw hrec hstep hH hEV hOV hdec hj φ hφ
  let xu := fun t : ℝ => t⁻¹
  let rz := fun t : ℝ => (xu t)⁻¹
  have hrz : rz=id := funext fun t => inv_inv t
  obtain ⟨ψ,W,R,b,hψ,_,_,hw',hW,hR,hc,hc',hr⟩ := reciprocal_subsequence J A 3 1 xu w p K Pe Po H h hDis
    (by omega) (show InjOn rz S from hrz ▸ injOn_id _) (fun t ht => inv_ne_zero (hnz t ht)) hh hHne hK hw
    (fun k t ht => by
      change w k t*(p k).eval (xu t)*(xu t)^3=H k*(K k).eval (rz t)/(Lagrange.nodal S rz).derivative.eval (rz t)
      rw [hrz]; exact hrec k t ht) hstep hH hEV hOV hdec hj φ hφ
  let G := if b=0 then Pe else Po
  have hG : G=Pe ∨ G=Po := by by_cases h : b=0 <;> simp [G,h]
  have hGa : admissible 3 G := hG.elim (fun h => h ▸ hPe) (fun h => h ▸ hPo)
  refine ⟨ψ,fun t => (t⁻¹)^6*W t,R,reflect 3 G,hψ,hR,hG.imp (congrArg (reflect 3)) (congrArg (reflect 3)),
    fun t _ => mul_nonneg (by positivity) (hW t),fun t ht => (hw' t (Finset.mem_union_left _ ht)).const_mul _,?_,?_,?_⟩
  · intro t ht
    rw [tilt_identity t (W t) G hGa (hnz t (Finset.mem_union_left _ ht))]
    have hr1 := hr t ht
    change (W t*(xu t)^3)*G.eval (xu t)=h*R.eval (rz t)/(Lagrange.nodal J rz).derivative.eval (rz t) at hr1
    rw [hrz] at hr1
    convert hr1 using 1 <;> dsimp [xu] <;> ring
  · change ∀ j,Tendsto _ atTop (𝓝 ((Lagrange.nodal A rz*R).coeff j)) at hc
    simpa only [hrz,tendstoPolynomialCoefficients] using hc
  · change ∀ j,Tendsto _ atTop (𝓝 ((Lagrange.nodal A rz*R).coeff j)) at hc'
    simpa only [hrz,tendstoPolynomialCoefficients] using hc'

end ForsytheKrylov.Hermitian
