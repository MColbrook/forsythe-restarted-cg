module
public import Krylov.HermitianDual
public import RestartedCG.FiniteDualInterpolation

/-! # Common limits of adjacent reciprocal dual polynomials

On a spectral point `x`, multiplying its weight by `|x^s|` and its
residual value by the sign of `x^s` preserves the one-step recurrence.
The resulting weights and evaluations satisfy the finite interpolation
identity used in the monic proof, with the same energy and dual polynomial.
-/
@[expose] public section
noncomputable section
open Filter Set Polynomial RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian

/-- A common dual limit along two adjacent restarts. The primal limiting
polynomials are the ordinary residual polynomials at the original nodes.
The dual polynomial and the two nodal products use reciprocal nodes. -/
theorem reciprocal_cluster_transport {ι : Type*} [DecidableEq ι]
    (J A : Finset ι) (s d : ℕ) (x u : ι → ℝ) (w w' : ℕ → ι → ℝ)
    (p p' K K' : ℕ → ℝ[X]) (Pe Po : ℝ[X]) (H H' : ℕ → ℝ) (h : ℝ) :
    let S := J ∪ A
    let z := fun i => (x i)⁻¹
    let D := Lagrange.nodal S z
    Disjoint J A → d < J.card → Set.InjOn z S → (∀ i ∈ S, x i≠0) → 0 < h →
    (∀ n, H n ≠ 0 ∧ H' n ≠ 0) →
    (∀ n, (K n).IsMonicOfDegree (A.card+d) ∧ (K' n).IsMonicOfDegree (A.card+d)) →
    (∀ n i, i∈S → w n i*(p n).eval (x i)*x i^s=H n*(K n).eval (z i)/D.derivative.eval (z i)) →
    (∀ n i, i∈S → w' n i*(p' n).eval (x i)*x i^s=H' n*(K' n).eval (z i)/D.derivative.eval (z i)) →
    (∀ n i, i∈S → w' n i=w n i*(p n).eval (x i)^2/H n) →
    Tendsto H atTop (𝓝 h) → Tendsto H' atTop (𝓝 h) →
    (∀ i ∈ S, Tendsto (fun n => w n i) atTop (𝓝 (u i))) →
    (∀ i ∈ S, Tendsto (fun n => (p n).eval (x i)) atTop (𝓝 (Pe.eval (x i)))) →
    (∀ i ∈ S, Tendsto (fun n => (p' n).eval (x i)) atTop (𝓝 (Po.eval (x i)))) →
    (∀ i ∈ A, u i=0) → (∀ i∈J, Pe.eval (x i)*Po.eval (x i)=h) →
    ∃ R : ℝ[X], R.IsMonicOfDegree d ∧
      (∀ j, Tendsto (fun n => (K n).coeff j) atTop (𝓝 ((Lagrange.nodal A z*R).coeff j))) ∧
      (∀ j, Tendsto (fun n => (K' n).coeff j) atTop (𝓝 ((Lagrange.nodal A z*R).coeff j))) ∧
      (∀ i ∈ J, (u i *x i^s)*Pe.eval (x i)=h*R.eval (z i)/(Lagrange.nodal J z).derivative.eval (z i)) := by
  intro S z D hJA hd hz hx0 hh hn hk hrec hrec' hstep hH hH' hu he ho hu0 hlevel
  let m := fun i => |x i^s|
  let sig := fun i => x i^s / m i
  let I := fun (P : ℝ[X]) => Lagrange.interpolate S z (fun i => sig i * P.eval (x i))
  have hI (P : ℝ[X]) (i) (hi : i∈S) : (I P).eval (z i)=sig i*P.eval (x i) :=
    Lagrange.eval_interpolate_at_node _ hz hi
  have hm i (hi : i∈S) : m i ≠ 0 := abs_ne_zero.mpr (pow_ne_zero s (hx0 i hi))
  have hms i (hi : i∈S) : m i*sig i = x i^s := by dsimp only [sig]; field_simp [hm i hi]
  have hs i (hi : i∈S) : sig i^2=1 := by
    change (x i^s/|x i^s|)^2=1
    rw [div_pow,sq_abs,div_self (pow_ne_zero 2 (pow_ne_zero s (hx0 i hi)))]
  have hmul (v : ι → ℝ) (P : ℝ[X]) (i) (hi : i∈S) :
      (m i * v i)*(I P).eval (z i)=v i*P.eval (x i)*x i^s := by
    rw [hI P i hi,←hms i hi]; ring
  obtain ⟨R,hR,h0,h1,hrecR⟩ := finiteDualInterpolationTransport J A d z (fun i => m i*u i)
    (fun n i => m i*w n i) (fun n i => m i*w' n i) (fun n => I (p n)) (fun n => I (p' n))
    K K' (I Pe) (I Po) H H' h hJA hd hz hh hn hk
    (fun n i hi => (hmul (w n) (p n) i hi).trans (hrec n i hi))
    (fun n i hi => (hmul (w' n) (p' n) i hi).trans (hrec' n i hi))
    (fun n i hi => by rw [hstep n i hi,hI _ i hi,mul_pow,hs i hi,one_mul]; ring)
    hH hH' (fun i hi => (hu i hi).const_mul _)
    (fun i hi => by simpa only [hI _ i hi] using (he i hi).const_mul (sig i))
    (fun i hi => by simpa only [hI _ i hi] using (ho i hi).const_mul (sig i))
    (fun i hi => by rw [hu0 i hi,mul_zero])
    (fun i hi => by
      have hi' : i ∈ S := Finset.mem_union_left _ hi
      rw [hI _ i hi',hI _ i hi']
      calc
        _=sig i^2*(Pe.eval (x i)*Po.eval (x i)) := by ring
        _=_ := by rw [hs i hi',hlevel i hi,one_mul])
  refine ⟨R,hR,h0,h1,fun i hi => ?_⟩
  have h := hrecR i hi
  rw [hmul u Pe i (Finset.mem_union_left _ hi)] at h
  simpa only [mul_right_comm] using h

end ForsytheKrylov.Hermitian
