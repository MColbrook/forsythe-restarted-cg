module
public import Krylov.HermitianFiveData
public import Krylov.HermitianFiveVariational
public import RestartedCG.AffineReflectionDualOrbit
/-! The variational test below all limiting dual zeros. -/
@[expose] public section
noncomputable section
open Filter Set Polynomial RestartedCG
open scoped Topology BigOperators Classical
namespace ForsytheKrylov.Hermitian.FiveData

private theorem degreeSign_sq (d : ℕ) : (((-1 : ℝ) ^ d) ^ (2 : ℕ)) = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem degreeSign_cancel (d : ℕ) : ((-1 : ℝ) ^ d) * ((-1 : ℝ) ^ d) = 1 := by
  simpa only [pow_two] using degreeSign_sq d

/-- The three identities needed for the variational test. The proof restricts
the companion project's affineReflectionDualOrbit argument to these fields,
which are also valid after passage to reciprocal eigenvalues. -/
private theorem reflected_identities (c : ℝ) (S : Finset ℝ) (s d : ℕ)
    (ν : ℕ → ℝ → ℝ) (P K : ℕ → ℝ[X]) (H : ℕ → ℝ)
    (hCard : S.card=s+d+1)
    (horth : ∀ n (q : ℝ[X]), q.natDegree<d → (∑ t∈S, ν n t*(K n*q).eval t)=0)
    (hdual : ∀ n t, t∈S → ν n t*(K n).eval t=(P n).eval t/(H n*(Lagrange.nodal S id).derivative.eval t))
    (htrans : ∀ n t, t∈S → ν (n+2) t*((K (n+1)).eval t)^2=H n/H (n+1)*(ν n t*((K n).eval t)^2)) :
    let S' := reflectedNodes c S
    let ν' := fun n t => ν n (reflectedNode c t)
    let P' := fun n => reflectedPolynomial c s (P n)
    let K' := fun n => reflectedPolynomial c d (K n)
    (∀ n (q : ℝ[X]), q.natDegree<d → (∑ t∈S', ν' n t*(K' n*q).eval t)=0) ∧
    (∀ n t, t∈S' → ν' n t*(K' n).eval t=(P' n).eval t/(H n*(Lagrange.nodal S' id).derivative.eval t)) ∧
    (∀ n t, t∈S' → ν' (n+2) t*((K' (n+1)).eval t)^2=H n/H (n+1)*(ν' n t*((K' n).eval t)^2)) := by
  classical
  dsimp only
  obtain ⟨hDeg, _, hEval, hNodal, hDeriv⟩ := affineReflectionPolynomials
  let X' := reflectedNodes c S
  let D := Lagrange.nodal S id
  let D' := Lagrange.nodal X' id
  have hDirection : (-1 : ℝ) ^ (S.card + 1) = (-1) ^ s * (-1) ^ d := by
    rw [hCard, show s + d + 1 + 1 = s + d + 2 by omega, pow_add, pow_add]
    norm_num
  have hD (x : ℝ) : D'.derivative.eval (reflectedNode c x) =
      (-1 : ℝ) ^ s * (-1 : ℝ) ^ d * D.derivative.eval x := by
    rw [show D'.derivative.eval (reflectedNode c x) = (-1 : ℝ) ^ (S.card + 1) * D.derivative.eval x from hDeriv c x S,
      hDirection]
  have hMem (x : ℝ) (hx : x ∈ X') : ∃ y ∈ S, reflectedNode c y = x :=
    Finset.mem_image.mp hx
  have hSquare (m : ℕ) (x : ℝ) : (((-1 : ℝ) ^ m * x) ^ (2 : ℕ)) = x ^ 2 := by
    rw [mul_pow, degreeSign_sq, one_mul]
  have hInv (m : ℕ) : ((-1 : ℝ) ^ m)⁻¹ = (-1 : ℝ) ^ m := by rw [← inv_pow]; norm_num
  refine ⟨?_,?_,?_⟩
  · intro n q hq
    let q₀ := q.comp (C c - X)
    have hq₀ : q₀.natDegree < d := by
      have hDq := hDeg c 0 q
      simpa only [reflectedPolynomial, pow_zero, map_one, one_mul, q₀] using hDq.trans_lt hq
    change (∑ x ∈ S.image (reflectedNode c), ν n (reflectedNode c x) * (reflectedPolynomial c d (K n) * q).eval x) = 0
    rw [Finset.sum_image (fun _ _ _ _ h ↦ reflectedNode_injective c h)]
    calc
      _ = (-1 : ℝ) ^ d * (∑ x ∈ S, ν n x * (K n * q₀).eval x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp only [eval_mul, hEval, reflectedNode_involutive c x, q₀, eval_comp, eval_sub, eval_X, eval_C]
        change ν n x * ((-1 : ℝ) ^ d * (K n).eval x * q.eval (reflectedNode c x)) =
          (-1 : ℝ) ^ d * (ν n x * ((K n).eval x * q.eval (reflectedNode c x)))
        ring
      _ = 0 := by rw [horth n q₀ hq₀, mul_zero]
  · intro n x hx
    obtain ⟨y, hy, rfl⟩ := hMem x hx
    change ν n (reflectedNode c (reflectedNode c y)) * (reflectedPolynomial c d (K n)).eval (reflectedNode c y) =
      (reflectedPolynomial c s (P n)).eval (reflectedNode c y) / (H n * D'.derivative.eval (reflectedNode c y))
    simp only [reflectedNode_involutive c y, hEval, hD]
    calc
      _ = (-1 : ℝ) ^ d * (ν n y * (K n).eval y) := by ring
      _ = (-1 : ℝ) ^ d * ((P n).eval y / (H n * D.derivative.eval y)) := by rw [hdual n y hy]
      _ = _ := by
        simp only [div_eq_mul_inv, mul_inv_rev, hInv]
        linear_combination -((P n).eval y * (H n)⁻¹ * (D.derivative.eval y)⁻¹ * (-1 : ℝ) ^ d) *
          degreeSign_cancel s
  · intro n x hx
    obtain ⟨y, hy, rfl⟩ := hMem x hx
    simpa only [reflectedNode_involutive c y, hEval, hSquare] using htrans n y hy

theorem left_variational {J A : Finset ℝ} (d : FiveData J A) (β z : ℝ) (hzβ : z<β)
    (hA : ∀ g∈A, β≤g) (hz : z∉J∪A) (hDz : 0 < (Lagrange.nodal J id).eval z)
    (he : 0<d.Pe.eval z) (ho : 0<d.Po.eval z)
    (hCommon : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (R : ℝ[X]), StrictMono ψ ∧
      R.natDegree≤A.card+1 ∧ (∀ t, R.IsRoot t → β≤t) ∧
      tendstoPolynomialCoefficients (fun k ↦ d.K (φ (ψ k))) R ∧
      tendstoPolynomialCoefficients (fun k ↦ d.K (φ (ψ k)+1)) R) :
    ∀ᶠ k in atTop, (d.P k*d.P (k+1)).eval z≠0 ∧ (d.K k).eval z≠0 ∧ (d.K (k+1)).eval z≠0 ∧
      0 ≤ Real.log (d.h*((d.P k*d.P (k+1)).eval z*(d.K k).eval z/
        (d.H (k+1)*(d.K (k+1)).eval z))/(d.Pe*d.Po).eval z) := by
  classical
  let D := A.card+1
  let J' := reflectedNodes 0 J
  let A' := reflectedNodes 0 A
  let K := fun k => reflectedPolynomial 0 D (d.K k)
  let P := fun k => reflectedPolynomial 0 3 (d.P k)
  let Pe := reflectedPolynomial 0 3 d.Pe
  let Po := reflectedPolynomial 0 3 d.Po
  let ν := fun k t => d.ν k (reflectedNode 0 t)
  have hun : reflectedNodes 0 (J∪A) = J'∪A' := reflectedNodes_union _ _ _
  have hcard : (J∪A).card=3+D+1 := by rw [Finset.card_union_of_disjoint d.disjoint,d.card]; dsimp [D]; omega
  have hcard' : (J'∪A').card=3+D+1 := by rw [← hun,reflectedNodes,Finset.card_image_of_injective _ (reflectedNode_injective 0),hcard]
  obtain ⟨hdeg,hmon,hev,hnod,_⟩ := affineReflectionPolynomials
  obtain ⟨horth,hdual,htrans⟩ := reflected_identities 0 (J∪A) 3 D d.ν d.P d.K d.H hcard d.orth d.dual d.transport
  rw [hun] at horth hdual htrans
  have hprod (f g : ℝ[X]) : (reflectedPolynomial 0 3 f * reflectedPolynomial 0 3 g).eval (-z) = (f*g).eval z := by
    simp [reflectedPolynomial_sameDegree_mul,eval_comp]
  have heval (k) : (K k).eval (-z)=(-1:ℝ)^D*(d.K k).eval z := by simp [K,reflectedPolynomial_eval,reflectedNode]
  have hP (k) : (P k * P (k+1)).eval (-z)=(d.P k*d.P (k+1)).eval z := hprod _ _
  have hM : (Pe*Po).eval (-z)=(d.Pe*d.Po).eval z := hprod _ _
  have h := right_variational_log J' A' P K Pe Po d.H ν 3 D d.h (-β) (-z)
  have result := h (reflectedNodes_disjoint 0 d.disjoint) (Finset.card_pos.mp (by omega))
    (by dsimp [D]; omega) (by omega) (by omega) (neg_lt_neg hzβ)
    (fun g hg => by obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg; simpa [reflectedNode] using neg_le_neg (hA u hu))
    (fun hz' => hz (by rw [← hun] at hz'; apply (reflectedNodes_mem (c:=0) (x:=z)).mp; simpa [reflectedNode] using hz'))
    (by rw [show Lagrange.nodal J' id=_ from hnod 0 J,reflectedPolynomial_eval,d.card]; norm_num [reflectedNode]; exact hDz)
    (by norm_num [Pe,reflectedPolynomial_eval,reflectedNode]; exact he)
    (by norm_num [Po,reflectedPolynomial_eval,reflectedNode]; exact ho)
    (fun k => (hdeg _ _ _).trans_le (d.deg k).natDegree_eq.le)
    ((hdeg _ _ _).trans_le d.de.natDegree_eq.le) ((hdeg _ _ _).trans_le d.do'.natDegree_eq.le)
    (affineReflectionCoefficientLimits 0 3 3 _ _ (fun k => (d.deg _).natDegree_eq.le) d.de.natDegree_eq.le d.even)
    (affineReflectionCoefficientLimits 0 3 3 _ _ (fun k => (d.deg _).natDegree_eq.le) d.do'.natDegree_eq.le d.odd)
    (by simpa only [hP,hM] using d.product_at z) d.hpos d.Hpos d.Hlim
    (fun k => hmon 0 D _ (d.Kdeg k))
    (fun k t ht => by apply d.Npos; apply (reflectedNodes_mem (c:=0)).mp; rw [reflectedNode_involutive,hun]; exact ht)
    horth hdual htrans (fun φ hφ => by
      obtain ⟨ψ,R,hs,hd,hb,h₁,h₂⟩ := hCommon φ hφ
      refine ⟨ψ,reflectedPolynomial 0 D R,hs,(hdeg _ _ _).trans_le hd,?_,
        affineReflectionCoefficientLimits 0 D D _ _ (fun n => (d.Kdeg _).natDegree_eq.le) hd h₁,
        affineReflectionCoefficientLimits 0 D D _ _ (fun n => (d.Kdeg _).natDegree_eq.le) hd h₂⟩
      intro t ht
      have hr : R.IsRoot (-t) := by simpa [Polynomial.IsRoot,reflectedPolynomial_eval,reflectedNode] using ht
      linarith [hb (-t) hr])
  filter_upwards [result] with k hk
  simp only [hP,heval,hM,mul_ne_zero_iff] at hk
  refine ⟨hk.1,hk.2.1.2,hk.2.2.1.2,?_⟩
  convert hk.2.2.2 using 1
  congr 2
  field_simp [pow_ne_zero D (by norm_num : (-1:ℝ)≠0)]
end ForsytheKrylov.Hermitian.FiveData
