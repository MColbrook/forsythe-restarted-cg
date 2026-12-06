module
public import Krylov.HermitianFiveExtreme
public import Krylov.HermitianFiveNodes
public import Krylov.HermitianReciprocalSet
public import RestartedCG.FiveNodeDualLimitInterval

/-! # The fixed five-node reciprocal face

The finite and limiting identities below are populated from a signed
minimum-residual iteration in the subsequent reduction to real nodes.
-/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian

/-- Data in reciprocal coordinates: P is the monic reflected residual
polynomial, w is the corresponding weight x^6 times the squared physical
coordinate and ν is the weight of the dual polynomial. -/
structure FiveData (J A : Finset ℝ) where
  P : ℕ → ℝ[X]
  K : ℕ → ℝ[X]
  Pe : ℝ[X]
  Po : ℝ[X]
  H : ℕ → ℝ
  h : ℝ
  w : ℕ → ℝ → ℝ
  ν : ℕ → ℝ → ℝ
  disjoint : Disjoint J A
  card : J.card=5
  nodes_ne : ∀ t∈J∪A, t≠0
  hpos : 0<h
  hlt : h<1
  Hpos : ∀ k, 0<H k
  Hle : ∀ k, H k≤h
  Hlim : Tendsto H atTop (𝓝 h)
  deg : ∀ k, (P k).IsMonicOfDegree 3
  de : Pe.IsMonicOfDegree 3
  do' : Po.IsMonicOfDegree 3
  even : tendstoPolynomialCoefficients (fun k ↦ P (2*k)) Pe
  odd : tendstoPolynomialCoefficients (fun k ↦ P (2*k+1)) Po
  product : tendstoPolynomialCoefficients (fun k ↦ P k*P (k+1)) (Pe*Po)
  poslevel : ∀ t∈J, (Pe*Po).eval t=h*t^6
  neglevel : ∀ t∈A, (Pe*Po).eval t= -h*t^6
  error : ∃ C : ℝ, 0≤C ∧ ∀ k j, |(P k*P (k+1)-Pe*Po).coeff j|≤C*(h-H k)
  Kdeg : ∀ k, (K k).IsMonicOfDegree (A.card+1)
  Npos : ∀ k t, t∈J∪A → 0<ν k t
  Wpos : ∀ k t, t∈J∪A → 0<w k t
  Kne : ∀ k t, t∈J∪A → (K k).eval t≠0
  orth : ∀ k (q : ℝ[X]), q.natDegree<A.card+1 → (∑ t∈J∪A, ν k t*(K k*q).eval t)=0
  dual : ∀ k t, t∈J∪A → ν k t*(K k).eval t=(P k).eval t/
    (H k*(Lagrange.nodal (J∪A) id).derivative.eval t)
  primal : ∀ k t, t∈J∪A → w k t*(P k).eval t=H k*(K k).eval t/
    (Lagrange.nodal (J∪A) id).derivative.eval t
  update : ∀ k t, t∈J∪A → H (k+1)*(K (k+1)).eval t=
    (P k*P (k+1)).eval t*(K k).eval t/t^6
  transport : ∀ k t, t∈J∪A → ν (k+2) t*((K (k+1)).eval t)^2=
    H k/H (k+1)*(ν k t*((K k).eval t)^2)
  phase_orth : ∀ F, F=Pe ∨ F=Po → ∃ T : Finset ℝ, ∃ v : ℝ → ℝ, T⊆J ∧
    3<T.card ∧ (∀ t∈T, 0<v t) ∧ ∀ q : ℝ[X], q.natDegree<3 → ∑ t∈T, v t*(F*q).eval t=0
  common : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (u : ℝ → ℝ) (R F : ℝ[X]),
    StrictMono ψ ∧ R.IsMonicOfDegree 1 ∧ (F=Pe ∨ F=Po) ∧ (∀ t∈J, 0≤u t) ∧
    (∀ t∈J, Tendsto (fun k ↦ w (φ (ψ k)) t) atTop (𝓝 (u t))) ∧
    (∀ t∈J, u t*F.eval t=h*R.eval t/(Lagrange.nodal J id).derivative.eval t) ∧
    tendstoPolynomialCoefficients (fun k ↦ K (φ (ψ k))) (Lagrange.nodal A id*R) ∧
    tendstoPolynomialCoefficients (fun k ↦ K (φ (ψ k)+1)) (Lagrange.nodal A id*R)
  charge : ∃ (φ : ℕ → ℕ) (u : ℝ → ℝ), StrictMono φ ∧
    ∀ t∈J, Tendsto (fun k ↦ w (φ k) t) atTop (𝓝 (u t)) ∧ 0<u t
  one_side : ¬ ∃ g∈A, ∃ t∈A, (Lagrange.nodal J id).eval g<0 ∧ 0<(Lagrange.nodal J id).eval t

namespace FiveData
variable {J A : Finset ℝ} (d : FiveData J A)

theorem phase_ne (t) (ht : t∈J) : d.Pe.eval t≠0 ∧ d.Po.eval t≠0 := by
  have hn := mul_ne_zero d.hpos.ne' (pow_ne_zero 6 (d.nodes_ne t (Finset.mem_union_left _ ht)))
  exact mul_ne_zero_iff.mp (by simpa only [eval_mul] using (d.poslevel t ht).trans_ne hn)

theorem product_at (z : ℝ) : Tendsto (fun k ↦ (d.P k*d.P (k+1)).eval z) atTop (𝓝 ((d.Pe*d.Po).eval z)) :=
  coefficient_eval_limit (d:=6) (fun k ↦ ((d.deg k).mul (d.deg (k+1))).natDegree_eq.le)
    (d.de.mul d.do').natDegree_eq.le d.product z

theorem cluster_shape (l r : ℝ) (hl : l∈J) (hr : r∈J)
    (hsign : ∀ F, F=d.Pe ∨ F=d.Po → F.eval l*(Lagrange.nodal J id).derivative.eval l<0 ∧
      0<F.eval r*(Lagrange.nodal J id).derivative.eval r)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (θ : ℝ) (u : ℝ → ℝ) (F : ℝ[X]), StrictMono ψ ∧ θ∈Icc l r ∧
      (F=d.Pe ∨ F=d.Po) ∧ (∀ t∈J, Tendsto (fun k ↦ d.w (φ (ψ k)) t) atTop (𝓝 (u t))) ∧
      (∀ t∈J, u t*F.eval t=d.h*(t-θ)/(Lagrange.nodal J id).derivative.eval t) ∧
      tendstoPolynomialCoefficients (fun k ↦ d.K (φ (ψ k))) (Lagrange.nodal A id*(X-C θ)) ∧
      tendstoPolynomialCoefficients (fun k ↦ d.K (φ (ψ k)+1)) (Lagrange.nodal A id*(X-C θ)) := by
  obtain ⟨ψ,u,R,F,hψ,hR,hF,hu,hw,hrec,hK,hK'⟩ := d.common φ hφ
  obtain ⟨θ,hθ,rfl⟩ := fiveNodeCoreLinearRootInGap J l r d.h u F R hl hr d.hpos hR hu hrec
    (hsign F hF).1 (hsign F hF).2
  exact ⟨ψ,θ,u,F,hψ,hθ,hF,hw,fun t ht ↦ by simpa only [eval_sub,eval_X,eval_C] using hrec t ht,hK,hK'⟩

end FiveData
end ForsytheKrylov.Hermitian
