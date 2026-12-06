module
public import Krylov.Richardson
public import Krylov.GradeMatrix
/-! Passage from mixed spectral weights to a real diagonal matrix and actual affine
GMRES iterates. The signed residual reconstruction is taken from the companion
proof of the squared-weight realization. -/
@[expose] public section
noncomputable section
open Filter Polynomial Matrix WithLp
open scoped Topology BigOperators
namespace ForsytheKrylov.MixedRealization
open KrylovAnalysis ClassificationTarget EuclideanResidual
structure SpectralData (s : ℕ) where
  nodes : Fin (s+4) → ℝ
  weights : ℕ → Fin (s+4) → ℝ
  poly : ℕ → ℝ[X]
  injective : Function.Injective nodes
  nonzero : ∀ i, nodes i≠0
  negative : ∃ i, nodes i<0
  positive : ∃ i, 0<nodes i
  full : ∀ k i, 0<weights k i
  unit : ∀ k, ∑ i, weights k i=1
  minimum : ∀ k, Hermitian.minimizes s nodes (weights k) (poly k)
  energy : ∀ k, 0 < Hermitian.energy nodes (weights k) (poly k)
  step : ∀ k i, weights (k+1) i = weights k i*(poly k).eval (nodes i)^2 /
    Hermitian.energy nodes (weights k) (poly k)
  bad : ¬∃ v, Tendsto (fun k => weights (2*k)) atTop (𝓝 v)

private theorem diag_action {n} (l : Fin n → ℝ) (r : Space n) (p : ℝ[X]) (i : Fin n) :
    aeval (op (diagonal l)) p r i = p.eval (l i)*r i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq,add_mul]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,
      Algebra.algebraMap_eq_smul_one,Module.End.mul_apply]
    have hp : ((op (diagonal l))^k) r i = (l i)^k * r i := by
      have hh := congrArg (fun v : Space n => v i) (op_power (diagonal l) k (ofLp r))
      simpa [embed,Matrix.diagonal_pow,Matrix.mulVec_diagonal] using hh
    simp [hp,mul_assoc]

private theorem realize {n s} (l : Fin n → ℝ) (w : ℕ → Fin n → ℝ) (p : ℕ → ℝ[X])
    (hl : ∀ i, l i≠0) (hw : ∀ k i, 0≤w k i) (h1 : ∀ k, ∑ i,w k i=1)
    (hm : ∀ k, Hermitian.minimizes s l (w k) (p k)) (hH : ∀ k, 0<Hermitian.energy l (w k) (p k))
    (hs : ∀ k i, w (k+1) i=w k i*(p k).eval (l i)^2/Hermitian.energy l (w k) (p k)) :
    let A := diagonal (fun i => (l i : ℂ))
    ∃ (b : CVec n) (x : ℕ → CVec n), (∀ i, (b i).im=0) ∧ (∀ k i, (x k i).im=0) ∧
      mrRun s A b x ∧ (∀ k, residual A b (x k)≠0) ∧
      ∀ k i, Complex.normSq (direction (residual A b (x k)) i)=w k i := by
  classical
  intro A
  let B := diagonal l
  let u := ProofProject.polynomialResidualOrbit l (w 0) p
  let D := fun k => ∑ j, (u k j)^2
  have hnorm := ProofProject.polynomialResidualOrbit_normalizedSquaredWeight l w p hw h1 hH hs
  have e (k : ℕ) (q : ℝ[X]) :
      ‖aeval (op B) q (embed (u k))‖^2 = D k*Hermitian.energy l (w k) q := by
    rw [EuclideanSpace.norm_sq_eq, Hermitian.energy,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have h := congrFun (hnorm k).2 i
    change (u k i)^2 / D k = w k i at h
    rw [div_eq_iff (hnorm k).1.ne'] at h
    change ‖aeval (op (diagonal l)) q (embed (u k)) i‖^2=_
    rw [diag_action,Real.norm_eq_abs,sq_abs,mul_pow]
    change _ * (u k i)^2=_
    rw [h]; ring
  have hnext (k) : embed (u (k+1))=aeval (op B) (p k) (embed (u k)) := by
    ext i
    change _ = aeval (op (diagonal l)) (p k) (embed (u k)) i
    rw [diag_action]; rfl
  have hrun : minRun (op B) s (fun k => embed (u k)) := by
    intro k
    rw [← Richardson.krylov]
    refine ⟨⟨p k,(hm k).1.2,(hm k).1.1,hnext k⟩,?_⟩
    rintro _ ⟨q,hd,h0,rfl⟩
    dsimp only
    rw [hnext,e,e]
    exact mul_le_mul_of_nonneg_left ((hm k).2 _ ⟨h0,hd⟩) (hnorm k).1.le
  have hunit : IsUnit B.det := by
    rw [Matrix.det_diagonal,isUnit_iff_ne_zero]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hl i)
  obtain ⟨b,x,hx,hres⟩ := to_iterates B hunit s _ hrun
  have hr (k) : HermitianContract.res B b (x k)=u k := congrArg ofLp (hres k)
  have hAB : A=RealSystems.cm B := by
    ext i j; by_cases hi : i=j <;> simp [A,B,RealSystems.cm,hi,Matrix.diagonal_apply]
  rw [hAB]
  refine ⟨RealSystems.lift b,fun k => RealSystems.lift (x k),fun _ => rfl,fun _ _ => rfl,
    RealSystems.run B b _ x hx,?_,?_⟩
  · intro k hk
    rw [RealSystems.cast_res,hr] at hk
    have hu : u k=0 := congrArg RealSystems.part hk
    have H := (hnorm k).1; change 0<D k at H; simp [D,hu] at H
  · intro k i
    rw [RealSystems.cast_direction]
    have hw' := congrFun (hnorm k).2 i
    change (u k i)^2/D k=w k i at hw'
    rw [← hw']
    have he : HermitianContract.length (u k) = Real.sqrt (D k) := by
      simp [HermitianContract.length,D,dotProduct,pow_two]
    change Complex.normSq ((HermitianContract.directions B b x k i:ℝ):ℂ) = _
    simp only [Complex.normSq_ofReal,HermitianContract.directions,hr,he,Pi.smul_apply,smul_eq_mul]
    rw [← sq, mul_pow,inv_pow, Real.sq_sqrt (hnorm k).1.le,div_eq_inv_mul]

private theorem active_coordinate {n} (l : Fin n → ℝ) (r : CVec n) (i : Fin n) (hr : r i≠0) :
    active (diagonal (fun j => (l j:ℂ))) r (l i) := by
  classical
  refine ⟨Pi.single i 1,?_,?_⟩
  · ext j
    by_cases h : j=i <;> simp [Matrix.mulVec_diagonal,h,Pi.single_eq_of_ne]
  · simpa [Pi.single_apply] using hr

theorem witness {s n} (d : SpectralData s) (hn : s+4 ≤ n) : MixedWitness s n := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  let l := Fin.append d.nodes (fun _ : Fin m => (1:ℝ))
  let w := fun k => Fin.append (d.weights k) (fun _ : Fin m => (0:ℝ))
  have positivity (k i) : 0 ≤ w k i := by
    induction i using Fin.addCases with
    | left i => simpa [w] using (d.full k i).le
    | right i => simp [w]
  have hn' (i) : l i≠0 := by
    induction i using Fin.addCases with
    | left i => simpa [l] using d.nonzero i
    | right i => simp [l]
  have energy (k) (q : ℝ[X]) : Hermitian.energy l (w k) q=Hermitian.energy d.nodes (d.weights k) q := by
    simp [Hermitian.energy,Fin.sum_univ_add,w,l]
  have update (k i) : w (k+1) i=w k i*(d.poly k).eval (l i)^2/Hermitian.energy l (w k) (d.poly k) := by
    rw [energy]
    induction i using Fin.addCases with
    | left i => simpa [l,w] using d.step k i
    | right i => simp [w]
  obtain ⟨b,x,hb,hx,hr,hnz,hw⟩ := realize l w d.poly hn' positivity
    (fun k => by simpa [w,Fin.sum_univ_add] using d.unit k)
    (fun k => ⟨(d.minimum k).1,fun q hq => by simpa only [energy] using (d.minimum k).2 q hq⟩)
    (fun k => (energy k _).symm ▸ d.energy k) update
  let A := diagonal (fun i => (l i:ℂ))
  let r := fun k => residual A b (x k)
  have active' (k i) (hi : 0<w k i) : active A (r k) (l i) := by
    apply active_coordinate
    intro hz
    have hh := hw k i
    change Complex.normSq (direction (r k) i)=_ at hh
    simp [direction,Pi.smul_apply,hz] at hh
    linarith
  refine ⟨l,b,x,hn',hb,hx,hr,⟨hnz,?_⟩,?_,?_⟩
  · rintro ⟨v,hv⟩
    apply d.bad
    refine ⟨fun i => Complex.normSq (v (Fin.castAdd m i)),tendsto_pi_nhds.mpr fun i => ?_⟩
    have hh := Complex.continuous_normSq.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hv (Fin.castAdd m i))
    simpa only [Function.comp_def,hw,Fin.append_left,w] using hh
  · intro k
    obtain ⟨i,hi⟩ := d.negative
    obtain ⟨j,hj⟩ := d.positive
    refine ⟨⟨d.nodes i,hi,?_⟩,⟨d.nodes j,hj,?_⟩⟩
    · simpa [l] using active' k (Fin.castAdd m i) (by simpa [w] using d.full k i)
    · simpa [l] using active' k (Fin.castAdd m j) (by simpa [w] using d.full k j)
  · intro he
    have hm : m=0 := by omega
    subst m
    have bij : ∀ i : Fin (s+4+0), ∃ j : Fin (s+4), i=Fin.castAdd 0 j := fun i => ⟨i,Fin.ext rfl⟩
    constructor
    · intro i j h
      obtain ⟨i,rfl⟩ := bij i; obtain ⟨j,rfl⟩ := bij j
      change Fin.append d.nodes _ (Fin.castAdd 0 i)=Fin.append d.nodes _ (Fin.castAdd 0 j) at h
      rw [Fin.append_left,Fin.append_left] at h
      exact congrArg (Fin.castAdd 0) (d.injective h)
    · intro k i
      obtain ⟨i,rfl⟩ := bij i
      exact active' k (Fin.castAdd 0 i) (by change 0 < Fin.append (d.weights k) _ (Fin.castAdd 0 i); rw [Fin.append_left]; exact d.full k i)

end ForsytheKrylov.MixedRealization
