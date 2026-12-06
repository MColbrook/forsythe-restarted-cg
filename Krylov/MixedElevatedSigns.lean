module

public import Krylov.MixedElevation
public import Krylov.MixedQuarticPhases

@[expose] public section

namespace KrylovAnalysis.Mixed
open Filter Polynomial Signed
open scoped Topology BigOperators

/-- The derivative of the core nodal polynomial at a labelled node. -/
noncomputable def nodalDerivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) := ∏ j ∈ (Finset.univ.erase i), (x i-x j)

theorem nodalDerivative_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    (Lagrange.nodal Finset.univ x).derivative.eval (x i)=nodalDerivative x i := by
  simpa only [nodalDerivative,Lagrange.nodal,eval_prod,eval_sub,eval_X,eval_C] using
    Lagrange.eval_nodal_derivative_eval_node_eq (R:=ℝ) (s:=(Finset.univ : Finset ι)) (v:=x) (Finset.mem_univ i)

theorem nodalDerivative_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ}
    (hx : Function.Injective x) (i : ι) : nodalDerivative x i≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun eq => (Finset.ne_of_mem_erase hj) (hx eq).symm)

/-- Physical mass at a selected distant core node after joining two finite
node sets. The list b gives the roots added to the phase polynomial. -/
noncomputable def farMass {n m : Nat} (old : Fin n → ℝ) (far b : Fin m → ℝ)
    (basePoly : ℝ → ℝ) (a : ℝ) (i : Fin m) :=
  (far i-a)*(basePoly (far i)*∏ j,(far i-b j)) /
  ((∏ j,(far i-old j))*nodalDerivative far i)

theorem positive_farMass {n m : Nat} (old : Fin n → ℝ) (far b : Fin m → ℝ)
    (basePoly : ℝ → ℝ) (a : ℝ) (i : Fin m)
    (oldLeft : ∀ j,old j<far i) (above : a<far i) (value : 0<basePoly (far i))
    (near : b i<far i) (interleave : ∀ j,j≠i →
      (b j<far i ∧ far j<far i) ∨ (far i<b j ∧ far i<far j)) :
    0<farMass old far b basePoly a i := by
  have sign (j) (hj : j∈Finset.univ.erase i) : 0<(far i-b j)/(far i-far j) := by
    rcases interleave j (Finset.ne_of_mem_erase hj) with h|h
    · exact div_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
    · exact div_pos_of_neg_of_neg (sub_neg.mpr h.1) (sub_neg.mpr h.2)
  have a0 : 0 < ∏ j,(far i-old j) := Finset.prod_pos fun j _ => sub_pos.mpr (oldLeft j)
  have b0 := Finset.prod_pos sign
  have eq : farMass old far b basePoly a i =
      ((far i-a)*basePoly (far i)*(far i-b i)/(∏ j,(far i-old j)))*
      ∏ j ∈ Finset.univ.erase i, (far i-b j)/(far i-far j) := by
    rw [Finset.prod_div_distrib]
    unfold farMass nodalDerivative
    rw [← Finset.mul_prod_erase _ (fun j => far i-b j) (Finset.mem_univ i)]
    ring
  rw [eq]
  exact mul_pos (div_pos (mul_pos (mul_pos (sub_pos.mpr above) value) (sub_pos.mpr near)) a0) b0

/-- Physical mass at a bounded selected node in the elevated polynomial. -/
noncomputable def boundedMass {n m : Nat} (old : Fin n → ℝ) (far b : Fin m → ℝ)
    (B : ℝ → ℝ) (a : ℝ) (i : Fin n) :=
  (old i-a)*(B (old i)*∏ j,(old i-b j)) /
  (nodalDerivative old i*∏ j,(old i-far j))

private noncomputable def boundedRatio {n m : Nat} (old : Fin n → ℝ) (scaledFar b : Fin m → ℝ)
    (B : ℝ → ℝ) (a e : ℝ) (i : Fin n) :=
  old i*((old i-a)*B (old i)/nodalDerivative old i)*
    ∏ j,(e*old i-b j)/(e*old i-scaledFar j)

private theorem ratio_identity {n m : Nat} (old : Fin n → ℝ) (scaledFar b : Fin m → ℝ)
    (B : ℝ → ℝ) (a e : ℝ) (i : Fin n) (nz : e≠0) :
    old i*boundedMass old (fun j => scaledFar j/e) (fun j => b j/e) B a i =
      boundedRatio old scaledFar b B a e i := by
  have rat (b c : ℝ) : (old i-b/e)/(old i-c/e)=(e*old i-b)/(e*old i-c) := by
    rw [show old i-b/e=(e*old i-b)/e by field_simp [nz],show old i-c/e=(e*old i-c)/e by field_simp [nz]]
    simp [div_div_div_cancel_right₀ nz]
  unfold boundedMass boundedRatio
  simp_rw [← rat]
  rw [Finset.prod_div_distrib]
  ring

/-- Degree elevation preserves strict compatibility of bounded signed masses by continuity of the
original nodes, the scaled distant nodes and the polynomial evaluations. -/
theorem boundedSign_persists {E : Type*} [TopologicalSpace E] {n m : Nat}
    (ep a : E → ℝ) (x : E → Fin n → ℝ) (z : E → Fin m → ℝ) (b : Fin m → ℝ)
    (B : E → ℝ → ℝ) (u : E) (i : Fin n)
    (eps : ep u=0) (he : ContinuousAt ep u) (ha : ContinuousAt a u)
    (hx : ∀ j,ContinuousAt (fun v => x v j) u) (hz : ∀ j,ContinuousAt (fun v => z v j) u)
    (hB : ContinuousAt (fun v => B v (x v i)) u) (inj : Function.Injective (x u))
    (hpos : 0 < x u i*((x u i-a u)*B u (x u i)/nodalDerivative (x u) i))
    (bp : ∀ j,0<b j) (zp : ∀ j,0<z u j) :
    ∀ᶠ v in 𝓝 u, ep v ≠ 0 → 0 < x v i*boundedMass (x v) (fun j => z v j/ep v)
      (fun j => b j/ep v) (B v) (a v) i := by
  have dn : ContinuousAt (fun v => nodalDerivative (x v) i) u :=
    tendsto_finsetProd _ fun j _ => (hx i).sub (hx j)
  have denom (j) : ep u*x u i-z u j≠0 := by simp [eps,(zp j).ne']
  have ratioC : ContinuousAt (fun v => boundedRatio (x v) (z v) b (B v) (a v) (ep v) i) u := by
    apply ((hx i).mul ((((hx i).sub ha).mul hB).div dn (nodalDerivative_ne_zero inj i))).mul
    apply tendsto_finsetProd
    intro j _
    exact ((he.mul (hx i)).sub continuousAt_const).div ((he.mul (hx i)).sub (hz j)) (denom j)
  have atU : 0 < boundedRatio (x u) (z u) b (B u) (a u) (ep u) i := by
    unfold boundedRatio
    rw [eps]
    apply mul_pos hpos
    apply Finset.prod_pos
    intro j _
    simpa using div_pos (bp j) (zp j)
  filter_upwards [continuousAt_const.eventually_lt ratioC atU] with v hv
  intro nv
  rw [ratio_identity _ _ _ _ _ _ _ nv]
  exact hv

#print axioms positive_farMass
#print axioms boundedSign_persists

end KrylovAnalysis.Mixed
