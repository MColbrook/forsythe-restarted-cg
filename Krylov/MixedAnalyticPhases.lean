module

public import Krylov.MixedQuarticPhases
public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section

namespace KrylovAnalysis.Mixed
open Quartic Polynomial Signed ProofProject
open scoped BigOperators Topology
open Filter

/-- Matrix form of nondegeneracy for the moment form on polynomials of
degree less than s. -/
theorem gram_det_of_nondegenerate {ι : Type*} [Fintype ι] (s : Nat) (t μ : ι → ℝ)
    (null : ∀ R : ℝ[X], R.natDegree<s →
      (∀ v : ℝ[X], v.natDegree<s → (∑ i, μ i*R.eval (t i)*v.eval (t i))=0) → R=0) :
    (finiteMomentGram s t μ).det ≠ 0 := by
  classical
  intro zero
  obtain ⟨v,hn,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  let equiv := Polynomial.degreeLTEquiv ℝ s
  let R := equiv.symm v
  have rv : equiv R = v := equiv.apply_symm_apply _
  have rn : R.val ≠ 0 := by
    intro hz
    exact hn (by rw [← rv,show R=0 from Subtype.ext hz,map_zero])
  have rd : R.val.natDegree<s := (natDegree_lt_iff_degree_lt rn).mpr (mem_degreeLT.mp R.2)
  have ev (x : ℝ) : R.val.eval x = lowerPolynomialEval v x := by
    simpa only [← rv,lowerPolynomialEval,equiv] using eval_eq_sum_degreeLTEquiv R.2 x
  have orth (j : Fin s) : (∑ i, μ i*R.val.eval (t i)*t i ^ j.val)=0 := by
    simp only [ev,← finiteMomentGram_mulVec,hv,Pi.zero_apply]
  apply rn (null _ rd ?_)
  intro V vd
  let W : Polynomial.degreeLT ℝ s := ⟨V,mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast vd))⟩
  have wEval (i : ι) : V.eval (t i) = ∑ j : Fin s, (equiv W) j*t i ^ j.val :=
    eval_eq_sum_degreeLTEquiv W.2 _
  calc
    _ = ∑ i, ∑ j : Fin s, (equiv W) j * (μ i*R.val.eval (t i)*t i ^ j.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [wEval,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum,orth,mul_zero,Finset.sum_const_zero]

abbrev EightNode := Fin 6 ⊕ Fin 2

noncomputable def eightNodes (ins : Nat → ℝ) : EightNode → ℝ :=
  Sum.elim (coreValues ins) (fun i => (h i.val).eval ins)

noncomputable def embeddedMass (ins : Nat → ℝ) (a : ℝ) (A : ℝ[X]) : EightNode → ℝ :=
  Sum.elim (phaseMass (s:=4) (coreValues ins) a A) (fun _ => 0)

/-- On the full signed eight-node space both exact restarts at the fixed
phases are analytic in all eight masses, including the external masses
that vanish at the base. The moment matrices are invertible and both
monic residual energies equal one. -/
theorem analyticEightNodePhases (a q : ℝ) (ha : aOK a) (hq : qOK q) :
    let ins := coords a q
    let η := eightNodes ins
    let P := rootPolynomial ins p
    let Q := rootPolynomial ins r
    ∀ A B : ℝ[X], (A=P ∧ B=Q) ∨ (A=Q ∧ B=P) →
      let μ := embeddedMass ins a B
      let ν := embeddedMass ins a A
      (finiteMomentGram 4 η μ).det ≠ 0 ∧ canonicalMonicPolynomial 4 η μ=A ∧
      canonicalMonicEnergy 4 η μ=1 ∧ generalMonicSquaredWeightMap 4 η μ=ν ∧
      AnalyticAt ℝ (generalMonicSquaredWeightMap 4 η) μ := by
  let ins := coords a q
  let η := eightNodes ins
  let ξ := coreValues ins
  obtain ⟨_,phase⟩ := quarticPhasePair a q ha hq
  dsimp only
  intro A B ab
  let μc := phaseMass (s:=4) ξ a B
  let μ := embeddedMass ins a B
  obtain ⟨am,ad,_,_,orth,energy,cycle,null⟩ := phase A B ab
  have dcore := gram_det_of_nondegenerate 4 ξ μc null
  have gramEq : finiteMomentGram 4 η μ=finiteMomentGram 4 ξ μc := by
    ext i j
    simp [finiteMomentGram,η,μ,μc,eightNodes,embeddedMass,ξ,Fintype.sum_sum_type]
  have det : (finiteMomentGram 4 η μ).det ≠ 0 := gramEq ▸ dcore
  have mon : Polynomial.IsMonicOfDegree A 4 := ⟨ad,am⟩
  have monicEq : canonicalMonicPolynomial 4 η μ=A := by
    apply Eq.symm
    apply eq_canonicalMonicPolynomial_of_monic_orthogonal (by decide) det mon
    intro j
    have eq := orth (X ^ j.val) (by rw [natDegree_X_pow]; exact j.isLt)
    simpa [μ,η,embeddedMass,eightNodes,ξ,Fintype.sum_sum_type] using eq
  have energyEq : canonicalMonicEnergy 4 η μ=1 := by
    simp only [canonicalMonicEnergy,monicEq,Fintype.sum_sum_type]
    simpa [μ,η,eightNodes,embeddedMass,ξ] using energy
  have cycleEq : generalMonicSquaredWeightMap 4 η μ=embeddedMass ins a A := by
    funext i
    cases i with
    | inl i =>
      have h := congrFun cycle i
      simp only [Signed.update,energy,div_one] at h
      change μ (.inl i)*(canonicalMonicPolynomial 4 η μ).eval (η (.inl i))^2/canonicalMonicEnergy 4 η μ=_
      rw [monicEq,energyEq,div_one]
      exact h
    | inr i => simp [generalMonicSquaredWeightMap,energyEq,μ,embeddedMass]
  exact ⟨det,monicEq,energyEq,cycleEq,analyticAt_generalMonicSquaredWeightMap 4 η det (by rw [energyEq]; norm_num)⟩

#print axioms gram_det_of_nondegenerate
#print axioms analyticEightNodePhases

/-- The actual two-restart map is analytic near the signed two-cycle in
the full eight-dimensional mass space. Both energies stay positive and
all three Gram matrices used to recover coefficients remain invertible. -/
theorem analyticTwoRestarts (a q : ℝ) (ha : aOK a) (hq : qOK q) :
    let ins := coords a q
    let η := eightNodes ins
    let μ := embeddedMass ins a (rootPolynomial ins r)
    let T := generalMonicSquaredWeightMap 4 η
    T (T μ)=μ ∧ AnalyticAt ℝ (T ∘ T) μ ∧
      ∀ᶠ w in 𝓝 μ, (finiteMomentGram 4 η w).det ≠ 0 ∧ (finiteMomentGram 4 η (T w)).det ≠ 0 ∧
        (finiteMomentGram 4 η (T (T w))).det ≠ 0 ∧ 0 < canonicalMonicEnergy 4 η w ∧
        0 < canonicalMonicEnergy 4 η (T w) := by
  let ins := coords a q
  let η := eightNodes ins
  let P := rootPolynomial ins p
  let Q := rootPolynomial ins r
  let μ := embeddedMass ins a Q
  let ν := embeddedMass ins a P
  let T := generalMonicSquaredWeightMap 4 η
  obtain ⟨d1,_,h1,c1,an1⟩ := analyticEightNodePhases a q ha hq P Q (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨d2,_,h2,c2,an2⟩ := analyticEightNodePhases a q ha hq Q P (Or.inr ⟨rfl,rfl⟩)
  change T μ=ν at c1
  change T ν=μ at c2
  have ct : T (T μ)=μ := by rw [c1,c2]
  have anew : AnalyticAt ℝ T (T μ) := by rw [c1]; exact an2
  have double : AnalyticAt ℝ (T ∘ T) μ := anew.comp (f:=T) an1
  have nh1 : ∀ᶠ w in 𝓝 μ, (finiteMomentGram 4 η w).det≠0 :=
    (analyticAt_finiteMomentGram_det 4 η μ).continuousAt.eventually_ne d1
  have nh2 : ∀ᶠ w in 𝓝 ν, (finiteMomentGram 4 η w).det≠0 :=
    (analyticAt_finiteMomentGram_det 4 η ν).continuousAt.eventually_ne d2
  have en1 : ∀ᶠ w in 𝓝 μ, 0<canonicalMonicEnergy 4 η w :=
    continuousAt_const.eventually_lt (analyticAt_canonicalMonicEnergy 4 η d1).continuousAt (by rw [h1]; norm_num)
  have en2 : ∀ᶠ w in 𝓝 ν, 0<canonicalMonicEnergy 4 η w :=
    continuousAt_const.eventually_lt (analyticAt_canonicalMonicEnergy 4 η d2).continuousAt (by rw [h2]; norm_num)
  have tend : Tendsto T (𝓝 μ) (𝓝 ν) := by rw [← c1]; exact an1.continuousAt.tendsto
  have tend2 : Tendsto (T ∘ T) (𝓝 μ) (𝓝 μ) := by
    conv_rhs => rw [← ct]
    exact double.continuousAt.tendsto
  exact ⟨ct,double,by
    filter_upwards [nh1,tend.eventually nh2,tend2.eventually nh1,en1,tend.eventually en2] with w w1 w2 w3 w4 w5
    exact ⟨w1,w2,w3,w4,w5⟩⟩

#print axioms analyticTwoRestarts

end KrylovAnalysis.Mixed
