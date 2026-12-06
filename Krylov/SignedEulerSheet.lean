module
public import Krylov.SignedEulerParameters
public import Krylov.SignedEulerChart

/-! Identification of both moving canonical factors and of the physical
zero-scale sheet for the chart used by the exact restart. -/
@[expose] public section
noncomputable section
open Polynomial ProofProject Filter RestartedCG KrylovAnalysis
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedEuler

private theorem canonical_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {ξ w : E → Fin (s+2) → ℝ} {p : E}
    (hξ : ∀ i,AnalyticAt ℝ (fun x => ξ x i) p)
    (hw : AnalyticAt ℝ w p) (hG : (finiteMomentGram s (ξ p) (w p)).det≠0) :
    SpectralPolynomialCoeffAnalyticAt (fun x => canonicalMonicPolynomial s (ξ x) (w x)) p := by
  intro j
  simp only [canonicalMonicPolynomial,generalMonicPolynomial,coeff_add,coeff_X_pow,finsetSum_coeff,coeff_C_mul]
  apply analyticAt_const.add
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact ((analyticAt_pi_iff.mp (analyticAt_generalMonicCoefficients_comp s ξ w hξ (analyticAt_pi_iff.mp hw) hG)) i).mul analyticAt_const

/-- A jointly analytic choice of the core coefficients is unique on the
unperturbed sheet. In particular its factors depend on q alone and its
signed weights vary affinely with a. -/
theorem movingSheet {s : ℕ} (hs : 4 ≤ s) (q₀ a₀ : ℝ) (ξ : ℝ → Fin (s+2) → ℝ)
    (P Q H : ℝ → ℝ[X]) (c : ℝ → ℝ) (w : RawCoreChart s → Fin (s+2) → ℝ)
    (hx : ∀ i,AnalyticAt ℝ (fun q => ξ q i) q₀)
    (hp : SpectralPolynomialCoeffAnalyticAt P q₀) (hq : SpectralPolynomialCoeffAnalyticAt Q q₀)
    (hco : IsCoprime (P q₀) (Q q₀)) :
    let z₀ : ℝ × ℝ := (q₀,a₀)
    let p₀ : RawCoreChart s := (z₀,0)
    let w₀ (z : ℝ × ℝ) := w (z,0)
    let w₁ (z : ℝ × ℝ) := generalMonicSquaredWeightMap s (ξ z.1) (w₀ z)
    let p (z : ℝ × ℝ) := canonicalMonicPolynomial s (ξ z.1) (w₀ z)
    let pp (z : ℝ × ℝ) := canonicalMonicPolynomial s (ξ z.1) (w₁ z)
    (∀ᶠ q in 𝓝 q₀, Function.Injective (ξ q) ∧ 0 < c q ∧ IsMonicOfDegree (P q) s ∧
      IsMonicOfDegree (Q q) s ∧ P q*Q q=C (c q)+Lagrange.nodal Finset.univ (ξ q)*H q) →
    AnalyticAt ℝ w p₀ → p z₀=P q₀ → pp z₀=Q q₀ →
    (∀ᶠ x in 𝓝 p₀, (∑ i,w x i)=1 ∧ (finiteMomentGram s (ξ x.1.1) (w x)).det≠0 ∧
      (finiteMomentGram s (ξ x.1.1) (generalMonicSquaredWeightMap s (ξ x.1.1) (w x))).det≠0 ∧
      canonicalMonicPolynomial s (ξ x.1.1) (w x)*
        canonicalMonicPolynomial s (ξ x.1.1) (generalMonicSquaredWeightMap s (ξ x.1.1) (w x)) =
          bareCoreFactorProduct s (ξ x.1.1) x.1.2 (x.2 ⟨0,by omega⟩)
            (bareRawFactorC s hs c x) (bareRawFactorH s hs H x) ∧
      bareCoreFactorCoordinates s (by omega) (ξ x.1.1) (w x) =
        bareCoreFactorState s x.1.2 (x.2 ⟨0,by omega⟩) (bareRawFactorC s hs c x) (bareRawFactorH s hs H x)) →
    ∀ᶠ z in 𝓝 z₀, p z=P z.1 ∧ pp z=Q z.1 ∧ w₀ z=Signed.phaseMass (ξ z.1) z.2 (Q z.1) := by
  intro z₀ p₀ w₀ w₁ p pp param hw eq₁ eq₂ hchart
  let pr : (ℝ × ℝ) → ℝ := Prod.fst
  have pa : AnalyticAt ℝ pr z₀ := analyticAt_fst
  let I (z : ℝ × ℝ) : RawCoreChart s := (z,0)
  have ian : AnalyticAt ℝ I z₀ := analyticAt_id.prod analyticAt_const
  have ip := ian.continuousAt.eventually hchart
  have par := pa.continuousAt.eventually param
  have wa : AnalyticAt ℝ w₀ z₀ := hw.comp_of_eq ian rfl
  have na (i : Fin (s+2)) : AnalyticAt ℝ (fun z : ℝ × ℝ => ξ z.1 i) z₀ := (hx i).comp_of_eq pa rfl
  have hprod : ∀ᶠ z in 𝓝 z₀, p z*pp z=P z.1*Q z.1 := by
    filter_upwards [ip,par] with z hz hpar
    rw [hpar.2.2.2.2]
    simpa [I,bareCoreFactorProduct,bareRawFactorC,bareRawFactorH,twoRestartLowerVariationPolynomial] using hz.2.2.2.1
  have hnodes (z : ℝ × ℝ) (he : P z.1*Q z.1=C (c z.1)+Lagrange.nodal Finset.univ (ξ z.1)*H z.1) (i) :
      (P z.1).eval (ξ z.1 i)*(Q z.1).eval (ξ z.1 i)=c z.1 := by
    simpa only [eval_mul,eval_add,eval_C,Lagrange.eval_nodal_at_node (Finset.mem_univ i),zero_mul,add_zero] using
      congrArg (fun f : ℝ[X] => f.eval (ξ z.1 i)) he
  obtain ⟨_,hc₀,hP₀,hQ₀,hM₀⟩ := param.self_of_nhds
  obtain ⟨mass,gram,gram',_,_⟩ := ip.self_of_nhds
  obtain ⟨energy,_,_⟩ := bareCoreTwoCycle s (ξ q₀) (w₀ z₀) (c q₀) (by omega) hc₀.ne' mass gram gram'
    (fun i => by change (p z₀).eval _*(pp z₀).eval _=_; rw [eq₁,eq₂]; exact hnodes z₀ hM₀ i)
  obtain ⟨_,ua⟩ := bareMonicEnergyAndWeightAnalytic s (ξ ∘ pr) w₀ z₀ na (analyticAt_pi_iff.mp wa) gram (energy.symm ▸ hc₀.ne')
  have ap : SpectralPolynomialCoeffAnalyticAt p z₀ := canonical_coeff na wa gram
  have aq : SpectralPolynomialCoeffAnalyticAt pp z₀ := canonical_coeff na ua gram'
  have aP : SpectralPolynomialCoeffAnalyticAt (P ∘ pr) z₀ := fun j => (hp j).comp_of_eq pa rfl
  have aQ : SpectralPolynomialCoeffAnalyticAt (Q ∘ pr) z₀ := fun j => (hq j).comp_of_eq pa rfl
  let target (z : ℝ × ℝ) := P z.1*Q z.1
  have deg : ∀ᶠ z in 𝓝 z₀, IsMonicOfDegree (target z) (2*s) := par.mono fun z h =>
    by simpa only [two_mul] using h.2.2.1.mul h.2.2.2.1
  obtain ⟨D,DPlus,_,_,_,_,_,_,uniq⟩ := bareMonicProductSplit (ℝ × ℝ) s (P q₀) (Q q₀) target z₀
    (by omega) hP₀ hQ₀ hco rfl (aP.mul aQ) deg
  have h₁ := uniq p pp eq₁ eq₂ ap aq (hprod.mono fun z h => ⟨generalMonicPolynomial_isMonicOfDegree (by omega) _,
    generalMonicPolynomial_isMonicOfDegree (by omega) _,h⟩)
  have h₂ := uniq (P ∘ pr) (Q ∘ pr) rfl rfl aP aQ (par.mono fun z h => ⟨h.2.2.1,h.2.2.2.1,rfl⟩)
  filter_upwards [h₁,h₂,ip,par] with z cd pq hz parz
  have dp : p z=P z.1 := cd.1.trans pq.1.symm
  have dq : pp z=Q z.1 := cd.2.trans pq.2.symm
  refine ⟨dp,dq,?_⟩
  obtain ⟨hm,hg,hg',_,hcoord⟩ := hz
  have coord : bareCoreRecoveryRoot s (ξ z.1) (w₀ z) = z.2 := congrArg Prod.fst hcoord
  have nz := hnodes z parz.2.2.2.2
  have ep := (bareCoreTwoCycle s (ξ z.1) (w₀ z) (c z.1) (by omega) parz.2.1.ne' hm hg hg'
    (fun i => by change (p z).eval _*(pp z).eval _=_; rw [dp,dq]; exact nz i)).1
  have mom := bareCoreCanonicalMoment s (ξ z.1) (w₀ z) (by omega) parz.1 hg (ep.symm ▸ parz.2.1)
  ext i
  have eq := mom i
  change w₀ z i*(p z).eval _ = _ at eq
  rw [dp,coord,ep] at eq
  have hc := parz.2.1.ne'
  have pe := left_ne_zero_of_mul (show (P z.1).eval (ξ z.1 i)*(Q z.1).eval (ξ z.1 i)≠0 from nz i ▸ hc)
  unfold Signed.phaseMass
  apply mul_right_cancel₀ pe
  rw [eq,← nz i]
  ring

end ForsytheKrylov.SignedEuler