module

public import Krylov.MixedPhysicalRecipe

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic Polynomial Filter ProofProject
open scoped Topology

/-- At fixed positive ε the node functions and polynomial quotient of the crossing family are
analytic in the unreflected parameter q. -/
structure PhysicalSlice {m} (p r : Fin m → ℝ) (B : BoundedNodes) (L Z : ScaledNodes m)
    (A : ℝ×ℝ → ℝ) (e t : ℝ) : Prop where
  physical : PhysicalAt p r B L Z A (e,t)
  core : ∀ i,AnalyticAt ℝ (fun q => splitCore B Z (e,q) i) t
  external : ∀ i,AnalyticAt ℝ (fun q => physicalExternal B (e,q) i) t
  P : SpectralPolynomialCoeffAnalyticAt (fun q => physicalPhase p e q true) t
  Q : SpectralPolynomialCoeffAnalyticAt (fun q => physicalPhase r e q false) t
  H : SpectralPolynomialCoeffAnalyticAt (fun q => nodal (splitRemaining B L (e,q))) t
  regular : RegularCrossing p r B Z (e,t) (A (e,t))
  force : normalized equilibrium p r B Z ((e,t),A (e,t))=0
  analyticA : AnalyticAt ℝ (fun q => A (e,q)) t

/-- For all sufficiently small positive ε the selected crossing family has elevated polynomials on
an open interval around Q(ε), with the same B, Z, A and Q. -/
theorem physicalFamily_of_crossing {m} (p r : Fin m → ℝ) (pp : ∀ j,0<p j)
    (pr : ∀ j,p j<r j) (gap : ∀ i j,i<j → r i<p j)
    (B : BoundedNodes) (Z : ScaledNodes m) (A : ℝ×ℝ → ℝ) (Q : ℝ → ℝ)
    (q a : ℝ) (hq : qOK q) (ha : aOK a)
    (ba : ∀ s i,AnalyticAt ℝ (B s i) (0,q)) (bv : ∀ s i,B s i (0,q)= -branch s i q)
    (za : ∀ j,AnalyticAt ℝ (Z j) (0,q)) (zv : ∀ j,Z j (0,q)=r j)
    (aa : AnalyticAt ℝ A (0,q)) (av : A (0,q)=a)
    (qa : ContinuousAt Q 0) (qv : Q 0=q)
    (reg : ∀ᶠ v in 𝓝 ((0:ℝ),q), normalized equilibrium p r B Z (v,A v)=0 ∧ RegularCrossing p r B Z v (A v))
    (geo : ∀ᶠ v in 𝓝 ((0:ℝ),q), (∀ s i,boundedSheet p r v.1 v.2 (B s i v)=level s) ∧
      (0<v.1 → (∀ j,boundedSheet p r v.1 v.2 (Z j v/v.1)=1) ∧ Compatible p r B Z v (A v))) :
    ∃ L : ScaledNodes m, (∀ j,AnalyticAt ℝ (L j) (0,q) ∧ L j (0,q)=p j) ∧
      ∀ᶠ e in 𝓝 (0:ℝ), 0<e → ∀ᶠ t in 𝓝 (Q e), PhysicalSlice p r B L Z A e t := by
  obtain ⟨L,hL,phy⟩ := physicalRecipeNear p r pp pr gap B Z A q a hq ha ba bv za zv aa.continuousAt av
    (reg.mono (fun _ h => h.2)) geo
  have analyt := physicalAnalyticNear p r B L Z q ba (fun j => (hL j).1) za
  have along : Tendsto (fun e : ℝ => (e,Q e)) (𝓝 0) (𝓝 ((0:ℝ),q)) := by
    rw [←qv]; exact (continuousAt_id.prodMk qa).tendsto
  refine ⟨L,hL,?_⟩
  have all := phy.and (analyt.and (reg.and aa.eventually_analyticAt))
  filter_upwards [along.eventually all.eventually_nhds] with e ev ep
  have slice (t : ℝ) : AnalyticAt ℝ (fun u : ℝ => (e,u)) t := analyticAt_const.prod analyticAt_id
  filter_upwards [(slice (Q e)).continuousAt.tendsto.eventually ev] with t ht
  obtain ⟨phys,analytic,reg',a'⟩ := ht
  obtain ⟨cx,ex,_,p',q',h',_⟩ := analytic ep.ne'
  refine ⟨phys ep,fun i => (cx i).comp (f:=fun u => (e,u)) (slice t),
    fun i => (ex i).comp (f:=fun u => (e,u)) (slice t),?_,?_,?_,reg'.2,reg'.1,
    a'.comp (f:=fun u => (e,u)) (slice t)⟩
  · exact fun j => (p' j).comp (f:=fun u => (e,u)) (slice t)
  · exact fun j => (q' j).comp (f:=fun u => (e,u)) (slice t)
  · exact fun j => (h' j).comp (f:=fun u => (e,u)) (slice t)

/-- All phase conditions, the two scalar crossing equations, and the
simple analytic imaginary-axis crossing hold for one and the same
physical family, for each sufficiently small positive ε. -/
theorem physicalFamily {m} (p r : Fin m → ℝ) (pp : ∀ j,0<p j)
    (pr : ∀ j,p j<r j) (gap : ∀ i j,i<j → r i<p j) :
    ∃ (a q : ℝ) (B : BoundedNodes) (L Z : ScaledNodes m) (A : ℝ×ℝ → ℝ) (Q : ℝ → ℝ),
      aOK a ∧ qOK q ∧ AnalyticAt ℝ A (0,q) ∧ A (0,q)=a ∧ AnalyticAt ℝ Q 0 ∧ Q 0=q ∧
      (∀ s i,AnalyticAt ℝ (B s i) (0,q) ∧ B s i (0,q)= -branch s i q) ∧
      (∀ i,AnalyticAt ℝ (Z i) (0,q) ∧ Z i (0,q)=r i) ∧
      (∀ i,AnalyticAt ℝ (L i) (0,q) ∧ L i (0,q)=p i) ∧
      ∀ᶠ e in 𝓝 (0:ℝ), 0<e →
        (∀ᶠ t in 𝓝 (Q e),PhysicalSlice p r B L Z A e t) ∧
        let W := fun t => ((e,t),A (e,t))
        normalized crossing p r B Z (W (Q e))=0 ∧
        deriv (fun t => normalized crossing p r B Z (W t)) (Q e)<0 ∧
        ∃ (ω : ℝ) (s y : ℝ → ℝ), 0<ω ∧ s 0=0 ∧ y 0=ω ∧
          AnalyticAt ℝ s 0 ∧ AnalyticAt ℝ y 0 ∧ 0<deriv s 0 ∧
          (∀ᶠ t in 𝓝 0, char p r B Z (W (Q e+t)) ((s t:ℂ)+y t*Complex.I)=0) ∧
          ∀ z:ℂ, char p r B Z (W (Q e)) z=(z+1)*(z-2)*(z-ω*Complex.I)*(z+ω*Complex.I)*
            (z-(1+ω*Complex.I))*(z-(1-ω*Complex.I)) := by
  obtain ⟨a,q,B,Z,A,Q,ha,hq,aa,av,qa,qv,Bs,Zs,reg,geo,cross⟩ := elevatedCrossing p r pp pr gap
  obtain ⟨L,Ls,done⟩ := physicalFamily_of_crossing p r pp pr gap B Z A Q q a hq ha
    (fun s i => (Bs s i).1) (fun s i => (Bs s i).2) (fun i => (Zs i).1) (fun i => (Zs i).2)
    aa av qa.continuousAt qv reg geo
  have path : Tendsto (fun e : ℝ => (e,Q e)) (𝓝 0) (𝓝 ((0:ℝ),q)) := by
    rw [←qv]; exact (continuousAt_id.prodMk qa.continuousAt).tendsto
  refine ⟨a,q,B,L,Z,A,Q,ha,hq,aa,av,qa,qv,Bs,Zs,Ls,?_⟩
  filter_upwards [done,cross,path.eventually aa.eventually_analyticAt] with e localData c ae ep
  have fiber := localData ep
  exact ⟨fiber,c.2.1,c.2.2.1,movingPair p r B Z e (Q e) A ae
    (fiber.mono (fun t s => ⟨s.force,s.regular⟩)) c.2.1 c.2.2.1⟩

#print axioms physicalFamily_of_crossing
#print axioms physicalFamily

end KrylovAnalysis.Mixed.Elevation
end
