module
public import Krylov.SignedEulerColumn
public import RestartedCG.ReducedODERecovery

/-! The signed first-order field, its two normalized exterior columns and
the packed state recovered from a periodic solution of the reduced ODE. -/
@[expose] public section
noncomputable section
open Polynomial Filter RestartedCG ProofProject
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedEuler

def sourceX (Δ P Q : ℝ[X]) (c g t : ℝ) := Δ.eval t*externalFactorSlope P Q g t/c

private theorem slope_division (P Q : ℝ[X]) (g : ℝ) :
    let U := C (P.eval g)*Q-C (Q.eval g)*P
    let J := U /ₘ (X-C g)
    U=(X-C g)*J := by
  intro U J
  have h := modByMonic_add_div U (X-C g)
  rw [modByMonic_X_sub_C_eq_C_eval,show U.eval g=0 by simp [U,mul_comm],map_zero,zero_add] at h
  exact h.symm

theorem sourceX_offdiag (Δ P Q : ℝ[X]) (c g t : ℝ) (hc : c≠0) (hg : g≠t)
    (hP : P.eval t≠0) (hQ : Q.eval t≠0) :
    sourceX Δ P Q c g t =
      4*P.eval g*Δ.eval t/c*(P.eval g/P.eval t-Q.eval g/Q.eval t)/(g-t) := by
  let U := C (P.eval g)*Q-C (Q.eval g)*P
  let J := U /ₘ (X-C g)
  have h := congrArg (fun R : ℝ[X] => R.eval t) (slope_division P Q g)
  change U.eval t=((X-C g)*J).eval t at h
  simp only [U,eval_sub,eval_mul,eval_C,eval_X] at h
  change Δ.eval t*((-4)*P.eval g*J.eval t/(P.eval t*Q.eval t))/c=_
  have hj : J.eval t=(P.eval g*Q.eval t-Q.eval g*P.eval t)/(t-g) :=
    (eq_div_iff (sub_ne_zero.mpr hg.symm)).mpr (by rw [h,mul_comm])
  rw [hj]
  field_simp [hc,hP,hQ,sub_ne_zero.mpr hg,sub_ne_zero.mpr hg.symm]
  ring

theorem sourceX_diag (Δ P Q : ℝ[X]) (c g : ℝ) (hc : c≠0)
    (hP : P.eval g≠0) (hQ : Q.eval g≠0) :
    sourceX Δ P Q c g g = 4*P.eval g*Δ.eval g/c*
      (P.derivative.eval g/P.eval g-Q.derivative.eval g/Q.eval g) := by
  let U := C (P.eval g)*Q-C (Q.eval g)*P
  let J := U /ₘ (X-C g)
  have h := congrArg (fun R : ℝ[X] => R.derivative.eval g) (slope_division P Q g)
  change U.derivative.eval g=((X-C g)*J).derivative.eval g at h
  simp [U,derivative_mul] at h
  change Δ.eval g*((-4)*P.eval g*J.eval g/(P.eval g*Q.eval g))/c=_
  rw [←h]
  field_simp [hc,hP,hQ]
  ring

def pack {s : ℕ} (u : ℝ) (B : Fin s → ℝ) (j : Fin s) := if j.val=0 then u else B j

def tangent {s : ℕ} (hs : 4 ≤ s) (Δ : ℝ[X]) (c h : ℝ) : (Fin s → ℝ) →L[ℝ] ℝ :=
  (-2/c) • (Δ.eval h • (∑ j : Fin (s-2), h^(j:ℕ) •
      ContinuousLinearMap.proj (R:=ℝ) (⟨j.val+2,by omega⟩ : Fin s)) +
    (2:ℝ) • ContinuousLinearMap.proj (R:=ℝ) (⟨1,by omega⟩ : Fin s))

theorem tangent_apply {s : ℕ} (hs : 4 ≤ s) (Δ : ℝ[X]) (c h : ℝ) (B : Fin s → ℝ) :
    tangent hs Δ c h B = weightedLogTangential s hs Δ c h B := by
  simp [tangent,weightedLogTangential,twoRestartLowerVariationPolynomial_eval,mul_comm]
  ring

theorem tangent_pack {s : ℕ} (hs : 4 ≤ s) (Δ : ℝ[X]) (c h u : ℝ) (B : Fin s → ℝ) :
    tangent hs Δ c h (pack u B) = tangent hs Δ c h B := by
  simp [tangent_apply,weightedLogTangential,pack,twoRestartLowerVariationPolynomial_eval]

variable {s : ℕ} (hs : 4 ≤ s) (Δ : ℝ → ℝ[X]) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ)
  (P Q : ℝ × ℝ → ℝ[X]) (F : RawRestartInput s → GenericWeightedState s)

def kappa (q a : ℝ) := 2*(Δ q).eval a/c q
def ell (q : ℝ) (h : Fin 2) (a : ℝ) := weightedLogNormal (Δ q) (c q) a (η q h)
def slope (q : ℝ) (g : Fin 2) (a : ℝ) := externalFactorSlope (P (q,a)) (Q (q,a)) (η q g) a
def pure (q a : ℝ) (j : Fin s) := weightedPureCoefficient s ⟨0,by omega⟩ F q a j
def beta (q a : ℝ) := pure hs F q a ⟨0,by omega⟩
def column (q : ℝ) (g : Fin 2) (a : ℝ) (j : Fin s) :=
  if j.val=0 then slope η P Q q g a else deriv (fun t ↦ weightedExternalAxis s F q a g t j) 0

theorem packedDerivative (q t : ℝ) (a u : ℝ → ℝ) (B : ℝ → Fin s → ℝ) (e : Fin 2 → ℝ → ℝ)
    (ha : HasDerivAt a (kappa Δ c q (a t)*u t) t)
    (hu : HasDerivAt u (u t+beta hs F q (a t)*u t^2+∑ g, slope η P Q q g (a t)*e g t) t)
    (hB : HasDerivAt B (B t+(u t)^2 • pure hs F q (a t)+∑ g : Fin 2,e g t • column η P Q F q g (a t)) t)
    (he : ∀ h, HasDerivAt (e h) (e h t*(2+ell Δ η c q h (a t)*u t+tangent hs (Δ q) (c q) (η q h) (B t))) t) :
    let z : ℝ → GenericWeightedState s := fun τ => (a τ,pack (u τ) (B τ),fun g => e g τ)
    HasDerivAt z (genericWeightedLeading s (sourceWeightedRestartField s hs Δ η c P Q F) (q,z t)) t := by
  intro z
  let field := genericWeightedLeading s (sourceWeightedRestartField s hs Δ η c P Q F) (q,z t)
  have hpack : HasDerivAt (fun τ => pack (u τ) (B τ)) field.2.1 t := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j.val=0
    · have heq : j=⟨0,by omega⟩ := Fin.ext hj
      rw [heq]
      simpa [field,genericWeightedLeading,sourceWeightedRestartField,z,pack,beta,pure,slope,mul_comm,add_assoc] using hu
    · have hjd := hasDerivAt_pi.mp hB j
      simpa [field,genericWeightedLeading,sourceWeightedRestartField,z,pack,hj,pure,column,Finset.sum_apply,mul_comm,add_assoc]
        using hjd
  have hex : HasDerivAt (fun τ g => e g τ) field.2.2 t := by
    apply hasDerivAt_pi.mpr
    intro h
    convert he h using 1
    change 2*e h t+e h t*(weightedLogNormal _ _ _ _*pack (u t) (B t) ⟨0,by omega⟩+
      weightedLogTangential s hs (Δ q) (c q) (η q h) (pack (u t) (B t)))=_
    rw [←tangent_apply,tangent_pack]
    simp only [pack,Fin.val_zero,if_true,ell]
    ring
  exact ha.prodMk (hpack.prodMk hex)

end ForsytheKrylov.SignedEuler