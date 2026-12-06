module
public import Mathlib

/-! # Linearisation of two successive minimum-residual steps

At a two-cycle the same moment functionals govern the variation of the first
and second minimising polynomial. Transport through one step changes the
sign of these functionals. This gives a direct linear algebra proof of
nilpotence on the face of persistent nodes.
-/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ForsytheKrylov.Hermitian.Tangent
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def moment (B : ι → κ → ℝ) (a P : ι → ℝ) (j : κ) :=
  ∑ i, a i * P i * B i j

def push (w P d dp : ι → ℝ) (h dh : ℝ) (i : ι) :=
  d i * P i^2/h + 2*w i * P i*dp i/h - (w i*P i^2/h)*dh/h

/-- The linearised normal equations are sufficient to transport all
moments through one normalised weight step. -/
theorem moment_transport (B : ι → κ → ℝ) (w P R d dp : ι → ℝ) (h dh : ℝ)
    (hh : h ≠ 0) (hprod : ∀ i, w i ≠ 0 ∨ d i ≠ 0 → P i*R i=h)
    (hortho : ∀ j, moment B (fun i => w i*P i^2/h) R j = 0)
    (hdiff : ∀ j, moment B d P j + moment B w dp j = 0) (j : κ) :
    moment B (push w P d dp h dh) R j = -moment B d P j := by
  have hterms i : push w P d dp h dh i * R i * B i j =
      d i*P i*B i j + 2*(w i*dp i*B i j) - (dh/h)*((w i*P i^2/h)*R i*B i j) := by
    by_cases ha : w i ≠ 0 ∨ d i ≠ 0
    · have z := hprod i ha
      unfold push
      field_simp [hh]
      linear_combination (d i*P i*B i j*h + 2*w i*dp i*B i j*h)*z
    · push_neg at ha
      simp [push,ha.1,ha.2]
  unfold moment at *
  simp_rw [hterms]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    hortho, mul_zero,sub_zero]
  linarith [hdiff j]

/-- If the incoming moments vanish, the variation of the minimising
polynomial is zero for a positive definite Gram matrix. -/
theorem variation_zero (B : ι → κ → ℝ) (w P d dp : ι → ℝ)
    (c : κ → ℝ) (hform : ∀ i, dp i = ∑ j, c j*B i j)
    (hgram : Function.Injective (fun z : κ → ℝ => fun j => moment B w (fun i => ∑ l, z l*B i l) j))
    (hsource : ∀ j, moment B d P j = 0)
    (hdiff : ∀ j, moment B d P j + moment B w dp j = 0) : dp = 0 := by
  have hd j : moment B w dp j = 0 := by simpa [hsource] using hdiff j
  have hc : c=0 := hgram (by funext j; simp only [←hform,Pi.zero_apply,zero_mul,Finset.sum_const_zero]; simpa [moment] using hd j)
  funext i
  simp [hform,hc]

/-- On the charged face, a variation with zero moments is unchanged by
two restart steps. Normalisation determines the scalar term. -/
theorem double_push_fixed (w w' P R d d' d'' : ι → ℝ) (h h₁ h₂ : ℝ)
    (hh : h ≠ 0) (hunit : ∑ i, w i=1)
    (hprod : ∀ i, w i ≠ 0 ∨ d i ≠ 0 → P i*R i=h)
    (hw' : ∀ i, w' i=w i*P i^2/h)
    (h1 : d' = push w P d 0 h h₁) (h2 : d'' = push w' R d' 0 h h₂)
    (hsum : ∑ i, d'' i = ∑ i, d i) : d''=d := by
  have hex i : d'' i = d i - ((h₁+h₂)/h)*w i := by
    rw [h2,h1]
    by_cases ha : w i ≠ 0 ∨ d i ≠ 0
    · have hs := congrArg (fun t : ℝ => t^2) (hprod i ha)
      simp only [mul_pow] at hs
      simp only [push,hw',Pi.zero_apply,mul_zero,zero_div,add_zero]
      field_simp [hh]
      linear_combination (d i*h-w i*h₁-w i*h₂)*hs
    · push_neg at ha
      simp [push,hw',ha.1,ha.2]
  simp_rw [hex] at hsum
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,hunit,mul_one] at hsum
  have hc : (h₁+h₂)/h=0 := by linarith
  funext i
  simp [hex,hc]


/-- First derivative of the normalised weight update in monomial coordinates. -/
structure StepJet (B : ι → κ → ℝ) (w P : ι → ℝ) (h : ℝ) where
  next : (ι → ℝ) →L[ℝ] (ι → ℝ)
  dp : (ι → ℝ) → ι → ℝ
  dh : (ι → ℝ) → ℝ
  coeff : (ι → ℝ) → κ → ℝ
  form : ∀ d i, dp d i = ∑ j, coeff d j * B i j
  gram : Function.Injective (fun z : κ → ℝ => fun j => moment B w (fun i => ∑ l, z l*B i l) j)
  diff : ∀ d j, moment B d P j + moment B w (dp d) j = 0
  update : ∀ d, next d = push w P d (dp d) h (dh d)
  mass : ∀ d, ∑ i, next d i = 0

theorem StepJet.dp_zero {B : ι → κ → ℝ} {w P : ι → ℝ} {h : ℝ}
    (J : StepJet B w P h) {d : ι → ℝ} (hd : ∀ j, moment B d P j = 0) : J.dp d=0 :=
  variation_zero B w P d _ (J.coeff d) (J.form d) J.gram hd (J.diff d)

/-- On the unit-mass tangent hyperplane, two successive differential
steps have unipotence index at most three. No weight on the negative
level can be positive at the base point. -/
theorem cube_zero {B : ι → κ → ℝ} {w w' P R : ι → ℝ} {h : ℝ}
    (J : StepJet B w P h) (K : StepJet B w' R h)
    (hh : h ≠ 0) (hunit : ∑ i, w i=1)
    (habs : ∀ i, (P i*R i)^2=h^2)
    (hplus : ∀ i, w i ≠ 0 → P i*R i=h)
    (hw' : ∀ i, w' i=w i*P i^2/h)
    (horth : ∀ j, moment B w P j = 0) (horth' : ∀ j, moment B w' R j = 0)
    (d : ι → ℝ) (hd : ∑ i, d i=0) : (((K.next.comp J.next-1 : (ι → ℝ) →L[ℝ] (ι → ℝ))^(3 : ℕ)) d) = 0 := by
  let G := K.next.comp J.next
  let N := G-1
  have hww i : w i=w' i * R i^2/h := by
    rw [hw']
    have hsq := habs i
    rw [mul_pow] at hsq
    field_simp [hh]
    linear_combination -(w i)*hsq
  have hmass (z : ι → ℝ) (hz : ∑ i, z i=0) : ∑ i, N z i = 0 := by
    change (∑ i, (K.next (J.next z) i - z i))=0
    rw [Finset.sum_sub_distrib,K.mass,hz,sub_self]
  have hout (z : ι → ℝ) (i : ι) (hn : P i*R i ≠ h) : N z i = 0 := by
    have hw : w i=0 := not_not.mp fun hw => hn (hplus i hw)
    have hw'0 : w' i=0 := by simp [hw',hw]
    change K.next (J.next z) i-z i=0
    rw [K.update,J.update]
    simp only [push,hw,hw'0,zero_mul,zero_div,mul_zero,add_zero,sub_zero]
    have hsq := habs i
    rw [mul_pow] at hsq
    field_simp [hh]
    linear_combination (z i)*hsq
  have hplus' (i) (hw : w' i ≠ 0) : R i*P i=h := by
    rw [mul_comm]; apply hplus i; intro hz; exact hw (by simp [hw',hz])
  have htransport (z : ι → ℝ) (hz : ∀ i, P i*R i ≠ h → z i = 0) :
      ∀ j, moment B (J.next z) R j = -moment B z P j := by
    intro j
    rw [J.update]
    exact moment_transport B w P R z (J.dp z) h (J.dh z) hh (fun i hi => by
      rcases hi with hw | hd'
      · exact hplus i hw
      · by_contra hne; exact hd' (hz i hne)) (by simpa only [←hw'] using horth') (J.diff z) j
  have hout' (z : ι → ℝ) (hz : ∀ i, P i*R i ≠ h → z i=0) (i : ι) (hi : P i*R i ≠ h) :
      J.next z i = 0 := by
    have hw : w i=0 := not_not.mp fun hw => hi (hplus i hw)
    simp only [J.update,push,hw,hz i hi,zero_mul,zero_div,mul_zero,add_zero,sub_zero]
  have hkernel (z : ι → ℝ) (hz : ∀ i, P i*R i ≠ h → z i=0) :
      ∀ j, moment B (N z) P j = 0 := by
    intro j
    have hrev := moment_transport B w' R P (J.next z) (K.dp (J.next z)) h (K.dh (J.next z)) hh
      (fun i hi => by
        rcases hi with hw | hi
        · exact hplus' i hw
        · rw [mul_comm]; by_contra hn; exact hi (hout' z hz i hn))
      (by simpa only [←hww] using horth) (K.diff (J.next z)) j
    rw [←K.update,htransport z hz j,neg_neg] at hrev
    change (∑ i, (K.next (J.next z) i-z i)*P i*B i j)=0
    simp only [sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hrev
  let z := N (N d)
  have hz : ∀ j, moment B z P j=0 := hkernel (N d) (hout d)
  have hz' : ∀ j, moment B (J.next z) R j=0 := by
    intro j
    simpa [hz] using htransport z (hout (N d)) j
  have hm := hmass (N d) (hmass d hd)
  have hfixed : K.next (J.next z)=z := double_push_fixed w w' P R z (J.next z) (K.next (J.next z))
    h (J.dh z) (K.dh (J.next z)) hh hunit (fun i hi => by
      rcases hi with hw | hd'
      · exact hplus i hw
      · by_contra hn; exact hd' (hout (N d) i hn)) hw'
    (by rw [J.update,J.dp_zero hz]) (by rw [K.update,K.dp_zero hz']) ((K.mass _).trans hm.symm)
  change N (N (N d)) = 0
  exact sub_eq_zero.mpr hfixed
end ForsytheKrylov.Hermitian.Tangent
