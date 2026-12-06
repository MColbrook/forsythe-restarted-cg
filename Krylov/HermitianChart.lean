module
public import Krylov.HermitianMap
public import RestartedCG.CanonicalZeroExtension
public import RestartedCG.FiniteAffineWeightChart

/-! # The return derivative in affine weight coordinates -/
@[expose] public section
noncomputable section
open Filter Polynomial ProofProject
open scoped BigOperators Topology
namespace ForsytheKrylov.Hermitian.Map
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem zero_extension (s : ℕ) (S : Finset ι) (x : ι → ℝ) (w : S → ℝ) :
    let E := RestartedCG.extendWeightsByZero S
    let mu := fun i : S => x i
    (regular s x (E w) ↔ regular s mu w) ∧
    (∀ i : S, P s x (E w) i = P s mu w i) ∧
    H s x (E w) = H s mu w ∧
    T s x (E w) = E (T s mu w) := by
  intro E mu
  have htilt : tilt s x (E w)=E (tilt s mu w) := by
    funext i
    by_cases hi : i ∈ S <;> simp [tilt,E,mu,RestartedCG.extendWeightsByZero,hi]
  obtain ⟨_,hg,hc,_⟩ := RestartedCG.canonicalZeroExtension S s (fun i => (x i)⁻¹) (tilt s mu w)
  have hcoef : coeff s x (E w)=coeff s mu w := by
    unfold coeff; rw [htilt]; exact hc
  have hp (i : S) : P s x (E w) i=P s mu w i := by
    rw [P,P,hcoef]; rfl
  have hsum := (RestartedCG.canonicalZeroExtension S s x w).1 (fun i => P s x (E w) i ^2)
  have he : H s x (E w)=H s mu w := hsum.trans (Finset.sum_congr rfl fun i _ => by rw [hp])
  refine ⟨by unfold regular; rw [htilt,hg],hp,he,?_⟩
  funext i
  by_cases hi : i ∈ S
  · change E w i * P s x (E w) i^2 / H s x (E w) = E (T s mu w) i
    rw [he,show P s x (E w) i=P s mu w ⟨i,hi⟩ from hp ⟨i,hi⟩]
    simp [T,E,RestartedCG.extendWeightsByZero,hi]
  · simp [T,E,RestartedCG.extendWeightsByZero,hi]

private def jetAt {s : ℕ} {x w : ι → ℝ} (hx0 : ∀ i, x i≠0) (hd : regular s x w)
    {h : ℝ} (hh : h ≠ 0) (he : H s x w=h) : Tangent.StepJet (B s x) w (P s x w) h := by
  let J := jet hx0 hd (he.trans_ne hh)
  refine ⟨J.next,J.dp,J.dh,J.coeff,J.form,J.gram,J.diff,?_,J.mass⟩
  intro d
  rw [←he]
  exact J.update d

theorem ambient_cube {s : ℕ} {x w : ι → ℝ} (hx0 : ∀ i, x i≠0)
    (hd : regular s x w) (hd' : regular s x (T s x w)) (hh : H s x w ≠ 0)
    (he : H s x (T s x w)=H s x w) (hunit : ∑ i, w i=1)
    (habs : ∀ i, (P s x w i*P s x (T s x w) i)^2=H s x w^2)
    (hplus : ∀ i, w i ≠ 0 → P s x w i*P s x (T s x w) i=H s x w)
    (d : ι → ℝ) (hd0 : ∑ i, d i=0) :
    (((fderiv ℝ (T s x ∘ T s x) w - 1 : (ι → ℝ) →L[ℝ] (ι → ℝ))^(3:ℕ)) d)=0 := by
  have hcomp := (T_analytic hd' (he.trans_ne hh)).differentiableAt.hasFDerivAt.comp w
    (T_analytic hd hh).differentiableAt.hasFDerivAt
  rw [hcomp.fderiv]
  exact Tangent.cube_zero (jet hx0 hd hh) (jetAt hx0 hd' hh he) hh hunit habs hplus (fun _ => rfl)
    (normal s x w hx0 hd) (normal s x _ hx0 hd') d hd0

theorem return_fixed {s : ℕ} {x w : ι → ℝ} (hh : H s x w ≠ 0)
    (he : H s x (T s x w)=H s x w)
    (habs : ∀ i, (P s x w i*P s x (T s x w) i)^2=H s x w^2) :
    T s x (T s x w)=w := by
  funext i
  change (w i*P s x w i^2/H s x w)*P s x (T s x w) i^2/H s x (T s x w)=w i
  rw [he]
  field_simp [hh]
  linear_combination w i*(habs i)

theorem chart_cube {s : ℕ} {x : ι → ℝ} (k : ι) (v : {i // i≠k} → ℝ) (hx0 : ∀ i, x i≠0) :
    let W := RestartedCG.reconstructUnitWeights k
    let D := RestartedCG.weightCoordinatesWithout k
    let G := D ∘ T s x ∘ T s x ∘ W
    let w := W v
    regular s x w → regular s x (T s x w) → H s x w ≠ 0 → H s x (T s x w)=H s x w →
    (∀ i, (P s x w i*P s x (T s x w) i)^2=H s x w^2) →
    (∀ i, w i ≠ 0 → P s x w i*P s x (T s x w) i=H s x w) →
    ContDiffAt ℝ 1 G v ∧ G v=v ∧ (fderiv ℝ G v-1)^3=0 := by
  intro W D G w hd hd' hh he ha hp
  obtain ⟨hunit,hdw,hwd,hWa,hDa,_⟩ := RestartedCG.finiteAffineWeightChart k
  let F := T s x ∘ T s x
  have hF : AnalyticAt ℝ F w := (T_analytic hd' (he.trans_ne hh)).comp (T_analytic hd hh)
  have hG : AnalyticAt ℝ G v := by
    change AnalyticAt ℝ ((D ∘ F) ∘ W) v
    exact ((hDa _).comp hF).comp (hWa v)
  have hfix : G v=v := by
    change D (T s x (T s x w))=v
    rw [return_fixed hh he ha]
    exact hdw v
  refine ⟨hG.contDiffAt,hfix,?_⟩
  let A := fderiv ℝ F w
  let L := fderiv ℝ W v
  let M := fderiv ℝ G v
  have hW : HasFDerivAt W L v := (hWa v).differentiableAt.hasFDerivAt
  have hD := (hDa w).differentiableAt.hasFDerivAt.comp v hW
  have hDI : ∀ a, D (W a) = a := hdw
  have hDWid : D ∘ W = id := funext hDI
  rw [hDWid] at hD
  have hLInj : Function.Injective L := by
    have h1 := hD.fderiv
    rw [fderiv_id] at h1
    intro a b hab
    have := congrArg (fderiv ℝ D w) hab
    have hlin : (fderiv ℝ D w).comp L = ContinuousLinearMap.id ℝ _ := h1.symm
    change ((fderiv ℝ D w).comp L) a = ((fderiv ℝ D w).comp L) b at this
    rwa [hlin] at this
  have hWt : HasFDerivAt W L (G v) := by rwa [hfix]
  have hM : HasFDerivAt G M v := hG.differentiableAt.hasFDerivAt
  have hA : HasFDerivAt F A w := hF.differentiableAt.hasFDerivAt
  have hcompH : AnalyticAt ℝ ((H s x ∘ T s x) ∘ W) v := ((H_analytic hd').comp (T_analytic hd hh)).comp (hWa v)
  have hnear : ∀ᶠ u in 𝓝 v, H s x (T s x (W u)) ≠ 0 :=
    hcompH.continuousAt.eventually_ne (he.trans_ne hh)
  have hint : L.comp M = A.comp L := by
    apply HasFDerivAt.unique (hWt.comp v hM)
    apply (hA.comp v hW).congr_of_eventuallyEq
    filter_upwards [hnear] with u hu
    exact hwd _ (T_sum hu)
  have hsum (z) : ∑ i,L z i=0 := by
    let Z : (ι → ℝ) →L[ℝ] ℝ := ∑ i,ContinuousLinearMap.proj (R:=ℝ) i
    have h1 := Z.hasFDerivAt.comp v hW
    have h2 : Z ∘ W = fun _ => (1:ℝ) := by
      funext a
      simpa [Z,ContinuousLinearMap.sum_apply] using hunit a
    rw [h2] at h1
    have h3 := DFunLike.congr_fun (h1.unique (hasFDerivAt_const (x:=v) 1)) z
    simpa [Z,ContinuousLinearMap.sum_apply] using h3
  have step (a) : L ((M-1) a) = (A-1) (L a) := by
    have h := DFunLike.congr_fun hint a
    change L (M a-a)= A (L a)-L a
    rw [map_sub]; exact congrArg (fun t => t-L a) h
  ext a : 1
  apply hLInj
  have h := ambient_cube hx0 hd hd' hh he (hunit v) ha hp (L a) (hsum a)
  change L ((M-1) ((M-1) ((M-1) a)))=L 0
  rw [step,step,step,map_zero]
  exact h

end ForsytheKrylov.Hermitian.Map
