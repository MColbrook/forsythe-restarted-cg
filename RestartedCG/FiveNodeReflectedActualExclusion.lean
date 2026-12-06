module

public import RestartedCG.FiveNodeReflectedActualExclusionStatement
public import RestartedCG.FiveNodeActualExclusion
public import RestartedCG.AffineReflectionDualOrbit
public import RestartedCG.AffineReflectionPolynomials

@[expose] public section


open Polynomial Filter Set
open scoped BigOperators Topology

namespace RestartedCG

set_option maxHeartbeats 4000000 in
theorem fiveNodeReflectedActualExclusion : FiveNodeReflectedActualExclusion := by
  classical
  intro J A c α l u g h M β Pe Po P K w ν H S D DX Q q d hJA hJ hl hu hg hh hM hαβ hβl hSide
    hPoly hExt hPeα hPoα hSign hPdeg hPedeg hPodeg hPe hPo hq hH hHbound hErr
    hK hw hν hOrth hPrimN hDualN hPrimU hDualU hTrans hDecay φ v hφ hv
  let T := reflectedNode c
  let J' := reflectedNodes c J
  let A' := reflectedNodes c A
  let S' := reflectedNodes c S
  let P' (n : ℕ) := reflectedPolynomial c 3 (P n)
  let K' (n : ℕ) := reflectedPolynomial c d (K n)
  let Pe' := reflectedPolynomial c 3 Pe
  let Po' := reflectedPolynomial c 3 Po
  let w' (n : ℕ) (x : ℝ) := w n (T x)
  let ν' (n : ℕ) (x : ℝ) := ν n (T x)
  let v' (x : ℝ) := v (T x)
  let d' := A'.card + 1
  let q' (n : ℕ) := P' n * P' (n + 1)
  let Q' := Pe' * Po'
  let L := C c - (X : ℝ[X])
  obtain ⟨hDeg, hMonic, hEval, hNodal, hDerivative⟩ := affineReflectionPolynomials
  have hSA : S' = J' ∪ A' := reflectedNodes_union c J A
  have hAcard : A'.card = A.card := reflectedNodes_card c A
  have hd : d' = d := by dsimp only [d', d]; rw [hAcard]
  have hS : S.card = 3 + d + 1 := by
    change (J ∪ A).card = 3 + (A.card + 1) + 1
    rw [Finset.card_union_of_disjoint hJA, hJ]
    omega
  have hEquations : FinitePrimalDualEquations S' d' w' ν' P' K' H := by
    rw [hd]
    exact affineReflectionDualOrbit c S 3 d w ν P K H hS
      ⟨hOrth, hPrimN, hDualN, hPrimU, hDualU, hTrans⟩
  obtain ⟨hNewPoly, hNewExt⟩ := fiveNodeReflectedProductIdentity c α h J A Pe Po hJ hPoly hExt
  have hNewSign (b : Bool) :
      let F := if b then Pe' else Po'
      F.eval (T u) * (Lagrange.nodal J' id).derivative.eval (T u) ≤ 0 ∧
        0 ≤ F.eval (T l) * (Lagrange.nodal J' id).derivative.eval (T l) := by
    have hD (x : ℝ) :
        (Lagrange.nodal J' id).derivative.eval (T x) = D.derivative.eval x := by
      rw [show (Lagrange.nodal J' id).derivative.eval (T x) =
        (-1 : ℝ) ^ (J.card + 1) * D.derivative.eval x from hDerivative c x J, hJ]
      norm_num
    have hP' (F : ℝ[X]) (x : ℝ) :
        (reflectedPolynomial c 3 F).eval (T x) = -F.eval x := by
      rw [show (reflectedPolynomial c 3 F).eval (T x) = (-1 : ℝ) ^ 3 * F.eval x from hEval c x 3 F]
      norm_num
    have h := hSign b
    cases b
    · change Po.eval l * D.derivative.eval l ≤ 0 ∧ 0 ≤ Po.eval u * D.derivative.eval u at h
      change Po'.eval (T u) * _ ≤ 0 ∧ 0 ≤ Po'.eval (T l) * _
      rw [hD u, hD l, hP' Po u, hP' Po l, neg_mul, neg_mul]
      exact ⟨neg_nonpos.mpr h.2, neg_nonneg.mpr h.1⟩
    · change Pe.eval l * D.derivative.eval l ≤ 0 ∧ 0 ≤ Pe.eval u * D.derivative.eval u at h
      change Pe'.eval (T u) * _ ≤ 0 ∧ 0 ≤ Pe'.eval (T l) * _
      rw [hD u, hD l, hP' Pe u, hP' Pe l, neg_mul, neg_mul]
      exact ⟨neg_nonpos.mpr h.2, neg_nonneg.mpr h.1⟩
  have hPdeg' (n : ℕ) : (P' n).natDegree ≤ 3 := (hDeg c 3 (P n)).trans_le (hPdeg n)
  have hPedeg' : Pe'.natDegree ≤ 3 := (hDeg c 3 Pe).trans_le hPedeg
  have hPodeg' : Po'.natDegree ≤ 3 := (hDeg c 3 Po).trans_le hPodeg
  have hPe' : tendstoPolynomialCoefficients (fun n ↦ P' (2 * n)) Pe' :=
    affineReflectionCoefficientLimits c 3 3 (fun n ↦ P (2 * n)) Pe (fun n ↦ hPdeg _) hPedeg hPe
  have hPo' : tendstoPolynomialCoefficients (fun n ↦ P' (2 * n + 1)) Po' :=
    affineReflectionCoefficientLimits c 3 3 (fun n ↦ P (2 * n + 1)) Po (fun n ↦ hPdeg _) hPodeg hPo
  have hqDeg (n : ℕ) : (q n).natDegree ≤ 6 :=
    natDegree_mul_le.trans (Nat.add_le_add (hPdeg _) (hPdeg _))
  have hQDeg : Q.natDegree ≤ 6 := natDegree_mul_le.trans (Nat.add_le_add hPedeg hPodeg)
  have hqEq (n : ℕ) : q' n = (q n).comp L := reflectedPolynomial_sameDegree_mul c 3 _ _
  have hQEq : Q' = Q.comp L := reflectedPolynomial_sameDegree_mul c 3 _ _
  have hq' : tendstoPolynomialCoefficients q' Q' := by
    intro j
    simpa only [reflectedPolynomial, pow_zero, map_one, one_mul, ← hqEq, ← hQEq, L] using
      affineReflectionCoefficientLimits c 6 0 q Q hqDeg hQDeg hq j
  obtain ⟨B, hB, hEst⟩ := affineReflectionCoefficientEstimate c 5
  have hErr' : ∀ᶠ n in atTop, (q' n - Q').natDegree ≤ 5 ∧
      ∀ j, |(q' n - Q').coeff j| ≤ (B * M) * (h - H n) := by
    filter_upwards [hErr] with n hn
    rw [hqEq, hQEq, ← sub_comp]
    constructor
    · have h := hDeg c 0 (q n - Q)
      simpa only [reflectedPolynomial, pow_zero, map_one, one_mul, L] using h.trans_le hn.1
    · intro j
      simpa only [mul_assoc] using hEst (q n - Q) (M * (h - H n)) hn.1
        (mul_nonneg hM (sub_nonneg.mpr (hHbound n).2)) hn.2 j
  have hK' (n : ℕ) : IsMonicOfDegree (K' n) d' := by
    rw [hd]
    exact hMonic c d (K n) (hK n)
  have hPeα' : Pe'.eval (T α) < 0 := by
    have h := hEval c α 3 Pe
    norm_num at h
    change Pe'.eval (T α) = -Pe.eval α at h
    rw [h]
    exact neg_neg_of_pos hPeα
  have hPoα' : Po'.eval (T α) < 0 := by
    have h := hEval c α 3 Po
    norm_num at h
    change Po'.eval (T α) = -Po.eval α at h
    rw [h]
    exact neg_neg_of_pos hPoα
  have hSide' (x : ℝ) (hx : x ∈ A') : x ≤ T β := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact sub_le_sub_left (hSide y hy) c
  have hw' (n : ℕ) (x : ℝ) (hx : x ∈ J' ∪ A') : 0 < w' n x ∧ w' n x ≤ 1 := by
    rw [← hSA] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [w', T, reflectedNode_involutive c y] using hw n y hy
  have hν' (n : ℕ) (x : ℝ) (hx : x ∈ J' ∪ A') : 0 < ν' n x := by
    rw [← hSA] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [ν', T, reflectedNode_involutive c y] using hν n y hy
  have hDecay' (x : ℝ) (hx : x ∈ A') : Tendsto (fun n ↦ w' n x) atTop (𝓝 0) := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [w', T, reflectedNode_involutive c y] using hDecay y hy
  have hv' (x : ℝ) (hx : x ∈ J') : Tendsto (fun n ↦ w' (φ n) x) atTop (𝓝 (v' x)) ∧ 0 < v' x := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [w', v', T, reflectedNode_involutive c y] using hv y hy
  exact fiveNodeActualExclusion J' A' (T α) (T u) (T l) (T g) h (B * M) (T β)
    Pe' Po' P' K' w' ν' H (reflectedNodes_disjoint c hJA) ((reflectedNodes_card c J).trans hJ)
    (reflectedNodes_mem.mpr hu) (reflectedNodes_mem.mpr hl) (reflectedNodes_mem.mpr hg)
    hh (mul_nonneg hB hM) (sub_le_sub_left hβl c) (sub_lt_sub_left hαβ c) hSide'
    hNewPoly hNewExt hPeα' hPoα' hNewSign hPdeg' hPedeg' hPodeg'
    hPe' hPo' hq' hH hHbound hErr' hK' hw' hν'
    (by simpa only [hSA, d', ForsytheCG.finiteMoment] using hEquations.orthogonal)
    (by simpa only [hSA] using hEquations.primal_nodal)
    (by simpa only [hSA] using hEquations.dual_nodal)
    (by simpa only [hSA] using hEquations.primal_update)
    (by simpa only [hSA] using hEquations.dual_update)
    (by simpa only [hSA] using hEquations.dual_transport)
    hDecay' φ v' hφ hv'

end RestartedCG
