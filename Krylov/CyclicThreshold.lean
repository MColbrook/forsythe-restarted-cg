module
public import Krylov.EuclideanResidual
public import Krylov.GradeMatrix

/-! The cyclic matrix in the supplement, with the sharp restart threshold. -/
@[expose] public section
noncomputable section
open Finset Matrix Filter WithLp
open scoped BigOperators Topology MatrixOrder NNReal
namespace KrylovAnalysis.CyclicThreshold
open EuclideanResidual Cyclic ForsytheKrylov ForsytheKrylov.HermitianContract
variable {n d : ℕ} [NeZero d]

def root (B : Mat n) (d : ℕ) : Mat n := B ^ ((d : ℝ)⁻¹)

theorem root_pow (B : Mat n) (hB : B.PosDef) : root B d ^ d = B := by
  have hb : 0 ≤ B := hB.posSemidef.nonneg
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  unfold root
  rw [← CFC.rpow_natCast (B ^ ((d : ℝ)⁻¹)) d CFC.rpow_nonneg, CFC.rpow_rpow_of_exponent_nonneg _ _ _ (by positivity) (by positivity) hb,
    inv_mul_cancel₀ hd, CFC.rpow_one _ hb]

theorem root_op (B : Mat n) (hB : B.PosDef) : op (root B d)^d = op B := by
  ext1 v
  have h := op_power (root B d) d v.ofLp
  rw [root_pow B hB] at h
  exact h

def unit (u : Space n) := ‖u‖⁻¹ • u
def unitBlocks (w : Blocks d (Space n)) := (Real.sqrt (blockEnergy w))⁻¹ • w
def blockRun (B : Mat n) (diam : ℕ) [NeZero diam] (s : ℕ) (r : ℕ → Blocks diam (Space n)) :=
  ∀ k, isMinimum (attainable (shift (d:=diam) (op (root B diam))) (r k) s) blockEnergy (r (k+1))

theorem unit_single (v : Space n) :
    unitBlocks (singleBlock (0 : ZMod d) v) = singleBlock 0 (unit v) := by
  rw [unitBlocks,singleEnergy,Real.sqrt_sq (norm_nonneg v)]
  funext i
  by_cases hi : i=0 <;> simp [singleBlock,hi,unit]

theorem lift_run (B : Mat n) (hB : B.PosDef) (s : ℕ) (u : ℕ → Space n)
    (hr : minRun (op B) (s/d) u) : blockRun B d s (fun k => singleBlock 0 (u k)) := by
  intro k
  apply (cycle _ _ _ _).2
  simpa [singleBlock,root_op B hB] using (show True ∧
    isMinimum (attainable (op B) (u k) (s/d)) (fun v => ‖v‖^2) (u (k+1)) from ⟨trivial,hr k⟩)

theorem continuous_single : Continuous (singleBlock (0 : ZMod d) : Space n → Blocks d (Space n)) := by
  apply continuous_pi
  intro i
  by_cases hi : i=0
  · simp only [singleBlock,hi,ite_true]; exact continuous_id
  · simp [singleBlock,hi,continuous_const]

theorem small (B : Mat n) (hB : B.PosDef) (s : ℕ) (hs : s < 4*d) (u₀ : Space n)
    (r : ℕ → Blocks d (Space n)) (h0 : r 0 = singleBlock 0 u₀) (hr : blockRun B d s r) :
    (∃ k, r k = 0) ∨ ∀ j : Fin 2, ∃ v, Tendsto (fun k => unitBlocks (r (2*k+j.val))) atTop (𝓝 v) := by
  obtain ⟨shape,red,stationary⟩ := Cyclic.run (op (root B d)) u₀ s r h0 hr
  by_cases hsd : s<d
  · exact Or.inr fun j => ⟨unitBlocks (singleBlock 0 u₀), by simpa only [stationary hsd] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => unitBlocks (singleBlock (0 : ZMod d) u₀)) atTop _)⟩
  rw [root_op B hB] at red
  let u := fun k => r k 0
  obtain ⟨b,x,hx,hres⟩ := to_iterates B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit) (s/d) u red
  have hs' : 1 ≤ s/d := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (NeZero.ne d))).2 (by omega)
  have hq : s/d < 4 := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne d))).2 hs
  rcases (GradeMatrix.positiveClassification (s/d) n hs' true).2 (by omega) B b (x 0) x hB hx with
    ⟨k,hk⟩ | hpar
  · have hu : u k = 0 := by rw [← hres k, hk]; rfl
    exact Or.inl ⟨k, by rw [shape k]; change singleBlock 0 (u k) = _; ext i; simp [hu,singleBlock]⟩
  · refine Or.inr fun j => ?_
    obtain ⟨v,hv⟩ := hpar j
    have ht := (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.tendsto.comp
      (RealSystems.converges.mp hv)
    have ha (k : ℕ) : embed (directions B b x k) = unit (u k) := by
      rw [← hres k,unit,norm_embed]; rfl
    have hu : Tendsto (fun k => unit (u (2*k+j.val))) atTop (𝓝 (embed v)) := by
      change Tendsto (fun k => embed (directions B b x (2*k+j.val))) atTop (𝓝 (embed v)) at ht
      simpa only [ha] using ht
    refine ⟨singleBlock 0 (embed v),?_⟩
    have hh (k : ℕ) : unitBlocks (r k) = singleBlock 0 (unit (u k)) := by
      calc _ = unitBlocks (singleBlock 0 (u k)) := congrArg unitBlocks (shape k)
           _ = _ := unit_single _
    simpa only [hh,Function.comp_def] using continuous_single.continuousAt.tendsto.comp hu

theorem large (s : ℕ) (hs : 4*d ≤ s) :
    let n := s/d+4
    ∃ (B : Mat n) (u₀ : Space n) (r : ℕ → Blocks d (Space n)), B.PosDef ∧
      r 0 = singleBlock 0 u₀ ∧ blockRun B d s r ∧ (∀ k, r k ≠ 0) ∧
      ¬ ∃ v, Tendsto (fun k => unitBlocks (r (2*k))) atTop (𝓝 v) := by
  intro m
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨B,_,hB,hex⟩ := Hermitian.positiveWitness (s/d) m ((Nat.le_div_iff_mul_le hd).2 hs) le_rfl
  obtain ⟨b,x₀,x,hx,hn,hbad⟩ := hex true
  let u := fun k => embed (res B b (x k))
  have hunit (k) : unit (u k) = embed (directions B b x k) := by rw [unit,show ‖u k‖ = _ from norm_embed _]; rfl
  refine ⟨B,u 0,fun k => singleBlock 0 (u k),hB,rfl,lift_run B hB s u (of_iterates _ _ _ _ hx hn),?_,?_⟩
  · intro k hz
    apply hn k
    have h := congrFun hz (0 : ZMod d)
    exact congrArg ofLp (show u k = 0 by simpa [singleBlock] using h)
  · rintro ⟨v,hv⟩
    apply hbad
    refine ⟨(v 0).ofLp,RealSystems.converges.mpr ?_⟩
    have h := (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).continuousAt.tendsto.comp
      ((continuous_apply (0 : ZMod d)).continuousAt.tendsto.comp hv)
    simpa [Function.comp_def,unit_single,singleBlock,hunit,embed] using h

end KrylovAnalysis.CyclicThreshold
