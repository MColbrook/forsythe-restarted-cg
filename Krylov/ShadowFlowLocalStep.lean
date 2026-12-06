module
public import Krylov.ShadowFlowMesh

@[expose] public section
noncomputable section
open Set
namespace KrylovAnalysis.FlowComparison
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform one-step comparison in both value and derivative, with the
exact flow for time 1/n and the same initial condition. -/
theorem localFlowStep {U : Set E} {G : E → E} {F : ℕ → E → E} {Φ : ℝ → E → E}
    {K : Set E} {T β r M : ℝ} (hT : 0<T) (hβ : 0<β) (hβ1 : β≤1) (hr : 0<r)
    (hM : 1≤M) (tube : Tube U G Φ K (T+1) r M) (hf : Consistency U G F β) :
    ∃ A : ℝ,0<A ∧ ∃ n₀ : ℕ,1≤n₀ ∧ ∀ n≥n₀,∀ x∈K,
      ‖(F n x,fderiv ℝ (F n) x)-curve Φ (n:ℝ)⁻¹ x‖≤A*((n:ℝ)⁻¹)^(1+β) := by
  obtain ⟨C,hC,n₀,hn₀,step⟩ := hf
  refine ⟨C+M,by linarith,n₀,hn₀,?_⟩
  intro n hn x hx
  let h := (n:ℝ)⁻¹
  have q : (1:ℝ)≤n := by exact_mod_cast hn₀.trans hn
  have hpos : 0<h := inv_pos.mpr (zero_lt_one.trans_le q)
  have hsmall : h≤1 := inv_le_one_of_one_le₀ q
  have time0 : (0:ℝ)∈Icc 0 (T+1) := ⟨le_rfl,by linarith⟩
  let Eul : Jet E := (x+h • G x,1+h • fderiv ℝ G x)
  have xU := tube.domain x hx 0 time0 _ (Metric.mem_closedBall_self hr.le)
  rw [tube.initial x hx] at xU
  have nd : ‖(F n x,fderiv ℝ (F n) x)-Eul‖≤C*(h^β*h) := by
    rw [Prod.norm_def,max_le_iff]
    exact (step n hn).2 x xU
  have td := tube.taylor x hx 0 time0 h hpos.le (by linarith)
  rw [zero_add,tube.initial x hx] at td
  have et : ‖Eul-curve Φ h x‖≤M*h^2 := by
    rw [norm_sub_rev]
    have idc : (fderiv ℝ G x).comp (1 : E →L[ℝ] E)=fderiv ℝ G x := by ext; rfl
    simpa [Eul,field,idc] using td
  have lpow := inv_le_power hpos.le hsmall hβ.le hβ1
  calc
    ‖(F n x,fderiv ℝ (F n) x)-curve Φ h x‖ ≤ C*(h^β*h)+M*h^2 :=
      (norm_sub_le_norm_sub_add_norm_sub _ Eul _).trans (add_le_add nd et)
    _ ≤ (C+M)*h^(1+β) := by
      rw [Real.rpow_add hpos,Real.rpow_one]
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lpow hpos.le)
        (zero_le_one.trans hM)]

#print axioms localFlowStep
end KrylovAnalysis.FlowComparison
