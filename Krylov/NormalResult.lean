module

public import Krylov.NormalContract
public import Krylov.Normal
public import Krylov.NormalCircle

@[expose] public section
noncomputable section

namespace ForsytheKrylov.Normal

theorem gradeOneMore : NormalContract.GradeOneMore := by
  intro s _ E _ _ x hx h0 r p hr0
  dsimp only
  intro h
  have hr : IsSpectralRun x r p := by
    simpa only [IsSpectralRun, Fintype.card_fin, mass] using h
  exact ⟨fun k i => ⟨all_active x hx h0 r p hr hr0 k i, congrFun
    (run_weights_two x hx h0 r p hr hr0 k) i, run_phases_two x hx h0 r p hr hr0 k i⟩,
    run_ratio x hx h0 r p hr hr0, run_parity_convergence x hx h0 r p hr hr0⟩

theorem planeCircle : NormalContract.PlaneCircle := by
  intro r t hr
  dsimp only
  intro h
  have run := NormalCircle.plane_run r t h hr
  exact ⟨fun k => ⟨(run k).1, (run k).2.2.2⟩, NormalCircle.plane_run_circle r t h hr⟩

end ForsytheKrylov.Normal
