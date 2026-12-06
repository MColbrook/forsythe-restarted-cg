module

public import ProofProject.RestartFourSpectralBranchValueTransport

@[expose] public section


/-!
# Small certified cells for the restart-four spectral derivative DAG

Each theorem below encloses one scalar first-jet operation.  Keeping the
quotient and product DAG explicit avoids replaying the full thirty-coordinate
spectral expression in one certificate.
-/

namespace ProofProject

noncomputable section

open Set
open RestartFourScalarJet

macro "restart_four_branch_derived_jet_certificate" : tactic =>
  `(tactic| set_option leancert.trust "kernel" in checked_multivariate_mem)

macro "restart_four_branch_derived_jet_dsimp" : tactic =>
  `(tactic| dsimp only [RestartFourScalarJet.const,
      RestartFourScalarJet.add, RestartFourScalarJet.neg,
      RestartFourScalarJet.sub, RestartFourScalarJet.mul,
      RestartFourScalarJet.div] at *)

theorem restartFourBranchSpectralDenominatorJet_raw
    (n0 n1 t00 t01 : RestartFourScalarJet)
    (hn0v : n0.value ∈ Icc (-664.657204892 : ℝ) (-664.657204890 : ℝ))
    (hn0s : n0.slope ∈ Icc (-235.965 : ℝ) (-235.953 : ℝ))
    (hn1v : n1.value ∈ Icc (0.0770325095800 : ℝ) (0.0770325095802 : ℝ))
    (hn1s : n1.slope ∈ Icc (-0.047719 : ℝ) (-0.047716 : ℝ))
    (ht00v : t00.value ∈ Icc (-202764.0688261 : ℝ) (-202764.0688259 : ℝ))
    (ht00s : t00.slope ∈ Icc (27214.1 : ℝ) (27215.7 : ℝ))
    (ht01v : t01.value ∈ Icc (30.2522304873 : ℝ) (30.2522304876 : ℝ))
    (ht01s : t01.slope ∈ Icc (-73.0301 : ℝ) (-73.0295 : ℝ)) :
    let d := sub (mul n1 t00) (mul n0 t01)
    d.value ∈ Icc (4487.937883009 : ℝ) (4487.937883327 : ℝ) ∧
      d.slope ∈ Icc (-29630.4169 : ℝ) (-29628.9235 : ℝ) := by
  rcases n0 with ⟨n0v, n0s⟩
  rcases n1 with ⟨n1v, n1s⟩
  rcases t00 with ⟨t00v, t00s⟩
  rcases t01 with ⟨t01v, t01s⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert ht01s; revert t01s; revert ht01v; revert t01v
    revert ht00s; revert t00s; revert ht00v; revert t00v
    revert hn1s; revert n1s; revert hn1v; revert n1v
    revert hn0s; revert n0s; revert hn0v; revert n0v
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralAmplitudeZeroJet_raw
    (n1 d : RestartFourScalarJet)
    (hn1v : n1.value ∈ Icc (0.0770325095800 : ℝ) (0.0770325095802 : ℝ))
    (hn1s : n1.slope ∈ Icc (-0.047719 : ℝ) (-0.047716 : ℝ))
    (hdv : d.value ∈ Icc (4487.937883009 : ℝ) (4487.937883327 : ℝ))
    (hds : d.slope ∈ Icc (-29630.4169 : ℝ) (-29628.9235 : ℝ)) :
    let c0 := div (mul (const 2) n1) d
    c0.value ∈ Icc (0.0000343286879554 : ℝ) (0.0000343286879580 : ℝ) ∧
      c0.slope ∈ Icc (0.00020536916 : ℝ) (0.00020538194 : ℝ) := by
  rcases n1 with ⟨n1v, n1s⟩
  rcases d with ⟨dv, ds⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert hds; revert ds; revert hdv; revert dv
    revert hn1s; revert n1s; revert hn1v; revert n1v
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralAmplitudeOneJet_raw
    (n0 d : RestartFourScalarJet)
    (hn0v : n0.value ∈ Icc (-664.657204892 : ℝ) (-664.657204890 : ℝ))
    (hn0s : n0.slope ∈ Icc (-235.965 : ℝ) (-235.953 : ℝ))
    (hdv : d.value ∈ Icc (4487.937883009 : ℝ) (4487.937883327 : ℝ))
    (hds : d.slope ∈ Icc (-29630.4169 : ℝ) (-29628.9235 : ℝ)) :
    let c1 := div (mul (const 2) (neg n0)) d
    c1.value ∈ Icc (0.296197149857 : ℝ) (0.296197149880 : ℝ) ∧
      c1.slope ∈ Icc (2.0606142 : ℝ) (2.0607182 : ℝ) := by
  rcases n0 with ⟨n0v, n0s⟩
  rcases d with ⟨dv, ds⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert hds; revert ds; revert hdv; revert dv
    revert hn0s; revert n0s; revert hn0v; revert n0v
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralPJet_raw
    (c0 c1 dn0 dn1 : RestartFourScalarJet)
    (hc0v : c0.value ∈ Icc (0.0000343286879554 : ℝ) (0.0000343286879580 : ℝ))
    (hc0s : c0.slope ∈ Icc (0.00020536916 : ℝ) (0.00020538194 : ℝ))
    (hc1v : c1.value ∈ Icc (0.296197149857 : ℝ) (0.296197149880 : ℝ))
    (hc1s : c1.slope ∈ Icc (2.0606142 : ℝ) (2.0607182 : ℝ))
    (hdn0v : dn0.value ∈ Icc (559.935754790 : ℝ) (559.935754794 : ℝ))
    (hdn0s : dn0.slope ∈ Icc (1218.614 : ℝ) (1218.646 : ℝ))
    (hdn1v : dn1.value ∈ Icc (0.198205956691 : ℝ) (0.198205956694 : ℝ))
    (hdn1s : dn1.slope ∈ Icc (-0.389461 : ℝ) (-0.389450 : ℝ)) :
    let p := add (mul c0 dn0) (mul c1 dn1)
    p.value ∈ Icc (0.077929899257 : ℝ) (0.077929899266 : ℝ) ∧
      p.slope ∈ Icc (0.4498957 : ℝ) (0.4499279 : ℝ) := by
  rcases c0 with ⟨c0v, c0s⟩
  rcases c1 with ⟨c1v, c1s⟩
  rcases dn0 with ⟨dn0v, dn0s⟩
  rcases dn1 with ⟨dn1v, dn1s⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert hdn1s; revert dn1s; revert hdn1v; revert dn1v
    revert hdn0s; revert dn0s; revert hdn0v; revert dn0v
    revert hc1s; revert c1s; revert hc1v; revert c1v
    revert hc0s; revert c0s; revert hc0v; revert c0v
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralRJet_raw
    (c0 n0 : RestartFourScalarJet)
    (hc0v : c0.value ∈ Icc (0.0000343286879554 : ℝ) (0.0000343286879580 : ℝ))
    (hc0s : c0.slope ∈ Icc (0.00020536916 : ℝ) (0.00020538194 : ℝ))
    (hn0v : n0.value ∈ Icc (-664.657204892 : ℝ) (-664.657204890 : ℝ))
    (hn0s : n0.slope ∈ Icc (-235.965 : ℝ) (-235.953 : ℝ)) :
    let r := mul c0 n0
    r.value ∈ Icc (-0.022816809786 : ℝ) (-0.022816809783 : ℝ) ∧
      r.slope ∈ Icc (-0.1446090 : ℝ) (-0.1446000 : ℝ) := by
  rcases c0 with ⟨c0v, c0s⟩
  rcases n0 with ⟨n0v, n0s⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert hn0s; revert n0s; revert hn0v; revert n0v
    revert hc0s; revert c0s; revert hc0v; revert c0v
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralG0Jet_raw
    (c0 c1 ta00 ta01 : RestartFourScalarJet)
    (hc0v : c0.value ∈ Icc (0.0000343286879554 : ℝ) (0.0000343286879580 : ℝ))
    (hc0s : c0.slope ∈ Icc (0.00020536916 : ℝ) (0.00020538194 : ℝ))
    (hc1v : c1.value ∈ Icc (0.296197149857 : ℝ) (0.296197149880 : ℝ))
    (hc1s : c1.slope ∈ Icc (2.0606142 : ℝ) (2.0607182 : ℝ))
    (hta00v : ta00.value ∈ Icc (-54080.6130222 : ℝ) (-54080.6130220 : ℝ))
    (hta00s : ta00.slope ∈ Icc (38430 : ℝ) (38640 : ℝ))
    (hta01v : ta01.value ∈ Icc (-21.2006518022 : ℝ) (-21.2006518021 : ℝ))
    (hta01s : ta01.slope ∈ Icc (18.88 : ℝ) (18.95 : ℝ)) :
    let g0 := add (mul c0 ta00) (mul c1 ta01)
    g0.value ∈ Icc (-8.136089129 : ℝ) (-8.136089127 : ℝ) ∧
      g0.slope ∈ Icc (-47.8844 : ℝ) (-47.8534 : ℝ) := by
  rcases c0 with ⟨c0v, c0s⟩
  rcases c1 with ⟨c1v, c1s⟩
  rcases ta00 with ⟨ta00v, ta00s⟩
  rcases ta01 with ⟨ta01v, ta01s⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert hta01s; revert ta01s; revert hta01v; revert ta01v
    revert hta00s; revert ta00s; revert hta00v; revert ta00v
    revert hc1s; revert c1s; revert hc1v; revert c1v
    revert hc0s; revert c0s; revert hc0v; revert c0v
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralG1Jet_raw
    (c0 c1 ta10 ta11 : RestartFourScalarJet)
    (hc0v : c0.value ∈ Icc (0.0000343286879554 : ℝ) (0.0000343286879580 : ℝ))
    (hc0s : c0.slope ∈ Icc (0.00020536916 : ℝ) (0.00020538194 : ℝ))
    (hc1v : c1.value ∈ Icc (0.296197149857 : ℝ) (0.296197149880 : ℝ))
    (hc1s : c1.slope ∈ Icc (2.0606142 : ℝ) (2.0607182 : ℝ))
    (hta10v : ta10.value ∈ Icc (311467.6982057 : ℝ) (311467.6982063 : ℝ))
    (hta10s : ta10.slope ∈ Icc (-219180 : ℝ) (-218970 : ℝ))
    (hta11v : ta11.value ∈ Icc (2.0498980570 : ℝ) (2.0498980571 : ℝ))
    (hta11s : ta11.slope ∈ Icc (4.27 : ℝ) (4.35 : ℝ)) :
    let g1 := add (mul c0 ta10) (mul c1 ta11)
    g1.value ∈ Icc (11.299451381 : ℝ) (11.299451384 : ℝ) ∧
      g1.slope ∈ Icc (61.9305 : ℝ) (61.9657 : ℝ) := by
  rcases c0 with ⟨c0v, c0s⟩
  rcases c1 with ⟨c1v, c1s⟩
  rcases ta10 with ⟨ta10v, ta10s⟩
  rcases ta11 with ⟨ta11v, ta11s⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert hta11s; revert ta11s; revert hta11v; revert ta11v
    revert hta10s; revert ta10s; revert hta10v; revert ta10v
    revert hc1s; revert c1s; revert hc1v; revert c1v
    revert hc0s; revert c0s; revert hc0v; revert c0v
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralDGJet_raw
    (g0 g1 : RestartFourScalarJet)
    (hg0v : g0.value ∈ Icc (-8.136089129 : ℝ) (-8.136089127 : ℝ))
    (hg0s : g0.slope ∈ Icc (-47.8844 : ℝ) (-47.8534 : ℝ))
    (hg1v : g1.value ∈ Icc (11.299451381 : ℝ) (11.299451384 : ℝ))
    (hg1s : g1.slope ∈ Icc (61.9305 : ℝ) (61.9657 : ℝ)) :
    let dg := sub g0 g1
    dg.value ∈ Icc (-19.435540513 : ℝ) (-19.435540508 : ℝ) ∧
      dg.slope ∈ Icc (-109.8501 : ℝ) (-109.7839 : ℝ) := by
  rcases g0 with ⟨g0v, g0s⟩
  rcases g1 with ⟨g1v, g1s⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert hg1s; revert g1s; revert hg1v; revert g1v
    revert hg0s; revert g0s; revert hg0v; revert g0v
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralDEJet_raw
    (ell0 ell1 : RestartFourScalarJet)
    (he0v : ell0.value ∈ Icc (46.9003267691 : ℝ) (46.9003267693 : ℝ))
    (he0s : ell0.slope ∈ Icc (33.984 : ℝ) (33.987 : ℝ))
    (he1v : ell1.value ∈ Icc (-65.3487873806 : ℝ) (-65.3487873804 : ℝ))
    (he1s : ell1.slope ∈ Icc (-19.479 : ℝ) (-19.475 : ℝ)) :
    let de := sub ell0 ell1
    de.value ∈ Icc (112.249114149 : ℝ) (112.249114151 : ℝ) ∧
      de.slope ∈ Icc (53.459 : ℝ) (53.466 : ℝ) := by
  rcases ell0 with ⟨e0v, e0s⟩
  rcases ell1 with ⟨e1v, e1s⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert he1s; revert e1s; revert he1v; revert e1v
    revert he0s; revert e0s; revert he0v; revert e0v
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralDTJet_raw
    (c0 c1 t01 t10 : RestartFourScalarJet)
    (hc0v : c0.value ∈ Icc (0.0000343286879554 : ℝ) (0.0000343286879580 : ℝ))
    (hc0s : c0.slope ∈ Icc (0.00020536916 : ℝ) (0.00020538194 : ℝ))
    (hc1v : c1.value ∈ Icc (0.296197149857 : ℝ) (0.296197149880 : ℝ))
    (hc1s : c1.slope ∈ Icc (2.0606142 : ℝ) (2.0607182 : ℝ))
    (ht01v : t01.value ∈ Icc (30.2522304873 : ℝ) (30.2522304876 : ℝ))
    (ht01s : t01.slope ∈ Icc (-73.0301 : ℝ) (-73.0295 : ℝ))
    (ht10v : t10.value ∈ Icc (245367.2076810 : ℝ) (245367.2076814 : ℝ))
    (ht10s : t10.slope ∈ Icc (-130910.9 : ℝ) (-130908.3 : ℝ)) :
    let dt := sub (const 2) (add (mul c1 t01) (mul c0 t10))
    dt.value ∈ Icc (-15.383758757 : ℝ) (-15.383758753 : ℝ) ∧
      dt.slope ∈ Icc (-86.6104 : ℝ) (-86.6036 : ℝ) := by
  rcases c0 with ⟨c0v, c0s⟩
  rcases c1 with ⟨c1v, c1s⟩
  rcases t01 with ⟨t01v, t01s⟩
  rcases t10 with ⟨t10v, t10s⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert ht10s; revert t10s; revert ht10v; revert t10v
    revert ht01s; revert t01s; revert ht01v; revert t01v
    revert hc1s; revert c1s; revert hc1v; revert c1v
    revert hc0s; revert c0s; revert hc0v; revert c0v
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralTraceJet_raw
    (kappa p r de dt : RestartFourScalarJet)
    (hkv : kappa.value ∈ Icc (-125.3530577469 : ℝ) (-125.3530577466 : ℝ))
    (hks : kappa.slope ∈ Icc (-64.860 : ℝ) (-64.854 : ℝ))
    (hpv : p.value ∈ Icc (0.077929899257 : ℝ) (0.077929899266 : ℝ))
    (hps : p.slope ∈ Icc (0.4498957 : ℝ) (0.4499279 : ℝ))
    (hrv : r.value ∈ Icc (-0.022816809786 : ℝ) (-0.022816809783 : ℝ))
    (hrs : r.slope ∈ Icc (-0.1446090 : ℝ) (-0.1446000 : ℝ))
    (hdev : de.value ∈ Icc (112.249114149 : ℝ) (112.249114151 : ℝ))
    (hdes : de.slope ∈ Icc (53.459 : ℝ) (53.466 : ℝ))
    (hdtv : dt.value ∈ Icc (-15.383758757 : ℝ) (-15.383758753 : ℝ))
    (hdts : dt.slope ∈ Icc (-86.6104 : ℝ) (-86.6036 : ℝ)) :
    let tr := add (add (mul kappa p) (mul r de)) dt
    tr.value ∈ Icc (-27.713676607 : ℝ) (-27.713676600 : ℝ) ∧
      tr.slope ∈ Icc (-165.5170 : ℝ) (-165.5044 : ℝ) := by
  rcases kappa with ⟨kv, ks⟩
  rcases p with ⟨pv, ps⟩
  rcases r with ⟨rv, rs⟩
  rcases de with ⟨dev, des⟩
  rcases dt with ⟨dtv, dts⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert hdts; revert dts; revert hdtv; revert dtv
    revert hdes; revert des; revert hdev; revert dev
    revert hrs; revert rs; revert hrv; revert rv
    revert hps; revert ps; revert hpv; revert pv
    revert hks; revert ks; revert hkv; revert kv
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralConstantJet_raw
    (kappa dt p r dg : RestartFourScalarJet)
    (hkv : kappa.value ∈ Icc (-125.3530577469 : ℝ) (-125.3530577466 : ℝ))
    (hks : kappa.slope ∈ Icc (-64.860 : ℝ) (-64.854 : ℝ))
    (hdtv : dt.value ∈ Icc (-15.383758757 : ℝ) (-15.383758753 : ℝ))
    (hdts : dt.slope ∈ Icc (-86.6104 : ℝ) (-86.6036 : ℝ))
    (hpv : p.value ∈ Icc (0.077929899257 : ℝ) (0.077929899266 : ℝ))
    (hps : p.slope ∈ Icc (0.4498957 : ℝ) (0.4499279 : ℝ))
    (hrv : r.value ∈ Icc (-0.022816809786 : ℝ) (-0.022816809783 : ℝ))
    (hrs : r.slope ∈ Icc (-0.1446090 : ℝ) (-0.1446000 : ℝ))
    (hdgv : dg.value ∈ Icc (-19.435540513 : ℝ) (-19.435540508 : ℝ))
    (hdgs : dg.slope ∈ Icc (-109.8501 : ℝ) (-109.7839 : ℝ)) :
    let co := mul kappa (sub (mul dt p) (mul r dg))
    co.value ∈ Icc (205.86880598 : ℝ) (205.86880606 : ℝ) ∧
      co.slope ∈ Icc (2486.38 : ℝ) (2486.74 : ℝ) := by
  rcases kappa with ⟨kv, ks⟩
  rcases dt with ⟨dtv, dts⟩
  rcases p with ⟨pv, ps⟩
  rcases r with ⟨rv, rs⟩
  rcases dg with ⟨dgv, dgs⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert hdgs; revert dgs; revert hdgv; revert dgv
    revert hrs; revert rs; revert hrv; revert rv
    revert hps; revert ps; revert hpv; revert pv
    revert hdts; revert dts; revert hdtv; revert dtv
    revert hks; revert ks; revert hkv; revert kv
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralDiscriminantJet_raw
    (tr co : RestartFourScalarJet)
    (htrv : tr.value ∈ Icc (-27.713676607 : ℝ) (-27.713676600 : ℝ))
    (htrs : tr.slope ∈ Icc (-165.5170 : ℝ) (-165.5044 : ℝ))
    (hcov : co.value ∈ Icc (205.86880598 : ℝ) (205.86880606 : ℝ))
    (hcos : co.slope ∈ Icc (2486.38 : ℝ) (2486.74 : ℝ)) :
    let di := sub (mul tr tr) (mul (const 4) co)
    di.value ∈ Icc (-55.42735356 : ℝ) (-55.42735284 : ℝ) ∧
      di.slope ∈ Icc (-773.49 : ℝ) (-771.35 : ℝ) := by
  rcases tr with ⟨trv, trs⟩
  rcases co with ⟨cov, cos⟩
  restart_four_branch_derived_jet_dsimp
  constructor
  all_goals
    revert hcos; revert cos; revert hcov; revert cov
    revert htrs; revert trs; revert htrv; revert trv
    restart_four_branch_derived_jet_certificate

theorem restartFourBranchSpectralHopfSlope_raw
    (tr di : RestartFourScalarJet)
    (htrs : tr.slope ∈ Icc (-165.5170 : ℝ) (-165.5044 : ℝ))
    (hdis : di.slope ∈ Icc (-773.49 : ℝ) (-771.35 : ℝ)) :
    (sub (div tr (const 2)) (div di (const 4))).slope ∈
      Icc (110.07 : ℝ) (110.63 : ℝ) := by
  rcases tr with ⟨trv, trs⟩
  rcases di with ⟨div, dis⟩
  restart_four_branch_derived_jet_dsimp
  simp only [mul_zero, sub_zero] at *
  clear trv div
  revert hdis; revert dis
  revert htrs; revert trs
  restart_four_branch_derived_jet_certificate

end


end ProofProject
