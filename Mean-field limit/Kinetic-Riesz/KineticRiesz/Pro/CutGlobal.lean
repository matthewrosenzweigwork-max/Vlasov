module
public import KineticRiesz.Pro.AngPaths
/-! C4Unif and AngPaths with separate source and evaluation radii. The constants depend
only on the bounded support of the transported data. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Set Metric
open scoped NNReal ENNReal
open KineticRiesz.Impl.LaneA.LemEst
namespace KineticRiesz.Impl.LaneE.C4
variable {d : ℕ}
theorem unif_le_global {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {F₀ B : Phase d → ℝ} (hF₀0 : ∀ z, 0 ≤ F₀ z) (hF₀c : HasCompactSupport F₀) {L : ℝ≥0}
    (hL : LipschitzWith L F₀) {M : ℝ} (hM : ∀ z, F₀ z ≤ M) (hB0 : ∀ z, 0 ≤ B z)
    (hB1 : ∀ z, B z ≤ 1) {m : ℝ} (hm : 0 < m) {b : ℝ} (hb : 0 < b) {f g : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 F₀ 0 b f)
    (hg : IsSmoothRieszSol s 1 (fun z => B z * F₀ z / m) 0 b g)
    {Φ Ψ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ) {K : ℝ≥0} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b)
    (hV : ∀ u ∈ Icc (0 : ℝ) t,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    {R : ℝ} (hR : 0 ≤ R) {W : ℝ} (hW : R ≤ W)
    (hpath : ∀ u ∈ Icc (0 : ℝ) t, ∀ v ∈ Icc (0 : ℝ) u, ∀ z z', Ψ u z = Φ u z' →
      (F₀ z ≠ 0 ∨ F₀ z' ≠ 0) → ‖Ψ v z‖ ≤ R)
    {η : ℝ} (hη : 0 < η) (hηB : ∫ z, |B z * F₀ z / m - F₀ z| ≤ η) :
    (∀ u ∈ Icc (0 : ℝ) t, ∀ x : Pos d, ‖x‖ ≤ W →
      ‖rieszFieldSmooth s (g u) x - rieszFieldSmooth s (f u) x‖ ≤
        unifOmega d s m M R η * Real.exp (unifRate d s L K t R * u)) ∧
    ∀ u ∈ Icc (0 : ℝ) t, ∀ z z', Ψ u z = Φ u z' →
      |F₀ z - F₀ z'| ≤
        L * (Real.exp (K * u) * (u * (unifOmega d s m M R η * Real.exp (unifRate d s L K t R * u)))) := by
  have hs := X5b.lemRange_of hs0 hsd
  have hd : 1 ≤ d := by
    have h1 : (1 : ℝ) < d := by linarith
    exact_mod_cast h1.le
  have hgc : HasCompactSupport (fun z => B z * F₀ z / m) :=
    hF₀c.mono fun z hz => by
      simp only [Function.mem_support] at hz ⊢
      intro h0; apply hz; rw [h0]; simp
  have hg0d : ∀ z, 0 ≤ B z * F₀ z / m := fun z =>
    div_nonneg (mul_nonneg (hB0 z) (hF₀0 z)) hm.le
  obtain ⟨Y, Yi, -, hYic, hYinv, hΦY, -, -, hfrep⟩ := flow_rep hs hb hf hΦ
  obtain ⟨Z, Zi, -, hZic, hZinv, hΨZ, -, -, hgrep, hL1⟩ := cut_transport hs hb hg hΨ
  have hYi : ∀ u ∈ Icc (0 : ℝ) b, ∀ w, Φ u (Yi u w) = w := fun u hu w => by
    rw [hΦY u hu]; exact (hYinv u).2 w
  have hZi : ∀ u ∈ Icc (0 : ℝ) b, ∀ w, Ψ u (Zi u w) = w := fun u hu w => by
    rw [hΨZ u hu]; exact (hZinv u).2 w
  obtain ⟨hJCf, -⟩ := LaneD.LocalKappa.extField_reg (κ := 1) hs hb hf
  obtain ⟨hJCg, -⟩ := LaneD.LocalKappa.extField_reg (κ := 1) hs hb hg
  set δ := ballGap (LaneD.LocalKappa.extField s hb.le g) (LaneD.LocalKappa.extField s hb.le f) W
    with hδdef
  have hδc : Continuous δ := continuous_ballGap hJCg.continuous hJCf.continuous W
  have hδ0 : ∀ u, 0 ≤ δ u := ballGap_nonneg hJCg.continuous hJCf.continuous (hR.trans hW)
  have hle : ∀ u ∈ Icc (0 : ℝ) b, ∀ x : Pos d, ‖x‖ ≤ W →
      ‖rieszFieldSmooth s (g u) x - rieszFieldSmooth s (f u) x‖ ≤ δ u := fun u hu x hx => by
    have h := le_ballGap hJCg.continuous hJCf.continuous u (R := W) (x := x)
      (by rwa [mem_closedBall, dist_zero_right])
    rwa [LaneD.LocalKappa.extField_of_mem s hb.le g hu,
      LaneD.LocalKappa.extField_of_mem s hb.le f hu] at h
  have hint0 : ∀ u, 0 ≤ u → 0 ≤ ∫ v in (0 : ℝ)..u, δ v := fun u hu =>
    intervalIntegral.integral_nonneg hu fun v _ => hδ0 v
  -- eq:cutU in characteristic form
  have hpair : ∀ u ∈ Icc (0 : ℝ) t, ∀ z z', Ψ u z = Φ u z' →
      |F₀ z - F₀ z'| ≤ L * (Real.exp (K * u) * ∫ v in (0 : ℝ)..u, δ v) := by
    intro u hu z z' hzz
    have hub : u ∈ Icc (0 : ℝ) b := ⟨hu.1, hu.2.trans ht.2⟩
    by_cases h0 : F₀ z ≠ 0 ∨ F₀ z' ≠ 0
    · have hz : Zi u (Ψ u z) = z := by
        rw [hΨZ u hub]; exact (hZinv u).1 z
      have hz' : Yi u (Ψ u z) = z' := by
        rw [hzz, hΦY u hub]; exact (hYinv u).1 z'
      have key := cutU_le hΦ hΨ hYi hZi hL hub hδc (fun v hv => hV v ⟨hv.1, hv.2.trans hu.2⟩)
        (Ψ u z) (fun v hv => by
          have hv' : v ∈ Icc (0 : ℝ) b := ⟨hv.1, hv.2.trans hub.2⟩
          refine hle v hv' _ ?_
          rw [hz]
          exact (norm_fst_le _).trans ((hpath u hu v hv z z' hzz h0).trans hW))
      rwa [hz, hz'] at key
    · rw [not_or, not_not, not_not] at h0
      rw [h0.1, h0.2, sub_self, abs_zero]
      exact mul_nonneg L.2 (mul_nonneg (Real.exp_pos _).le (hint0 u hu.1))
  -- one time slice
  have hM0 : 0 ≤ M := (hF₀0 0).trans (hM 0)
  have hmi : 0 ≤ m⁻¹ := inv_nonneg.2 hm.le
  have hM'0 : 0 ≤ m⁻¹ * M + M := add_nonneg (mul_nonneg hmi hM0) hM0
  have hrate0 : 0 ≤ unifRate d s L K t R :=
    mul_nonneg (mul_nonneg (sliceConst_nonneg hsd R) L.2) (Real.exp_pos _).le
  have hstep : ∀ u ∈ Icc (0 : ℝ) t, δ u ≤ unifOmega d s m M R η +
      unifRate d s L K t R * ∫ v in (0 : ℝ)..u, δ v := by
    intro u hu
    have hub : u ∈ Icc (0 : ℝ) b := ⟨hu.1, hu.2.trans ht.2⟩
    have hsuppw : ∀ w, (F₀ (Zi u w) ≠ 0 ∨ F₀ (Yi u w) ≠ 0) → ‖w‖ ≤ R := fun w h => by
      have := hpath u hu u ⟨hu.1, le_rfl⟩ (Zi u w) (Yi u w) (by rw [hZi u hub, hYi u hub]) h
      rwa [hZi u hub] at this
    have hg' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) (fun z => B z * F₀ z / m) 0 b g := hg
    have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) F₀ 0 b f := hf
    have hgcont : Continuous (g u) := (LaneD.SpatialDecay.contDiff_slice hub hg'.smooth).continuous
    have hfcont : Continuous (f u) := (LaneD.SpatialDecay.contDiff_slice hub hf'.smooth).continuous
    have hZiu : Continuous (Zi u) := hZic.comp (continuous_const.prodMk continuous_id)
    have hUcont : Continuous (fun w => F₀ (Zi u w)) := hL.continuous.comp hZiu
    have hgsupp : ∀ w, g u w ≠ 0 → ‖w‖ ≤ R := fun w hw => by
      refine hsuppw w (Or.inl fun h0 => hw ?_)
      rw [hgrep u hub w, h0]; ring
    have hUsupp : ∀ w, F₀ (Zi u w) ≠ 0 → ‖w‖ ≤ R := fun w hw => hsuppw w (Or.inl hw)
    have hfsupp : ∀ w, f u w ≠ 0 → ‖w‖ ≤ R := fun w hw => by
      rw [hfrep u hub w] at hw; exact hsuppw w (Or.inr hw)
    have hcpt : ∀ {h : Phase d → ℝ}, Continuous h → (∀ w, h w ≠ 0 → ‖w‖ ≤ R) → Integrable h :=
      fun {h} hc hs' => hc.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) R) fun w hw => by
          by_contra hne
          exact hw (by rw [mem_closedBall, dist_zero_right]; exact hs' w hne))
    have hg0 : ∀ w, 0 ≤ g u w := fun w => by
      rw [hgrep u hub w]; exact mul_nonneg hmi (mul_nonneg (hB0 _) (hF₀0 _))
    have hf0 : ∀ w, 0 ≤ f u w := fun w => by rw [hfrep u hub w]; exact hF₀0 _
    have hgM : ∀ w, g u w ≤ ((m⁻¹ * M + M).toNNReal : ℝ) := fun w => by
      rw [Real.coe_toNNReal _ hM'0, hgrep u hub w]
      have h1 : B (Zi u w) * F₀ (Zi u w) ≤ M := by
        calc B (Zi u w) * F₀ (Zi u w) ≤ 1 * F₀ (Zi u w) :=
              mul_le_mul_of_nonneg_right (hB1 _) (hF₀0 _)
          _ ≤ M := by rw [one_mul]; exact hM _
      nlinarith [mul_le_mul_of_nonneg_left h1 hmi]
    have hUM : ∀ w, F₀ (Zi u w) ≤ ((m⁻¹ * M + M).toNNReal : ℝ) := fun w => by
      rw [Real.coe_toNNReal _ hM'0]; nlinarith [hM (Zi u w), mul_nonneg hmi hM0]
    have hfM : ∀ w, f u w ≤ ((m⁻¹ * M + M).toNNReal : ℝ) := fun w => by
      rw [Real.coe_toNNReal _ hM'0, hfrep u hub w]; nlinarith [hM (Yi u w), mul_nonneg hmi hM0]
    have hρg := map_fst_le_of_bdd hgM hgsupp
    have hρU := map_fst_le_of_bdd (h := fun w => F₀ (Zi u w)) hUM hUsupp
    have hρf := map_fst_le_of_bdd hfM hfsupp
    have hgU : ∫ w, |g u w - F₀ (Zi u w)| ≤ η := by rw [hL1 u hub]; exact hηB
    set S := L * (Real.exp (K * u) * ∫ v in (0 : ℝ)..u, δ v) with hSdef
    have hS0 : 0 ≤ S := mul_nonneg L.2 (mul_nonneg (Real.exp_pos _).le (hint0 u hu.1))
    have hS : ∀ w, |F₀ (Zi u w) - f u w| ≤ S := fun w => by
      rw [hfrep u hub w]
      exact hpair u hu (Zi u w) (Yi u w) (by rw [hZi u hub, hYi u hub])
    have hsupp : ∀ w, (F₀ (Zi u w) ≠ 0 ∨ f u w ≠ 0) → ‖w‖ ≤ R := fun w h => by
      rw [hfrep u hub w] at h; exact hsuppw w h
    have hSle : S * sliceConst d s R ≤ unifRate d s L K t R * ∫ v in (0 : ℝ)..u, δ v := by
      have hE : Real.exp (K * u) ≤ Real.exp (K * t) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 K.2)
      have hI := hint0 u hu.1
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hI)
        (mul_nonneg (sliceConst_nonneg hsd R) L.2)
      rw [hSdef]
      unfold unifRate
      calc L * (Real.exp (K * u) * ∫ v in (0 : ℝ)..u, δ v) * sliceConst d s R
          = sliceConst d s R * L * (Real.exp (K * u) * ∫ v in (0 : ℝ)..u, δ v) := by ring
        _ ≤ sliceConst d s R * L * (Real.exp (K * t) * ∫ v in (0 : ℝ)..u, δ v) := h2
        _ = sliceConst d s R * L * Real.exp (K * t) * ∫ v in (0 : ℝ)..u, δ v := by ring
    show ballGap _ _ W u ≤ _
    unfold ballGap
    refine csSup_le ((nonempty_closedBall.2 (hR.trans hW)).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [LaneD.LocalKappa.extField_of_mem s hb.le g hub, LaneD.LocalKappa.extField_of_mem s hb.le f hub,
      field_eq_withDensity hs0 hsd hg0d hgc hb hg hΨ hub,
      field_eq_withDensity hs0 hsd hF₀0 hF₀c hb hf hΦ hub]
    have hgap := field_gap_le hd hs0 hsd (g := g u) (U := fun w => F₀ (Zi u w)) (f := f u) hg0
      (fun w => hF₀0 _) hf0 (hcpt hgcont hgsupp) (hcpt hUcont hUsupp) (hcpt hfcont hfsupp)
      hρg hρU hρf hη hgU hS0 hS hsupp x
    refine hgap.trans ?_
    simp only [unifOmega, unifDens]
    linarith [hSle]
  -- Gronwall
  have hG := Holtsmark.gronwall_integral hrate0 hδc.continuousOn hstep
  have hω0 : 0 ≤ unifOmega d s m M R η :=
    mul_nonneg (X5d.massConst_nonneg hsd _) (Real.rpow_nonneg hη.le _)
  refine ⟨fun u hu x hx => (hle u ⟨hu.1, hu.2.trans ht.2⟩ x hx).trans (hG u hu), ?_⟩
  intro u hu z z' hzz
  refine (hpair u hu z z' hzz).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) L.2)
  have hmono : ∀ v ∈ Icc (0 : ℝ) u, δ v ≤
      unifOmega d s m M R η * Real.exp (unifRate d s L K t R * u) := fun v hv =>
    (hG v ⟨hv.1, hv.2.trans hu.2⟩).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hv.2 hrate0)) hω0)
  calc ∫ v in (0 : ℝ)..u, δ v ≤ ∫ v in (0 : ℝ)..u,
        unifOmega d s m M R η * Real.exp (unifRate d s L K t R * u) :=
        intervalIntegral.integral_mono_on hu.1 (hδc.intervalIntegrable 0 u)
          intervalIntegrable_const hmono
    _ = u * (unifOmega d s m M R η * Real.exp (unifRate d s L K t R * u)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

theorem all_compare {d : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {F₀ : Phase d → ℝ} (hF₀0 : ∀ z, 0 ≤ F₀ z) (hF₀c : HasCompactSupport F₀) {L : ℝ≥0}
    (hL : LipschitzWith L F₀) {M : ℝ} (hM : ∀ z, F₀ z ≤ M) {T : ℝ} (hT : 0 < T) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 F₀ 0 T f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 T Φ) {K : ℝ≥0}
    (hV : ∀ u ∈ Icc (0 : ℝ) T,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    {R₀ : ℝ} (hR₀0 : 0 ≤ R₀) (hR₀ : ∀ v ∈ Icc (0 : ℝ) T, ∀ z ∈ tsupport F₀, ‖Φ v z‖ ≤ R₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : Phase d → ℝ, (∀ z, 0 ≤ B z) → (∀ z, B z ≤ 1) → ∀ m : ℝ, 1/2 ≤ m →
    (∫ z, |B z * F₀ z / m - F₀ z| ≤ η) →
    ∀ b : ℝ, 0 < b → b ≤ T → ∀ g : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 (fun z => B z * F₀ z / m) 0 b g → ∀ Ψ, IsSmoothCharFlow s 1 g 0 b Ψ →
      ∀ t ∈ Icc (0 : ℝ) b,
        (∀ z, ‖Ψ t z - Φ t z‖ ≤ δ ∧
             ‖rieszFieldSmooth s (g t) (Ψ t z).1 - rieszFieldSmooth s (f t) (Ψ t z).1‖ ≤ 1) ∧
        ∀ z z', Ψ t z = Φ t z' → |F₀ z - F₀ z'| ≤ δ := by
  let R := R₀ + 1
  let E := Real.exp (K * T) * T
  let D := 1 + E + L * E
  let A := Real.exp (unifRate d s L K T R * T)
  have hE : 0 < E := by unfold E; positivity
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 < A := Real.exp_pos _
  have hM0 := (hF₀0 0).trans (hM 0)
  obtain ⟨η,hη,hsmallη⟩ := omega_small hs0 hsd (R := R) hM0
    (show 0 < min δ (1/2) / (D * A) by positivity)
  refine ⟨η, hη, ?_⟩
  intro B hB0 hB1 m hm2 hηB b hb hbT g hg Ψ hΨ
  have hm : 0 < m := by linarith
  let X := unifOmega d s m M R η * A
  have hX : 0 ≤ X := mul_nonneg
    (mul_nonneg (X5d.massConst_nonneg hsd _) (Real.rpow_nonneg hη.le _)) hA.le
  have hXsmall : D * X ≤ min δ (1/2) := by
    refine le_trans (le_of_eq ?_) ((le_div_iff₀ (by positivity)).mp (hsmallη m hm2))
    unfold X
    ring
  have hEX : E * X ≤ min δ (1/2) :=
    (mul_le_mul_of_nonneg_right (show E ≤ D by unfold D; nlinarith [L.2]) hX).trans hXsmall
  have hLEX : L * (E * X) ≤ δ := by
    rw [← mul_assoc]
    exact ((mul_le_mul_of_nonneg_right (show L * E ≤ D by unfold D; linarith) hX).trans
      hXsmall).trans (min_le_left _ _)
  have hX1 : X ≤ 1 := by
    have h1 : 1 ≤ D := by unfold D; nlinarith [L.2]
    exact ((le_mul_of_one_le_left hX h1).trans hXsmall).trans
      ((min_le_right _ _).trans (by norm_num))
  have hsmall : Real.exp (K * T) * (T * (unifOmega d s m M (R₀ + 1) η *
      Real.exp (unifRate d s L K T (R₀ + 1) * T))) ≤ 1 / 2 := by
    rw [← mul_assoc]
    exact hEX.trans (min_le_right _ _)
  have hs := X5b.lemRange_of hs0 hsd
  have hfb := LaneH.G4b.IsSmoothRieszSol.restrict hf le_rfl hbT
  have hΦb := LaneH.G4b.IsSmoothCharFlow.restrict hΦ le_rfl hbT
  have hω0 : 0 ≤ unifOmega d s m M (R₀ + 1) η :=
    mul_nonneg (X5d.massConst_nonneg hsd _) (Real.rpow_nonneg hη.le _)
  have hsl0 : 0 ≤ sliceConst d s (R₀ + 1) := sliceConst_nonneg hsd _
  have hAb : unifRate d s L K b (R₀ + 1) ≤ unifRate d s L K T (R₀ + 1) := by
    unfold unifRate
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hbT K.2))
      (mul_nonneg hsl0 L.2)
  have hAb0 : 0 ≤ unifRate d s L K b (R₀ + 1) :=
    mul_nonneg (mul_nonneg hsl0 L.2) (Real.exp_pos _).le
  have hsmall_b : Real.exp (K * b) * (b * (unifOmega d s m M (R₀ + 1) η *
      Real.exp (unifRate d s L K b (R₀ + 1) * b))) ≤ 1 / 2 := by
    refine le_trans ?_ hsmall
    refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hbT K.2)) ?_
      (mul_nonneg hb.le (mul_nonneg hω0 (Real.exp_pos _).le)) (Real.exp_pos _).le
    refine mul_le_mul hbT (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hω0)
      (mul_nonneg hω0 (Real.exp_pos _).le) (hb.le.trans hbT)
    exact mul_le_mul hAb hbT hb.le (hAb0.trans hAb)
  have hpath := exit_excl hs0 hsd hF₀0 hF₀c hL hM hB0 hB1 hm hb hfb hg hΦb hΨ
    (fun u hu => hV u ⟨hu.1, hu.2.trans hbT⟩) hR₀0
    (fun v hv z hz => hR₀ v ⟨hv.1, hv.2.trans hbT⟩ z hz) hη hηB hsmall_b

  have hder : ∀ {h : ℝ → Phase d → ℝ} {Θ : ℝ → Phase d → Phase d},
      IsSmoothCharFlowExt s 1 (fun _ _ => 0) h 0 b Θ → ∀ c ∈ Icc (0 : ℝ) b, ∀ z, ∀ u ∈ Icc (0 : ℝ) c,
      HasDerivWithinAt (fun r => Θ r z)
        ((fun u (y : Phase d) => (y.2, rieszFieldSmooth s (h u) y.1)) u (Θ u z)) (Icc 0 c) u := by
    intro h Θ hΘ c hc z u hu
    have hsub : Icc (0 : ℝ) c ⊆ Icc 0 b := Icc_subset_Icc le_rfl hc.2
    have := (hΘ.2 z u (hsub hu)).mono hsub
    simpa only [one_smul, add_zero] using this

  have hVb : ∀ r ∈ Icc (0 : ℝ) b,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f r) z.1)) :=
    fun r hr => hV r ⟨hr.1, hr.2.trans hbT⟩
  have hU (W : ℝ) (hW : R₀ + 1 ≤ W) := unif_le_global hs0 hsd hF₀0 hF₀c hL hM hB0 hB1 hm hb hfb hg hΦb hΨ
    (show b ∈ Icc (0 : ℝ) b from ⟨hb.le, le_rfl⟩) hVb (show 0 ≤ R₀ + 1 by linarith) hW hpath hη hηB
  have homega : ∀ u ∈ Icc (0 : ℝ) b,
      unifOmega d s m M (R₀ + 1) η * Real.exp (unifRate d s L K b (R₀ + 1) * u) ≤ X := by
    intro u hu
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul hAb (hu.2.trans hbT) hu.1 (hAb0.trans hAb))) hω0
  have hfield : ∀ r ∈ Icc (0 : ℝ) b, ∀ z, 
      ‖rieszFieldSmooth s (g r) (Ψ r z).1 - rieszFieldSmooth s (f r) (Ψ r z).1‖ ≤ X :=
    fun r hr z => ((hU (max (R₀ + 1) ‖(Ψ r z).1‖) (le_max_left _ _)).1 r hr _ (le_max_right _ _)).trans (homega r hr)
  intro t ht
  have htT := ht.2.trans hbT
  have he : Real.exp (K * t) * (t * X) ≤ E * X := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT K.2)) htT ht.1 (Real.exp_pos _).le) hX
  constructor
  · intro z
    refine ⟨?_, (hfield t ht z).trans hX1⟩
    have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦb
    have hΨ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) g 0 b Ψ := hΨ
    have key := traj_dist_int (V := fun r (y : Phase d) => (y.2, rieszFieldSmooth s (f r) y.1))
      (W := fun r (y : Phase d) => (y.2, rieszFieldSmooth s (g r) y.1)) (K := K) (T := b)
      (φ := fun r => Φ r z) (ψ := fun r => Ψ r z) (δ := fun _ => X) continuous_const
      hVb (hder hΦ' b ⟨hb.le, le_rfl⟩ z) (hder hΨ' b ⟨hb.le, le_rfl⟩ z)
      (fun r hr => by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
        exact max_le hX (hfield r hr z))
      (by simp only [hΦ'.1, hΨ'.1]) t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at key
    exact ((key.trans he).trans hEX).trans (min_le_left _ _)
  · intro z z' hzz'
    exact ((hU (R₀+1) le_rfl).2 t ht z z' hzz').trans ((mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (homega t ht) ht.1)
        (Real.exp_pos _).le).trans he) L.2).trans hLEX)

#print axioms all_compare
end KineticRiesz.Impl.LaneE.C4
