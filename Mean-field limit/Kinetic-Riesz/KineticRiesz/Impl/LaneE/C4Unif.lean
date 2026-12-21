module

public import KineticRiesz.Impl.LaneE.C4Cut
public import KineticRiesz.Impl.LaneE.C4CutU
public import KineticRiesz.Impl.LaneE.C4Gap
public import KineticRiesz.Impl.LaneE.C4Slice
public import KineticRiesz.Impl.LaneE.X5b
public import KineticRiesz.Impl.Holtsmark.FlowGronwall

/-!
# th:main approximation chain, C4.1 node H1.d: eq:unif up to the support-exit time (source l.5313-5333)

Reference solution `F` from `F₀`, cut solution `F^B` from `B F₀ / m` (`0 ≤ B ≤ 1`), both smooth on `[0,b]`. With
`δ(u) = sup_{‖x‖ ≤ R} ‖E^B_u x - E_u x‖` (continuous, C4Gap), each time slice gives `δ(u) ≤ ω + A ∫₀ᵘ δ` (C4Slice with the
uniform density bound C4Dens, eq:cuttransport C4Cut, eq:cutU C4CutU), and the integral Gronwall lemma
(Holtsmark.gronwall_integral) yields `δ(u) ≤ ω e^{Au}`, `ω = massConst · η^{1-(s+1)/d}` with `η ≥ ∫|B F₀/m - F₀|` (= 1 - m_B
for invariant `B` and probability `F₀`). Hypothesis `hpath` (backward cut characteristics through the supports stay in the
ball) is the stopping-time condition of the source; it is excluded in H1.e.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Field identification for a smooth solution with nonnegative compactly supported data. -/
theorem field_eq_withDensity {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {f₀ : Phase d → ℝ}
    (hf₀0 : ∀ z, 0 ≤ f₀ z) (hf₀c : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    rieszFieldSmooth s (f t) =
      rieszField s ((volume.withDensity fun z => ENNReal.ofReal (f t z)).map Prod.fst) := by
  have hs := X5b.lemRange_of hs0 hsd
  obtain ⟨R, hR⟩ := X5b.sol_nonneg_and_support hs hf₀0 hf₀c hb hf hΦ
  have e := X5b.rieszField_marginal_eq hs0 hsd hb hf hΦ hR ht
  rw [X5b.pushDensity_eq_withDensity_sol hs hb hf hΦ ht] at e
  exact e.symm

theorem sliceConst_nonneg {s : ℝ} (hsd : s + 1 < d) (R : ℝ) : 0 ≤ sliceConst d s R := by
  have hds : 0 < (d : ℝ) - (s + 1) := by linarith
  unfold sliceConst
  exact add_nonneg (mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (LaneA.ballConst_nonneg d)
    (div_nonneg (Real.rpow_nonneg (by norm_num) _) hds.le))) measureReal_nonneg

/-- Uniform spatial-density constant of eq:unif. -/
noncomputable def unifDens (d : ℕ) (m M R : ℝ) : ℝ≥0 :=
  (m⁻¹ * M + M).toNNReal * (volume (closedBall (0 : Pos d) R)).toNNReal

/-- Size of the omitted force in eq:unif (`η ≥ ∫ |B F₀ / m - F₀|`). -/
noncomputable def unifOmega (d : ℕ) (s m M R η : ℝ) : ℝ :=
  X5d.massConst d s (unifDens d m M R) * η ^ (1 - (s + 1) / d)

/-- Gronwall rate of eq:unif. -/
noncomputable def unifRate (d : ℕ) (s : ℝ) (L K : ℝ≥0) (t R : ℝ) : ℝ :=
  sliceConst d s R * L * Real.exp (K * t)

/-- eq:unif up to the support-exit time (source l.5327-5333). `f` is the reference solution from `F₀`, `g` the solution from
the cut data `B F₀ / m`, both smooth on `[0,b]`. As long as the backward `g`-characteristics through the supports stay in the
ball of radius `R` (`hpath`, excluded in H1.e), the field gap on that ball is `≤ ω e^{A u}` with `ω → 0` as
`∫ |B F₀ / m - F₀| → 0`, and `U_u - F_u` (in characteristic form: `Ψ_u z = Φ_u z'`) is `≤ L e^{Ku} u ω e^{Au}`. -/
theorem unif_le {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {F₀ B : Phase d → ℝ} (hF₀0 : ∀ z, 0 ≤ F₀ z) (hF₀c : HasCompactSupport F₀) {L : ℝ≥0}
    (hL : LipschitzWith L F₀) {M : ℝ} (hM : ∀ z, F₀ z ≤ M) (hB0 : ∀ z, 0 ≤ B z)
    (hB1 : ∀ z, B z ≤ 1) {m : ℝ} (hm : 0 < m) {b : ℝ} (hb : 0 < b) {f g : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 F₀ 0 b f)
    (hg : IsSmoothRieszSol s 1 (fun z => B z * F₀ z / m) 0 b g)
    {Φ Ψ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ) {K : ℝ≥0} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b)
    (hV : ∀ u ∈ Icc (0 : ℝ) t,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    {R : ℝ} (hR : 0 ≤ R)
    (hpath : ∀ u ∈ Icc (0 : ℝ) t, ∀ v ∈ Icc (0 : ℝ) u, ∀ z z', Ψ u z = Φ u z' →
      (F₀ z ≠ 0 ∨ F₀ z' ≠ 0) → ‖Ψ v z‖ ≤ R)
    {η : ℝ} (hη : 0 < η) (hηB : ∫ z, |B z * F₀ z / m - F₀ z| ≤ η) :
    (∀ u ∈ Icc (0 : ℝ) t, ∀ x : Pos d, ‖x‖ ≤ R →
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
  set δ := ballGap (LaneD.LocalKappa.extField s hb.le g) (LaneD.LocalKappa.extField s hb.le f) R
    with hδdef
  have hδc : Continuous δ := continuous_ballGap hJCg.continuous hJCf.continuous R
  have hδ0 : ∀ u, 0 ≤ δ u := ballGap_nonneg hJCg.continuous hJCf.continuous hR
  have hle : ∀ u ∈ Icc (0 : ℝ) b, ∀ x : Pos d, ‖x‖ ≤ R →
      ‖rieszFieldSmooth s (g u) x - rieszFieldSmooth s (f u) x‖ ≤ δ u := fun u hu x hx => by
    have h := le_ballGap hJCg.continuous hJCf.continuous u (R := R) (x := x)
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
          exact (norm_fst_le _).trans (hpath u hu v hv z z' hzz h0))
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
    show ballGap _ _ R u ≤ _
    unfold ballGap
    refine csSup_le ((nonempty_closedBall.2 hR).image _) ?_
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

end KineticRiesz.Impl.LaneE.C4
