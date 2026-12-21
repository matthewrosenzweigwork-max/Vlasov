module

public import KineticRiesz.LaneG.PerturbPairsPos
public import KineticRiesz.LaneG.TailsLog
public import KineticRiesz.LaneG.LogBounds

/-!
# lem:perturb provider, piece P3c: the per-orbit package for pairs when `s = 0`

Consumer: `lem_perturb`, pairs part with `s = 0` (through `assemble`, hypothesis `hOrb`).
The planar log orbit `z'' = κ z/|z|²` is rescaled to the unit orbit `Y(u) = z(τu)/r₀` with
`τ = r₀/√κ`, which is a log pair `IsLogPair 1 1 b`. Its two-sided bounds (`logOrbit_bounds`) give the
internal distance `ρ(t) = 2 c r₀ (1+|t/τ+u₀|) √(log(2+|t/τ+u₀|))`, and `barrier_ineq_log` gives the
barrier inequality on the group's own time scale `τ` (per group, PRD-27 G2).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology KineticRiesz.LaneG

/-- Rescaling a log pair to unit coupling and unit pericentre. -/
theorem isLogPair_unit {κ r₀ v₀ b : ℝ} {z z' : ℝ → ℂ} (h : PairAngle.IsLogPair κ r₀ v₀ z z')
    (hv : v₀ = Real.sqrt κ * b) :
    PairAngle.IsLogPair 1 1 b (fun u => ((r₀⁻¹ : ℝ) : ℂ) * z (r₀ / Real.sqrt κ * u))
      (fun u => ((r₀ / Real.sqrt κ / r₀ : ℝ) : ℂ) * z' (r₀ / Real.sqrt κ * u)) := by
  have hκ := h.hκ
  have hr := h.hr
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  set τ := r₀ / Real.sqrt κ with hτ
  have hτ2 : κ * τ ^ 2 = r₀ ^ 2 := by
    rw [hτ, div_pow, hsq]; field_simp
  have h1 : ∀ u : ℝ, HasDerivAt (fun u : ℝ => τ * u) τ u := fun u => by
    simpa using (hasDerivAt_id u).const_mul τ
  have hb : 0 < b := by
    have := h.hv; rw [hv] at this; exact pos_of_mul_pos_right this hsk.le
  refine ⟨one_pos, one_pos, hb, fun u => mul_ne_zero ?_ (h.ne _), fun u => ?_, fun u => ?_, ?_, ?_⟩
  · exact_mod_cast inv_ne_zero hr.ne'
  · have h3 := ((h.dz (τ * u)).scomp u (h1 u)).const_mul ((r₀⁻¹ : ℝ) : ℂ)
    refine h3.congr_deriv ?_
    rw [Complex.real_smul]; push_cast; ring
  · have h3 := ((h.ddz (τ * u)).scomp u (h1 u)).const_mul ((τ / r₀ : ℝ) : ℂ)
    refine h3.congr_deriv ?_
    set n := ‖z (τ * u)‖ with hn
    have hn0 : 0 < n := norm_pos_iff.2 (h.ne _)
    have hnorm : ‖((r₀⁻¹ : ℝ) : ℂ) * z (τ * u)‖ = r₀⁻¹ * n := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    have e1 : ((τ / r₀ : ℝ) : ℂ) * (τ • (((κ * (n ^ 2)⁻¹ : ℝ) : ℂ) * z (τ * u))) =
        ((τ / r₀ * τ * (κ * (n ^ 2)⁻¹) : ℝ) : ℂ) * z (τ * u) := by
      rw [Complex.real_smul]; push_cast; ring
    have e2 : (((1 : ℝ) * (‖((r₀⁻¹ : ℝ) : ℂ) * z (τ * u)‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (((r₀⁻¹ : ℝ) : ℂ) * z (τ * u)) =
        ((1 * ((r₀⁻¹ * n) ^ 2)⁻¹ * r₀⁻¹ : ℝ) : ℂ) * z (τ * u) := by
      rw [hnorm]; push_cast; ring
    rw [e1, e2]
    congr 2
    have : τ / r₀ * τ * (κ * (n ^ 2)⁻¹) = (κ * τ ^ 2) / (r₀ * n ^ 2) := by
      field_simp
    rw [this, hτ2]
    field_simp
  · show ((r₀⁻¹ : ℝ) : ℂ) * z (τ * 0) = ((1 : ℝ) : ℂ)
    rw [mul_zero, h.init, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne']
  · show ((τ / r₀ : ℝ) : ℂ) * z' (τ * 0) = ((b : ℝ) : ℂ) * Complex.I
    rw [mul_zero, h.initv, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    rw [hτ, hv]; field_simp

theorem norm_eq_unit {κ r₀ : ℝ} {z : ℝ → ℂ} (hr : 0 < r₀) (hκ : 0 < κ) (u : ℝ) :
    ‖z u‖ = r₀ * ‖((r₀⁻¹ : ℝ) : ℂ) * z (r₀ / Real.sqrt κ * (u / (r₀ / Real.sqrt κ)))‖ := by
  have hτ : 0 < r₀ / Real.sqrt κ := div_pos hr (Real.sqrt_pos.2 hκ)
  rw [mul_div_cancel₀ u hτ.ne', norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hr), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem pairKappa0_pos {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 0 < N) : 0 < pairKappa 0 lam N := by
  rw [pairKappa_zero_eq]; have : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

theorem tendsto_acc0 {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (20 : ℝ) * stepH 1000 N / Real.sqrt (pairKappa 0 lam N))
      atTop (𝓝 0) := by
  have hl : 0 < Real.sqrt (lam / 2) := Real.sqrt_pos.2 (by positivity)
  have hR : Tendsto (fun N : ℕ => (Real.sqrt (lam / 2))⁻¹ * (N : ℝ) ^ (-979 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_nat_rpow_neg (by norm_num : (-979 : ℝ) < 0)).const_mul
      (Real.sqrt (lam / 2))⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
    (Eventually.of_forall fun N => by unfold stepH; positivity) ?_
  refine eventually_atTop.2 ⟨1, fun N hN => ?_⟩
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hk : Real.sqrt (lam / 2) / N ≤ Real.sqrt (pairKappa 0 lam N) := by
    rw [Real.le_sqrt (by positivity) (pairKappa0_pos hlam (by omega)).le, pairKappa_zero_eq,
      div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ lam / 2)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hN0 (mul_pos hlam hNp).le]
  have hpow : (N : ℝ) ^ (20 : ℝ) * stepH 1000 N * N = (N : ℝ) ^ (-979 : ℝ) := by
    unfold stepH
    rw [← Real.rpow_add hNp, ← Real.rpow_add_one hNp.ne']; norm_num
  calc (N : ℝ) ^ (20 : ℝ) * stepH 1000 N / Real.sqrt (pairKappa 0 lam N)
      ≤ (N : ℝ) ^ (20 : ℝ) * stepH 1000 N / (Real.sqrt (lam / 2) / N) := by
        gcongr
        unfold stepH; positivity
    _ = (Real.sqrt (lam / 2))⁻¹ * ((N : ℝ) ^ (20 : ℝ) * stepH 1000 N * N) := by
        field_simp
    _ = _ := by rw [hpow]


/-- The pericentre distance of the `s = 0` pair. -/
@[expose] def lr0 (lam : ℝ) (N : ℕ) (p : ℝ) : ℝ := Real.exp (-(p ^ 2) / (2 * pairKappa 0 lam N))

/-- The time scale `τ = r₀/√κ` of the `s = 0` pair. -/
@[expose] def ltau (lam : ℝ) (N : ℕ) (p : ℝ) : ℝ := lr0 lam N p / Real.sqrt (pairKappa 0 lam N)

theorem pairTau0_eq (lam : ℝ) (N : ℕ) (p e u₀ : ℝ) :
    pairTau 0 lam N p e u₀ = -(u₀ * ltau lam N p) := by
  simp only [pairTau, pairR0, ite_true, ltau, lr0]
  ring

theorem log_geom {d : ℕ} {lam : ℝ} {N : ℕ} (hlam : 0 < lam) (hN : 0 < N) {k : PairParam d}
    (hk : IsPairParamDomain 0 k) {w : ℝ → Config d 2} (hw : IsPairOrbit 0 lam N k w) :
    ∃ z z' : ℝ → ℂ, PairAngle.IsLogPair (pairKappa 0 lam N) (lr0 lam N k.1)
        (Real.sqrt (pairKappa 0 lam N) * k.2.1) z z' ∧
      (∀ t, ‖(w t 0).1‖ = ‖z (t + k.2.2.2.2 * ltau lam N k.1)‖) ∧
      (∀ t, ‖(w t 0).2‖ = ‖z' (t + k.2.2.2.2 * ltau lam N k.1)‖) := by
  obtain ⟨z, z', hz, hpos, hvel⟩ := orbit_planar_log hlam hN hk hw
  obtain ⟨hA, hB, hAB⟩ := hk.2.2.2
  refine ⟨z, z', hz, fun t => ?_, fun t => ?_⟩
  · rw [hpos t, norm_planeMap hA hB hAB, pairTau0_eq, sub_neg_eq_add]
  · rw [hvel t, norm_planeMap hA hB hAB, pairTau0_eq, sub_neg_eq_add]

theorem log_lower {κ r₀ b b₁ b₂ cL : ℝ} {z z' : ℝ → ℂ}
    (hz : PairAngle.IsLogPair κ r₀ (Real.sqrt κ * b) z z') (hb : b ∈ Icc b₁ b₂)
    (hLB : ∀ b ∈ Icc b₁ b₂, ∀ Y Y' : ℝ → ℂ, PairAngle.IsLogPair 1 1 b Y Y' →
      ∀ u, cL * ((1 + |u|) * Real.sqrt (Real.log (2 + |u|))) ≤ ‖Y u‖) (u : ℝ) :
    cL * r₀ * ((1 + |u / (r₀ / Real.sqrt κ)|) *
      Real.sqrt (Real.log (2 + |u / (r₀ / Real.sqrt κ)|))) ≤ ‖z u‖ := by
  have hY := isLogPair_unit hz rfl
  have h1 := hLB b hb _ _ hY (u / (r₀ / Real.sqrt κ))
  rw [norm_eq_unit hz.hr hz.hκ u]
  have h2 := mul_le_mul_of_nonneg_left h1 hz.hr.le
  linarith

theorem mint0_eq {lam : ℝ} {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    t ^ 2 * Mint 0 lam 2 N (2 * ρ) = 24 * pairKappa 0 lam N * t ^ 2 / ρ ^ 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold Mint
  rw [pairKappa_zero_eq, show 2 * ρ / 2 = ρ by ring, show -((0 : ℝ) + 2) = -2 by norm_num,
    Real.rpow_neg hρ.le, Real.rpow_two]
  push_cast
  field_simp
  ring

theorem log_rho_low {cL r₀ τ u₀ t : ℝ} (hcL : 0 < cL) (hr₀ : 0 < r₀) :
    cL * r₀ * ((1 + |t / τ + u₀|) * Real.sqrt (Real.log 2)) ≤
      cL * r₀ * ((1 + |t / τ + u₀|) * Real.sqrt (Real.log (2 + |t / τ + u₀|))) := by
  have hX := abs_nonneg (t / τ + u₀)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  exact Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))

theorem log_small {cL r₀ τ u₀ U₁ T a A₀ E sk t : ℝ} (hcL : 0 < cL) (hr₀ : 0 < r₀) (hτ : 0 < τ)
    (hT : 0 ≤ T) (hU₁ : 0 ≤ U₁) (hu₀ : |u₀| ≤ U₁) (ht : |t| ≤ T) (ha : 0 ≤ a) (hA₀ : 0 < A₀)
    (hE : 0 < E) (hsk : sk * τ = r₀)
    (hX2 : a * T * (8 * A₀ * E * (1 + U₁)) ≤ cL * Real.sqrt (Real.log 2) * sk) :
    2 * (A₀ * a) * E * t ^ 2 ≤
      2 * (cL * r₀ * ((1 + |t / τ + u₀|) * Real.sqrt (Real.log (2 + |t / τ + u₀|)))) / 8 := by
  set X := |t / τ + u₀| with hXdef
  have hX0 : 0 ≤ X := abs_nonneg _
  have htT : t ^ 2 ≤ T * |t| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg t)
  have htX : |t| ≤ τ * ((1 + U₁) * (1 + X)) := by
    have e : t = τ * (t / τ + u₀) - τ * u₀ := by field_simp; ring
    have h1 : |t| ≤ τ * X + τ * |u₀| := by
      calc |t| = |τ * (t / τ + u₀) - τ * u₀| := by rw [← e]
        _ ≤ |τ * (t / τ + u₀)| + |τ * u₀| := abs_sub _ _
        _ = τ * X + τ * |u₀| := by rw [abs_mul, abs_mul, abs_of_pos hτ]
    have h2 : X + |u₀| ≤ (1 + U₁) * (1 + X) := by nlinarith [abs_nonneg u₀]
    calc |t| ≤ τ * X + τ * |u₀| := h1
      _ = τ * (X + |u₀|) := by ring
      _ ≤ τ * ((1 + U₁) * (1 + X)) := mul_le_mul_of_nonneg_left h2 hτ.le
  have hlow := log_rho_low (τ := τ) (u₀ := u₀) (t := t) hcL hr₀
  rw [← hXdef] at hlow
  calc 2 * (A₀ * a) * E * t ^ 2
      ≤ 2 * (A₀ * a) * E * (T * (τ * ((1 + U₁) * (1 + X)))) := by
        gcongr; exact htT.trans (mul_le_mul_of_nonneg_left htX hT)
    _ = (a * T * (8 * A₀ * E * (1 + U₁))) * (τ * (1 + X)) / 4 := by ring
    _ ≤ (cL * Real.sqrt (Real.log 2) * sk) * (τ * (1 + X)) / 4 := by gcongr
    _ = cL * r₀ * ((1 + X) * Real.sqrt (Real.log 2)) / 4 := by rw [← hsk]; ring
    _ ≤ _ := by linarith

theorem log_disp {z z' : ℝ → ℂ} {r₀ c T Cv : ℝ} (hdz : ∀ u, HasDerivAt z (z' u) u)
    (hz0 : ‖z 0‖ = r₀) (hc : |c| ≤ T) (hv : ∀ t, |t| ≤ T → ‖z' (t + c)‖ ≤ Cv) {t : ℝ}
    (ht : |t| ≤ T) : ‖z (t + c)‖ ≤ r₀ + |Cv| * (2 * T) := by
  have h0S : (0 : ℝ) ∈ Icc (-T + c) (T + c) :=
    ⟨by linarith [le_abs_self c], by linarith [neg_abs_le c]⟩
  have htS : t + c ∈ Icc (-T + c) (T + c) :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hMV := (convex_Icc (-T + c) (T + c)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := z) (f' := z') (C := |Cv|) (fun u _ => (hdz u).hasDerivWithinAt)
    (fun u hu => by
      have hu' : |u - c| ≤ T := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have := hv (u - c) hu'
      rw [sub_add_cancel] at this
      exact this.trans (le_abs_self Cv)) h0S htS
  have h2 : ‖t + c - 0‖ ≤ 2 * T := by
    rw [sub_zero, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith)
  have h1 : ‖z (t + c)‖ ≤ ‖z 0‖ + ‖z (t + c) - z 0‖ := by
    have := norm_add_le (z 0) (z (t + c) - z 0)
    rwa [add_sub_cancel] at this
  calc ‖z (t + c)‖ ≤ ‖z 0‖ + |Cv| * ‖t + c - 0‖ := h1.trans (by linarith)
    _ ≤ r₀ + |Cv| * (2 * T) := by rw [hz0]; gcongr

theorem lr0_le {lam : ℝ} {N : ℕ} (hlam : 0 < lam) (hN : 0 < N) {p₁ p : ℝ} (hp₁ : 0 < p₁)
    (hp : p₁ ≤ p) : lr0 lam N p ≤ Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) := by
  unfold lr0
  apply Real.exp_le_exp.2
  have hκ := pairKappa0_pos hlam hN
  have : p₁ ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hp₁.le hp 2
  rw [div_le_div_iff_of_pos_right (by positivity)]
  linarith

/-- P3c at one `N`: the package for one orbit, from the bounds of `pairs_log_pkg`. -/
theorem pairs_log_pkg_at {d : ℕ} {lam ρP cL Kb A₀ U₁ b₁ b₂ p₁ Cv : ℝ} {N : ℕ} {k : PairParam d}
    {w : ℝ → Config d 2} (hlam : 0 < lam) (hN : 0 < N) (hcL : 0 < cL)
    (hA₀ : 0 < A₀) (hU₁ : 0 ≤ U₁) (hk : IsPairParamDomain 0 k) (hw : IsPairOrbit 0 lam N k w)
    (hb : k.2.1 ∈ Icc b₁ b₂)
    (hLB : ∀ b ∈ Icc b₁ b₂, ∀ Y Y' : ℝ → ℂ, PairAngle.IsLogPair 1 1 b Y Y' →
      ∀ u, cL * ((1 + |u|) * Real.sqrt (Real.log (2 + |u|))) ≤ ‖Y u‖)
    (hu₀ : |k.2.2.2.2| ≤ U₁) (hpk : p₁ ≤ k.1) (hp₁ : 0 < p₁)
    (hbar : ∀ κ r₀ τ u₀ : ℝ, 0 < κ → 0 < r₀ → 0 < τ → κ * τ ^ 2 = r₀ ^ 2 → |u₀| ≤ U₁ →
      ∀ (ρ : ℝ → ℝ), (∀ t, cL * r₀ * ((1 + |t / τ + u₀|) *
          Real.sqrt (Real.log (2 + |t / τ + u₀|))) ≤ ρ t) →
      ∀ t, 24 * κ * t ^ 2 / ρ t ^ 2 ≤ 1 / 4 + Kb * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2)
    (hCv : ∀ t, |t| ≤ (N : ℝ) ^ (-1000 : ℝ) → ‖(w t 0).2‖ ≤ Cv)
    (he1 : Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) /
      (Real.sqrt (pairKappa 0 lam N) * (N : ℝ) ^ (-1000 : ℝ)) ≤ 1 / (U₁ + 1))
    (he2 : (N : ℝ) ^ (20 : ℝ) * stepH 1000 N / Real.sqrt (pairKappa 0 lam N) ≤
      cL * Real.sqrt (Real.log 2) / (8 * A₀ * Real.exp (Kb / 2) * (1 + U₁)))
    (he3 : Real.exp (-(p₁ ^ 2) / (2 * pairKappa 0 lam N)) / (N : ℝ) ^ (-3 : ℝ) +
      (2 * |Cv| + |ρP|) * (stepH 1000 N / sepB 3 N) ≤ 1 / 2) :
    OrbitPkg (m := 2) 0 lam 3 1000 ρP Kb A₀ N w := by
  have hκ := pairKappa0_pos hlam hN
  obtain ⟨z, z', hz, hw0, hv0⟩ := log_geom hlam hN hk hw
  have hτeq : ltau lam N k.1 = lr0 lam N k.1 / Real.sqrt (pairKappa 0 lam N) := rfl
  rw [hτeq] at hw0 hv0
  have hsk : 0 < Real.sqrt (pairKappa 0 lam N) := Real.sqrt_pos.2 hκ
  have hr₀ : 0 < lr0 lam N k.1 := Real.exp_pos _
  have hl2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 (Real.log_pos (by norm_num))
  have hEpos : 0 < Real.exp (Kb / 2) := Real.exp_pos _
  have hT : 0 < stepH 1000 N := stepH_pos hN
  have hB0 : 0 < sepB 3 N := sepB_pos hN
  set κ := pairKappa 0 lam N with hκdef
  set r₀ := lr0 lam N k.1 with hr₀def
  set u₀ := k.2.2.2.2 with hu₀def
  set τ := r₀ / Real.sqrt κ with hτdef
  set T := stepH 1000 N with hTdef
  have hτ : 0 < τ := div_pos hr₀ hsk
  have hκτ : κ * τ ^ 2 = r₀ ^ 2 := by
    rw [hτdef, div_pow, Real.sq_sqrt hκ.le]; field_simp
  have hskτ : Real.sqrt κ * τ = r₀ := by rw [hτdef]; field_simp
  set ρ' : ℝ → ℝ := fun t => cL * r₀ * ((1 + |t / τ + u₀|) *
    Real.sqrt (Real.log (2 + |t / τ + u₀|))) with hρ'def
  have hρ'low : ∀ t, cL * r₀ * Real.sqrt (Real.log 2) ≤ ρ' t := fun t => by
    have h1 := log_rho_low (τ := τ) (u₀ := u₀) (t := t) hcL hr₀
    have hX := abs_nonneg (t / τ + u₀)
    have h2 : Real.sqrt (Real.log 2) ≤ (1 + |t / τ + u₀|) * Real.sqrt (Real.log 2) := by nlinarith
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  have hρ'pos : ∀ t, 0 < ρ' t := fun t => lt_of_lt_of_le (by positivity) (hρ'low t)
  have hdist : ∀ t, ρ' t ≤ ‖(w t 0).1‖ := fun t => by
    rw [hw0]
    have h := log_lower hz hb hLB (t + u₀ * τ)
    rw [← hτdef, show (t + u₀ * τ) / τ = t / τ + u₀ by field_simp] at h
    exact h
  refine ⟨fun t => 2 * ρ' t, τ, hτ, 2 * (cL * r₀ * Real.sqrt (Real.log 2)), by positivity, hw.1,
    fun t _ => by linarith [hρ'low t], fun t _ a b hab => ?_, fun t _ => ?_, fun t ht => ?_,
    fun p hp t ht a => ?_⟩
  · rw [pair_dist_eq hw t a b hab]; linarith [hdist t]
  · rw [mint0_eq hN (hρ'pos t)]
    exact hbar κ r₀ τ u₀ hκ hr₀ hτ hκτ hu₀ ρ' (fun t => le_rfl) t
  · have hta : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
    simp only [accelA, ite_true]
    have hX2 : (N : ℝ) ^ (20 : ℝ) * T * (8 * A₀ * Real.exp (Kb / 2) * (1 + U₁)) ≤
        cL * Real.sqrt (Real.log 2) * Real.sqrt κ := by
      rw [div_le_div_iff₀ hsk (by positivity)] at he2
      linarith
    exact log_small hcL hr₀ hτ hT.le hU₁ hu₀ hta (by positivity) hA₀ hEpos hskτ hX2
  · have hta : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
    have hc : |u₀ * τ| ≤ T := by
      have h1 := pairTau_log_le (H := 1000) hlam hN hp₁ hU₁ hpk hu₀ (e := k.2.1)
      rw [pairTau0_eq, abs_neg, hτeq] at h1
      refine h1.trans ?_
      have hT' : (N : ℝ) ^ (-1000 : ℝ) = T := rfl
      rw [hT'] at he1 ⊢
      calc U₁ * (Real.exp (-(p₁ ^ 2) / (2 * κ)) / (Real.sqrt κ * T)) * T
          ≤ U₁ * (1 / (U₁ + 1)) * T := by gcongr
        _ ≤ T := by
            rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
    have hz0 : ‖z 0‖ = r₀ := by
      rw [hz.init, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
    have hzt := log_disp hz.dz hz0 hc (fun t ht => by rw [← hv0]; exact hCv t ht) hta
    have hr₀le := lr0_le hlam hN hp₁ hpk
    have hX3 : Real.exp (-(p₁ ^ 2) / (2 * κ)) + (2 * |Cv| + |ρP|) * T ≤ sepB 3 N / 2 := by
      have hsB : sepB 3 N = (N : ℝ) ^ (-3 : ℝ) := rfl
      rw [← hsB] at he3
      calc Real.exp (-(p₁ ^ 2) / (2 * κ)) + (2 * |Cv| + |ρP|) * T
          = (Real.exp (-(p₁ ^ 2) / (2 * κ)) / sepB 3 N +
              (2 * |Cv| + |ρP|) * (T / sepB 3 N)) * sepB 3 N := by field_simp
        _ ≤ 1 / 2 * sepB 3 N := mul_le_mul_of_nonneg_right he3 hB0.le
        _ = sepB 3 N / 2 := by ring
    have htp : ‖t • p‖ ≤ T * |ρP| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hta (hp.trans (le_abs_self _)) (norm_nonneg _) hT.le
    calc ‖t • p + (w t a).1‖ ≤ ‖t • p‖ + ‖(w t a).1‖ := norm_add_le _ _
      _ ≤ T * |ρP| + (r₀ + |Cv| * (2 * T)) := by
          rw [pair_norm_eq hw t a, hw0]; exact add_le_add htp hzt
      _ ≤ Real.exp (-(p₁ ^ 2) / (2 * κ)) + (2 * |Cv| + |ρP|) * T := by linarith
      _ ≤ sepB 3 N / 2 := hX3

/-- P3c: every `s = 0` pair orbit with parameter in `K` carries `OrbitPkg`, for all large `N`. -/
theorem pairs_log_pkg {d : ℕ} {lam D ρP : ℝ} (hlam : 0 < lam) (hD : D = 3) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain 0 k) :
    ∃ Kb, 0 ≤ Kb ∧ ∀ A₀ : ℝ, 0 < A₀ → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      ∀ w : ℝ → Config d 2, (∃ k ∈ K, IsPairOrbit 0 lam N k w) →
        OrbitPkg (m := 2) 0 lam D 1000 ρP Kb A₀ N w := by
  subst hD
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ _ => ⟨0, fun N _ w ⟨k, hk, _⟩ => (Set.notMem_empty k hk).elim⟩⟩
  obtain ⟨k₁, hk₁K, hk₁⟩ := hK.exists_isMinOn hne (continuous_fst.continuousOn (s := K))
  obtain ⟨k₂, hk₂K, hk₂⟩ := hK.exists_isMinOn hne
    ((continuous_fst.comp continuous_snd).continuousOn (s := K))
  obtain ⟨b₂, hb₂⟩ := hK.exists_bound_of_continuousOn
    ((continuous_fst.comp continuous_snd).continuousOn (s := K))
  obtain ⟨U₀, hU₀⟩ := hK.exists_bound_of_continuousOn
    ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd))).continuousOn (s := K))
  have hp₁ : 0 < k₁.1 := (hKdom k₁ hk₁K).1
  have hb₁ : 0 < k₂.2.1 := (hKdom k₂ hk₂K).2.2.1 rfl
  have hU₁ : 0 ≤ max U₀ 0 := le_max_right _ _
  have hpK : ∀ k ∈ K, k₁.1 ≤ k.1 := fun k hk => isMinOn_iff.1 hk₁ k hk
  have hbK : ∀ k ∈ K, k.2.1 ∈ Icc k₂.2.1 b₂ := fun k hk =>
    ⟨isMinOn_iff.1 hk₂ k hk, (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb₂ k hk)⟩
  have huK : ∀ k ∈ K, |k.2.2.2.2| ≤ max U₀ 0 := fun k hk =>
    ((by simpa [Real.norm_eq_abs] using hU₀ k hk) : |k.2.2.2.2| ≤ U₀).trans (le_max_left _ _)
  obtain ⟨cL, CL, hcL, hLB⟩ := (logOrbit_bounds hb₁ (b₂ := b₂)).1
  obtain ⟨Kb, hKb, hbar⟩ := barrier_ineq_log hcL hU₁
  refine ⟨Kb, hKb, fun A₀ hA₀ => ?_⟩
  have hEpos : 0 < Real.exp (Kb / 2) := Real.exp_pos _
  have hl2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 (Real.log_pos (by norm_num))
  obtain ⟨Cv, hCv⟩ := (pairOrbit_tails_log hlam (H := 1000) (by norm_num) hK hKdom).1
  have e1 := (tendsto_kappa0_exp (H := 1000) hlam (pow_pos hp₁ 2)).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / (max U₀ 0 + 1) by positivity))
  have e2 := (tendsto_acc0 hlam).eventually (ge_mem_nhds (show 0 < cL * Real.sqrt (Real.log 2) /
    (8 * A₀ * Real.exp (Kb / 2) * (1 + max U₀ 0)) by positivity))
  have h3 : Tendsto (fun N : ℕ => Real.exp (-(k₁.1 ^ 2) / (2 * pairKappa 0 lam N)) /
      (N : ℝ) ^ (-3 : ℝ) + (2 * |Cv| + |ρP|) * (stepH 1000 N / sepB 3 N)) atTop (𝓝 0) := by
    have := (tendsto_kappa0_exp' (H := 3) hlam (pow_pos hp₁ 2)).add
      ((tendsto_stepH_div_sepB (by norm_num : (3 : ℝ) < 1000)).const_mul (2 * |Cv| + |ρP|))
    simpa using this
  have e3 := h3.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (hCv.and (e1.and (e2.and (e3.and (eventually_gt_atTop 0)))))
  refine ⟨N₁, fun N hN w ⟨k, hk, hw⟩ => ?_⟩
  obtain ⟨hCvN, he1, he2, he3, hNpos⟩ := hN₁ N hN
  exact pairs_log_pkg_at hlam hNpos hcL hA₀ hU₁ (hKdom k hk) hw (hbK k hk)
    (fun b hb Y Y' hY u => (hLB b hb Y Y' hY u).1)
    (huK k hk) (hpK k hk) hp₁ hbar (hCvN k hk w hw) he1 he2 he3

end KineticRiesz.Impl.LaneG.Perturb
