module

public import KineticRiesz.Impl.LaneD.L4Base

/-!
# lem:local, node L4 (L4Close): closing the base bootstrap (lane D)

Source: proof of lem:local, l.9790-9812. `base_core` runs the continuity argument (L4Boot.bootstrap_cont) on
`f(t) = Q_1 + Q_2 + Q_3` over `[0, τ]` from `L4Base.base_step`, given two numerical conditions: the initial
value is below `M`, and the step bound is below `M`.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneD.L4Close

open KineticRiesz.Impl.LaneD.L4Base KineticRiesz.Impl.LaneD.L4Step KineticRiesz.Impl.LaneD.L4Member
  KineticRiesz.Impl.LaneD.L4Field KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.L4Setup
  KineticRiesz.Impl.LaneD.L4Boot KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneH.MollKernel

variable {d : ℕ}

/-- The bootstrap on `[0, τ]` for one member. -/
theorem base_core {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∃ c₁ c₂ cm cF : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ cm ∧ 0 ≤ cF ∧
    (∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
      ∀ {f : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) →
      ∀ M : ℝ, 0 ≤ M → (∀ j, 1 ≤ j → j ≤ 3 → ∀ (I : Fin j → Fin d) x,
        |iteratedFDeriv ℝ j (spatialDensity f) x (fun i => eb d (I i))| ≤
          M * (1 + ‖x‖) ^ (-(((d + 2 : ℕ) : ℝ)))) →
      ∀ j, j ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase χ f)) x‖ ≤ cF * M) ∧
    ∀ S : ℝ, 0 ≤ S → ∃ D : ℝ, 1 ≤ D ∧ ∀ T K K₂ : ℝ, 0 ≤ T → 1 ≤ K → 0 ≤ K₂ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
    ∀ {f₀ : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) → Integrable f₀ →
      (s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) →
    ∀ {κ : ℝ} {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) →
    ∀ {fe : ℝ → Phase d → ℝ}, (∀ t z, fe t (Φ t z) = f₀ z) →
    ∀ {τ A₀ Wb M Kκ : ℝ}, 0 ≤ τ → τ ≤ T → 0 ≤ A₀ → 0 ≤ M → |κ| ≤ Kκ →
      1 + Kκ * (cF * M) ≤ K → Kκ * (cF * M) ≤ K₂ → K * τ ≤ S → Kκ * (cF * M) * τ ^ 2 ≤ 1 / 2 →
      (1 + τ) * (1 + Kκ * (cF * M) * τ) ≤ Wb →
      (∀ i, i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
        A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      ((d : ℝ) + (d : ℝ) ^ 2 + (d : ℝ) ^ 3) * (A₀ * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) < M →
      A₀ * Wb ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
          ((d : ℝ) * D + (d : ℝ) ^ 2 * (2 * D ^ 2) +
            (d : ℝ) ^ 3 * D ^ 3 * (c₁ + c₂ * (exp (K * T) * (1 + K)) * τ)) +
        Kκ * ((d : ℝ) ^ 3 * (A₀ * Wb ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
          (C * (exp (K * T) + D ^ 2 * D + D * exp (K * T)) * (cm * (M * (τ + τ ^ (1 - σ) / (1 - σ))))))) < M →
      ∀ t ∈ Icc 0 τ, ∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe t)) ≤ M := by
  obtain ⟨σ, hσ0, hσ1, c₁, c₂, cm, cF, hc₁, hc₂, hcm, hcF, hlow, hS⟩ := base_step (d := d) hs
  refine ⟨σ, hσ0, hσ1, c₁, c₂, cm, cF, hc₁, hc₂, hcm, hcF, hlow, fun S hS0 => ?_⟩
  obtain ⟨D, hD1, hT⟩ := hS S hS0
  refine ⟨D, hD1, fun T K K₂ hT0 hK hK₂ => ?_⟩
  obtain ⟨C, hC0, hstep⟩ := hT T K K₂ hT0 hK hK₂
  refine ⟨C, hC0, fun {χ} hχ hχc hχ0 hχ1 hsupp {f₀} hg hgd hgi hmom {κ Φ} hΦc hΦ {fe} hfe
    {τ A₀ Wb M Kκ} hτ0 hτT hA₀ hM hκ hKK hKK₂ hKS hsmall hWb hgb hQ0 hclose => ?_⟩
  obtain ⟨Yi, -, -, hinv, -, -, -, -, -, hfeq, -⟩ := l4_setup hs hχ hχc hgi hmom κ hΦc hΦ hfe
  obtain ⟨hfe_all, -, hwq⟩ := l4_member_T hs hχ hχc hg hgd hgi hmom κ hΦc hΦ hfe hτ0
  set Q : ℕ → ℝ → ℝ := fun j r => wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe r)) with hQdef
  have hQnn : ∀ j, ∀ r ∈ Icc 0 τ, 0 ≤ Q j r := fun j r hr => wq_nonneg ((hwq (d + 2) j).2 r hr)
  set f : ℝ → ℝ := fun r => Q 1 r + Q 2 r + Q 3 r with hfdef
  have hfc : ContinuousOn f (Icc 0 τ) :=
    (((hwq (d + 2) 1).1.add (hwq (d + 2) 2).1).add (hwq (d + 2) 3).1)
  have hKκ0 : 0 ≤ Kκ := (abs_nonneg κ).trans hκ
  -- initial value
  have hYi0 : Yi 0 = id := inv_zero (flow_zero hΦ) fun t => (hinv t).1
  have hfe0 : fe 0 = f₀ := by rw [hfeq 0, hYi0]; rfl
  have hQ0m : ∀ m, m ≤ 3 → Q m 0 ≤ (d : ℝ) ^ m * (A₀ * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) :=
    fun m hm => by
      simp only [hQdef, hfe0]
      exact wq_le_of_phase hg hgd hA₀ (hgb m hm)
  have hf0 : f 0 < M := by
    refine lt_of_le_of_lt ?_ hQ0
    have h1 := hQ0m 1 (by norm_num)
    have h2 := hQ0m 2 (by norm_num)
    have h3 := hQ0m 3 le_rfl
    simp only [hfdef]
    rw [pow_one] at h1
    linarith
  have hboot := bootstrap_cont hfc hf0 fun t ht hle => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact hf0
    · have hQle : ∀ r ∈ Icc 0 t, ∀ j, 1 ≤ j → j ≤ 3 → Q j r ≤ M := by
        intro r hr j hj1 hj3
        have hr' : r ∈ Icc 0 τ := ⟨hr.1, hr.2.trans ht.2⟩
        have hf := hle r hr
        have h1 := hQnn 1 r hr'
        have h2 := hQnn 2 r hr'
        have h3 := hQnn 3 r hr'
        simp only [hfdef] at hf
        interval_cases j <;> linarith
      have hst := hstep hχ hχc hχ0 hχ1 hsupp hg hgd hgi hmom hΦc hΦ hfe (t := t) (A₀ := A₀) (Wb := Wb)
        (M := M) (Kκ := Kκ) h (ht.2.trans hτT) hA₀ hM hκ hKK hKK₂
        ((mul_le_mul_of_nonneg_left ht.2 (by linarith)).trans hKS)
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) (by positivity)).trans hsmall)
        ((mul_le_mul (by linarith [ht.2]) (by nlinarith [ht.2, mul_nonneg hKκ0 (mul_nonneg hcF hM)])
          (by positivity) (by linarith)).trans hWb)
        hgb hQle
      refine lt_of_le_of_lt hst (lt_of_le_of_lt ?_ hclose)
      have hJ := sing_mono hσ1 ht.1 ht.2
      have hWb0 : 0 ≤ Wb := le_trans (by positivity) hWb
      gcongr
      exact ht.2
  intro t ht j hj1 hj3
  have hf := hboot t ht
  have h1 := hQnn 1 t ht
  have h2 := hQnn 2 t ht
  have h3 := hQnn 3 t ht
  simp only [hfdef] at hf
  interval_cases j <;> linarith

/-- Output of the base: the low-order field bound from `Q_1..Q_3 ≤ M` at one time. -/
theorem field_out {s cF Kκ M κ : ℝ} {χ : Pos d → ℝ} {f : Phase d → ℝ} (hκ : |κ| ≤ Kκ)
    (hb : ∀ j, j ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase χ f)) x‖ ≤ cF * M)
    (x : Pos d) : |κ| * ‖iteratedFDeriv ℝ 1 (rieszFieldSmooth s (mollPhase χ f)) x‖ ≤ Kκ * (cF * M) :=
  mul_le_mul hκ (hb 1 (by norm_num) x) (norm_nonneg _) ((abs_nonneg κ).trans hκ)

/-- Parameter choice for (R2): pure arithmetic. -/
theorem arith_R2 {Hom Q0 Λc cF T : ℝ} (hHom : 0 ≤ Hom) (hQ0 : 0 ≤ Q0) (hΛ : 0 ≤ Λc) (hcF : 0 ≤ cF) :
    ∃ κ₀ M : ℝ, 0 < κ₀ ∧ 0 ≤ M ∧ Q0 < M ∧ Hom + κ₀ * (Λc * M) < M ∧ κ₀ * (cF * M) ≤ 1 ∧
      κ₀ * (cF * M) * T ^ 2 ≤ 1 / 2 := by
  set M : ℝ := 2 * (Hom + Q0) + 1 with hM
  have hM0 : 0 < M := by positivity
  have h1 : 0 ≤ cF * M := by positivity
  have h2 : 0 ≤ cF * M * T ^ 2 := by positivity
  set den : ℝ := 1 + cF * M + 2 * (cF * M * T ^ 2) + 4 * Λc with hden
  have hden : 0 < den := by positivity
  have hs : ∀ X, X ≤ den → 1 / den * X ≤ 1 := fun X hX => by
    rw [one_div_mul_eq_div]; exact div_le_one_of_le₀ hX hden.le
  have ha := hs (cF * M) (by linarith)
  have hb := hs (2 * (cF * M * T ^ 2)) (by linarith)
  have hc := hs (4 * Λc) (by linarith)
  refine ⟨1 / den, M, by positivity, hM0.le, by linarith, ?_, ha, by linarith⟩
  have : 1 / den * (Λc * M) = M / 4 * (1 / den * (4 * Λc)) := by ring
  rw [this]
  have : M / 4 * (1 / den * (4 * Λc)) ≤ M / 4 := by
    calc M / 4 * (1 / den * (4 * Λc)) ≤ M / 4 * 1 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = M / 4 := mul_one _
  linarith

/-- **Base, regime (R2).** Any window `[0, T]`, small coupling `|κ| ≤ κ₀`. -/
theorem base_R2 {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∀ T A₀ : ℝ, 0 ≤ T → 0 ≤ A₀ → ∃ κ₀ M K₁ : ℝ, 0 < κ₀ ∧ 0 ≤ M ∧ 0 ≤ K₁ ∧ K₁ * T ^ 2 ≤ 1 / 2 ∧
    ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
    ∀ {f₀ : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) → Integrable f₀ →
      (s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) →
      (∀ i, i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
        A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
    ∀ {κ : ℝ} {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) →
    ∀ {fe : ℝ → Phase d → ℝ}, (∀ t z, fe t (Φ t z) = f₀ z) →
      |κ| ≤ κ₀ → ∀ t ∈ Icc 0 T,
        (∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe t)) ≤ M) ∧
        ∀ x, |κ| * ‖iteratedFDeriv ℝ 1 (rieszFieldSmooth s (mollPhase χ (fe t))) x‖ ≤ K₁ := by
  intro T A₀ hT hA₀
  obtain ⟨σ, hσ0, hσ1, c₁, c₂, cm, cF, hc₁, hc₂, hcm, hcF, hlow, hS⟩ := base_core (d := d) hs
  obtain ⟨D, hD1, hT'⟩ := hS (2 * T) (by positivity)
  obtain ⟨C, hC0, hcore⟩ := hT' T 2 1 hT (by norm_num) (by norm_num)
  have hIw0 : 0 ≤ ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := integral_nonneg fun v => by positivity
  have hσ' : 0 < 1 - σ := by linarith
  obtain ⟨κ₀, M, hκ₀, hM0, hQ0, hcl, ha, hb⟩ := arith_R2 (T := T) (cF := cF)
    (Hom := A₀ * ((1 + T) * (1 + T)) ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
      (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) * ((d : ℝ) * D + (d : ℝ) ^ 2 * (2 * D ^ 2) +
        (d : ℝ) ^ 3 * D ^ 3 * (c₁ + c₂ * (exp (2 * T) * (1 + 2)) * T)))
    (Q0 := ((d : ℝ) + (d : ℝ) ^ 2 + (d : ℝ) ^ 3) * (A₀ * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))))
    (Λc := (d : ℝ) ^ 3 * (A₀ * ((1 + T) * (1 + T)) ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
      (C * (exp (2 * T) + D ^ 2 * D + D * exp (2 * T)) * (cm * (T + T ^ (1 - σ) / (1 - σ))))))
    (by positivity) (by positivity) (by positivity) hcF
  refine ⟨κ₀, M, κ₀ * (cF * M), hκ₀, hM0, by positivity, hb,
    fun {χ} hχ hχc hχ0 hχ1 hsupp {f₀} hg hgd hgi hmom hgb {κ Φ} hΦc hΦ {fe} hfe hκ t ht => ?_⟩
  have hW : (1 + T) * (1 + κ₀ * (cF * M) * T) ≤ (1 + T) * (1 + T) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hQ := hcore hχ hχc hχ0 hχ1 hsupp hg hgd hgi hmom hΦc hΦ hfe (τ := T) (A₀ := A₀)
    (Wb := (1 + T) * (1 + T)) (M := M) (Kκ := κ₀) hT le_rfl hA₀ hM0 hκ (by linarith) ha le_rfl hb hW hgb hQ0
    (lt_of_eq_of_lt (by ring) hcl)
  obtain ⟨hfe_all, -, hwq⟩ := KineticRiesz.Impl.LaneD.L4Member.l4_member_T hs hχ hχc hg hgd hgi hmom κ
    hΦc hΦ hfe hT
  refine ⟨hQ t ht, fun x => field_out hκ (hlow hχ hχc hχ0 hχ1 hsupp (hfe_all t).1 (hfe_all t).2 M hM0
    (fun j hj1 hj3 I y => ((hwq (d + 2) j).2 t ht I y).trans
      (mul_le_mul_of_nonneg_right (hQ t ht j hj1 hj3) (by positivity)))) x⟩

/-- Short-window choice for (R1)/(R3): pure arithmetic. -/
theorem arith_tau {σ B a KH e2 M : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hB : 0 ≤ B) (ha : 0 ≤ a) (hKH : 1 ≤ KH)
    (he2 : 0 ≤ e2) (hM : 0 < M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ KH * τ ≤ 1 ∧ a * τ ^ 2 ≤ 1 / 2 ∧ (1 + τ) * (1 + a * τ) ≤ 4 ∧ e2 * τ ≤ 1 ∧
      B * (τ + τ ^ (1 - σ) / (1 - σ)) ≤ M / 4 := by
  have hσ' : 0 < 1 - σ := by linarith
  set p : ℝ := 1 / (1 - σ) with hp
  have hp0 : 0 ≤ p := by positivity
  set Bp : ℝ := B * (1 + p) with hBp
  have hBp0 : 0 ≤ Bp := by positivity
  set ε : ℝ := M / (4 * Bp + 4) with hε
  have hε0 : 0 < ε := by positivity
  set τ : ℝ := min 1 (min (1 / KH) (min (1 / (2 * a + 1)) (min (1 / (e2 + 1)) (ε ^ p)))) with hτ
  have hτ0 : 0 < τ := by
    refine lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) ?_)))
    exact Real.rpow_pos_of_pos hε0 p
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτK : τ ≤ 1 / KH := (min_le_right _ _).trans (min_le_left _ _)
  have hτa : τ ≤ 1 / (2 * a + 1) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hτe : τ ≤ 1 / (e2 + 1) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hτε : τ ≤ ε ^ p :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hKτ : KH * τ ≤ 1 := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < KH)).1 hτK; linarith
  have haτ : τ * (2 * a + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 hτa
  have heτ : τ * (e2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 hτe
  have hsq : τ ^ 2 ≤ τ := by nlinarith
  have haτ1 : a * τ ≤ 1 / 2 := by nlinarith
  refine ⟨τ, hτ0, hτ1, hKτ, by nlinarith [mul_le_mul_of_nonneg_left hsq ha], ?_, by nlinarith, ?_⟩
  · have h1 : a * τ ≤ 1 := by linarith
    nlinarith
  · have hr : τ ^ (1 - σ) ≤ ε := by
      calc τ ^ (1 - σ) ≤ (ε ^ p) ^ (1 - σ) := Real.rpow_le_rpow hτ0.le hτε hσ'.le
        _ = ε := by
          rw [← Real.rpow_mul hε0.le, hp, one_div, inv_mul_cancel₀ hσ'.ne', Real.rpow_one]
    have hτr : τ ≤ τ ^ (1 - σ) := by
      have := Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (show 1 - σ ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have hJ : τ + τ ^ (1 - σ) / (1 - σ) ≤ (1 + p) * ε := by
      have e : τ ^ (1 - σ) / (1 - σ) = p * τ ^ (1 - σ) := by rw [hp]; ring
      rw [e]; nlinarith
    calc B * (τ + τ ^ (1 - σ) / (1 - σ)) ≤ B * ((1 + p) * ε) := mul_le_mul_of_nonneg_left hJ hB
      _ = Bp * ε := by rw [hBp]; ring
      _ ≤ M / 4 := by
        rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

/-- **Base, regimes (R1)/(R3).** Any coupling bound `|κ| ≤ Kc`, short window `[0, τ]`. -/
theorem base_R13 {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∀ Kc A₀ : ℝ, 0 ≤ Kc → 0 ≤ A₀ → ∃ τ M K₁ : ℝ, 0 < τ ∧ 0 ≤ M ∧ 0 ≤ K₁ ∧ K₁ * τ ^ 2 ≤ 1 / 2 ∧
    ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
    ∀ {f₀ : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) → Integrable f₀ →
      (s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) →
      (∀ i, i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
        A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
    ∀ {κ : ℝ} {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) →
    ∀ {fe : ℝ → Phase d → ℝ}, (∀ t z, fe t (Φ t z) = f₀ z) →
      |κ| ≤ Kc → ∀ t ∈ Icc 0 τ,
        (∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe t)) ≤ M) ∧
        ∀ x, |κ| * ‖iteratedFDeriv ℝ 1 (rieszFieldSmooth s (mollPhase χ (fe t))) x‖ ≤ K₁ := by
  intro Kc A₀ hKc hA₀
  obtain ⟨σ, hσ0, hσ1, c₁, c₂, cm, cF, hc₁, hc₂, hcm, hcF, hlow, hS⟩ := base_core (d := d) hs
  obtain ⟨D, hD1, hT'⟩ := hS 1 zero_le_one
  have hIw0 : 0 ≤ ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := integral_nonneg fun v => by positivity
  -- the bootstrap level
  obtain ⟨M, hM0, hQ0, hHom⟩ : ∃ M : ℝ, 0 < M ∧
      ((d : ℝ) + (d : ℝ) ^ 2 + (d : ℝ) ^ 3) * (A₀ * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) < M ∧
      A₀ * 4 ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
        ((d : ℝ) * D + (d : ℝ) ^ 2 * (2 * D ^ 2) + (d : ℝ) ^ 3 * D ^ 3 * (c₁ + 1)) + M / 4 < M := by
    have hH : 0 ≤ A₀ * 4 ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
        ((d : ℝ) * D + (d : ℝ) ^ 2 * (2 * D ^ 2) + (d : ℝ) ^ 3 * D ^ 3 * (c₁ + 1)) := by positivity
    have hQ : 0 ≤ ((d : ℝ) + (d : ℝ) ^ 2 + (d : ℝ) ^ 3) * (A₀ * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) := by positivity
    exact ⟨2 * (A₀ * 4 ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
        ((d : ℝ) * D + (d : ℝ) ^ 2 * (2 * D ^ 2) + (d : ℝ) ^ 3 * D ^ 3 * (c₁ + 1)) + ((d : ℝ) + (d : ℝ) ^ 2 + (d : ℝ) ^ 3) * (A₀ * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)))) + 1, by positivity, by linarith, by linarith⟩
  have hcFM : 0 ≤ Kc * (cF * M) := by positivity
  obtain ⟨C, hC0, hcore⟩ := hT' 1 (1 + Kc * (cF * M)) (Kc * (cF * M)) zero_le_one (by linarith) hcFM
  obtain ⟨τ, hτ0, hτ1, hKτ, haτ, hWτ, heτ, hBτ⟩ := arith_tau (M := M) (a := Kc * (cF * M))
    (KH := 1 + Kc * (cF * M)) (e2 := c₂ * (exp ((1 + Kc * (cF * M)) * 1) * (1 + (1 + Kc * (cF * M)))))
    (B := Kc * ((d : ℝ) ^ 3 * (A₀ * 4 ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
      (C * (exp ((1 + Kc * (cF * M)) * 1) + D ^ 2 * D + D * exp ((1 + Kc * (cF * M)) * 1)) * (cm * M)))))
    hσ0 hσ1 (by positivity) hcFM (by linarith) (by positivity) hM0
  refine ⟨τ, M, Kc * (cF * M), hτ0, hM0.le, hcFM, haτ,
    fun {χ} hχ hχc hχ0 hχ1 hsupp {f₀} hg hgd hgi hmom hgb {κ Φ} hΦc hΦ {fe} hfe hκ t ht => ?_⟩
  have hcl : A₀ * 4 ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
          ((d : ℝ) * D + (d : ℝ) ^ 2 * (2 * D ^ 2) +
            (d : ℝ) ^ 3 * D ^ 3 * (c₁ + c₂ * (exp ((1 + Kc * (cF * M)) * 1) * (1 + (1 + Kc * (cF * M)))) * τ)) +
        Kc * ((d : ℝ) ^ 3 * (A₀ * 4 ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
          (C * (exp ((1 + Kc * (cF * M)) * 1) + D ^ 2 * D + D * exp ((1 + Kc * (cF * M)) * 1)) *
            (cm * (M * (τ + τ ^ (1 - σ) / (1 - σ))))))) < M := by
    have h1 : A₀ * 4 ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
          ((d : ℝ) * D + (d : ℝ) ^ 2 * (2 * D ^ 2) +
            (d : ℝ) ^ 3 * D ^ 3 * (c₁ + c₂ * (exp ((1 + Kc * (cF * M)) * 1) * (1 + (1 + Kc * (cF * M)))) * τ)) ≤
        A₀ * 4 ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
          ((d : ℝ) * D + (d : ℝ) ^ 2 * (2 * D ^ 2) + (d : ℝ) ^ 3 * D ^ 3 * (c₁ + 1)) := by
      gcongr
    have e : Kc * ((d : ℝ) ^ 3 * (A₀ * 4 ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
          (C * (exp ((1 + Kc * (cF * M)) * 1) + D ^ 2 * D + D * exp ((1 + Kc * (cF * M)) * 1)) *
            (cm * (M * (τ + τ ^ (1 - σ) / (1 - σ))))))) =
        Kc * ((d : ℝ) ^ 3 * (A₀ * 4 ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
          (C * (exp ((1 + Kc * (cF * M)) * 1) + D ^ 2 * D + D * exp ((1 + Kc * (cF * M)) * 1)) * (cm * M)))) *
          (τ + τ ^ (1 - σ) / (1 - σ)) := by ring
    rw [e]
    linarith
  have hQ := hcore hχ hχc hχ0 hχ1 hsupp hg hgd hgi hmom hΦc hΦ hfe (τ := τ) (A₀ := A₀) (Wb := 4) (M := M)
    (Kκ := Kc) hτ0.le hτ1 hA₀ hM0.le hκ le_rfl le_rfl hKτ haτ hWτ hgb hQ0 hcl
  obtain ⟨hfe_all, -, hwq⟩ := KineticRiesz.Impl.LaneD.L4Member.l4_member_T hs hχ hχc hg hgd hgi hmom κ
    hΦc hΦ hfe hτ0.le
  refine ⟨hQ t ht, fun x => field_out hκ (hlow hχ hχc hχ0 hχ1 hsupp (hfe_all t).1 (hfe_all t).2 M hM0.le
    (fun j hj1 hj3 I y => ((hwq (d + 2) j).2 t ht I y).trans
      (mul_le_mul_of_nonneg_right (hQ t ht j hj1 hj3) (by positivity)))) x⟩

end KineticRiesz.Impl.LaneD.L4Close
