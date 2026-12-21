module

public import KineticRiesz.Impl.LaneD.L4Step
public import KineticRiesz.Impl.LaneD.L4Boot

/-!
# lem:local, node L4 (L4Base): the base bootstrap at orders 1-3 (lane D)

Source: proof of lem:local, l.9790-9812 (base step, short time or small coupling). Let `Q_m(t) = wq N m ρ_t`, with
`N = d + 2` and `ρ_t` the density of `fe t`. `base_step`: if `Q_1, Q_2, Q_3 ≤ M` on `[0, t]`, then
- the fields of orders `0..2` are `≤ c_F M` (L4Field);
- the flow derivatives of orders `≤ 2` are `≤ D^l` (FlowDeriv, with `K t ≤ S`), and the weight is `≤ W_b` (L4Wt);
- `Q_1(t), Q_2(t)` follow from transport (L4Field.wq_comp_le), and `Q_3(t)` from `L4Step.l4_step` at `k = 1` with zero
  excesses.
Result: `Q_1 + Q_2 + Q_3 ≤ Hom + |κ|·Λ·M·(t + t^{1-σ}/(1-σ))`.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneD.L4Base

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4PtM KineticRiesz.Impl.LaneD.L4Step
  KineticRiesz.Impl.LaneD.L4Member KineticRiesz.Impl.LaneD.L4Field KineticRiesz.Impl.LaneD.L4Mol
  KineticRiesz.Impl.LaneD.L4Setup KineticRiesz.Impl.LaneD.L4Wt KineticRiesz.Impl.LaneD.L4Rep
  KineticRiesz.Impl.LaneD.L4Flow KineticRiesz.Impl.LaneD.FlowDeriv KineticRiesz.Impl.LaneD.BIneq
  KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneH.MollKernel KineticRiesz.LaneA.LocalFlow

variable {d : ℕ}

/-- `∫_0^t (1 + (t - r)^{-σ}) dr = t + t^{1-σ}/(1-σ)`. -/
theorem sing_int {σ : ℝ} (hσ1 : σ < 1) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) = t + t ^ (1 - σ) / (1 - σ) := by
  have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ => 1 + u ^ (-σ)) (a := 0) (b := t) t
  simp only [sub_self, sub_zero] at h
  rw [h, intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)), intervalIntegral.integral_const,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), smul_eq_mul, mul_one, sub_zero]
  ring_nf

theorem sing_bound {σ : ℝ} (hσ1 : σ < 1) {t M : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t))
    (hfM : ∀ r ∈ Icc 0 t, f r ≤ M) :
    ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * f r ≤ M * (t + t ^ (1 - σ) / (1 - σ)) := by
  have h1 := intervalIntegrable_kernel_mul hσ1 hf ht
  have h2 := intervalIntegrable_kernel_mul hσ1 (continuousOn_const (c := M)) ht
  refine (intervalIntegral.integral_mono_on ht h1 h2 fun r hr =>
    mul_le_mul_of_nonneg_left (hfM r hr)
      (add_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.2 hr.2) _))).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const, sing_int hσ1 t, mul_comm]

theorem sing_mono {σ : ℝ} (hσ1 : σ < 1) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    t + t ^ (1 - σ) / (1 - σ) ≤ T + T ^ (1 - σ) / (1 - σ) := by
  have h1 : t ^ (1 - σ) ≤ T ^ (1 - σ) := Real.rpow_le_rpow ht htT (by linarith)
  have h2 : 0 < 1 - σ := by linarith
  have := div_le_div_of_nonneg_right h1 h2.le
  linarith

theorem pow_le_cube {j : ℕ} (hj : j ≤ 2) : (d : ℝ) ^ (j + 1) ≤ ((d : ℝ) + 1) ^ 3 := by
  calc (d : ℝ) ^ (j + 1) ≤ ((d : ℝ) + 1) ^ (j + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) _
    _ ≤ ((d : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (by omega)

/-- Low-order fields (orders `0..2`) from the B-quantities of orders `1..3`, with one constant `c_F`. -/
theorem field_low {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ cF : ℝ, 0 ≤ cF ∧ ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
      ∀ {f : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) →
      ∀ M : ℝ, 0 ≤ M → (∀ j, 1 ≤ j → j ≤ 3 → ∀ (I : Fin j → Fin d) x,
        |iteratedFDeriv ℝ j (spatialDensity f) x (fun i => eb d (I i))| ≤
          M * (1 + ‖x‖) ^ (-(((d + 2 : ℕ) : ℝ)))) →
      ∀ j, j ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase χ f)) x‖ ≤ cF * M := by
  obtain ⟨KF, hKF, hfield⟩ := field_le (d := d) hs
  refine ⟨KF * (2 ^ ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 3), by positivity,
    fun {χ} hχ hχc hχ0 hχ1 hsupp {f} hf hdec M hM hQ j hj x => ?_⟩
  refine (hfield hχ hχc hχ0 hχ1 hsupp hf hdec j M hM (fun I y => ?_) x).trans ?_
  · rw [← cast_N]; exact hQ (j + 1) (by omega) (by omega) I y
  · have := pow_le_cube (d := d) hj
    calc KF * (2 ^ ((d : ℝ) + 2) * ((d : ℝ) ^ (j + 1) * M))
        = KF * 2 ^ ((d : ℝ) + 2) * M * (d : ℝ) ^ (j + 1) := by ring
      _ ≤ KF * 2 ^ ((d : ℝ) + 2) * M * ((d : ℝ) + 1) ^ 3 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-- **L4Base step.** Under `Q_1, Q_2, Q_3 ≤ M` on `[0, t]`, the sum `Q_1 + Q_2 + Q_3` at time `t` is bounded by a
homogeneous term (data, flow and weight constants) plus `|κ|`-small times `M`. -/
theorem base_step {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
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
    ∀ {t A₀ Wb M Kκ : ℝ}, 0 < t → t ≤ T → 0 ≤ A₀ → 0 ≤ M → |κ| ≤ Kκ →
      1 + Kκ * (cF * M) ≤ K → Kκ * (cF * M) ≤ K₂ → K * t ≤ S → Kκ * (cF * M) * t ^ 2 ≤ 1 / 2 →
      (1 + t) * (1 + Kκ * (cF * M) * t) ≤ Wb →
      (∀ i, i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
        A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      (∀ r ∈ Icc 0 t, ∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe r)) ≤ M) →
      wq ((d + 2 : ℕ) : ℝ) 1 (spatialDensity (fe t)) + wq ((d + 2 : ℕ) : ℝ) 2 (spatialDensity (fe t)) +
        wq ((d + 2 : ℕ) : ℝ) 3 (spatialDensity (fe t)) ≤
      A₀ * Wb ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
          ((d : ℝ) * D + (d : ℝ) ^ 2 * (2 * D ^ 2) +
            (d : ℝ) ^ 3 * D ^ 3 * (c₁ + c₂ * (exp (K * T) * (1 + K)) * t)) +
        Kκ * ((d : ℝ) ^ 3 * (A₀ * Wb ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
          (C * (exp (K * T) + D ^ 2 * D + D * exp (K * T)) * (cm * (M * (t + t ^ (1 - σ) / (1 - σ))))))) := by
  obtain ⟨σ, hσ0, hσ1, hk⟩ := l4_step (d := d) hs
  obtain ⟨cF, hcF0, hlow⟩ := field_low (d := d) hs
  obtain ⟨c₁, c₂, cm, hc₁, hc₂, hcm, hT1⟩ := hk 1 le_rfl
  refine ⟨σ, hσ0, hσ1, c₁, c₂, cm, cF, hc₁, hc₂, hcm, hcF0, hlow, fun S hS => ?_⟩
  obtain ⟨D, hD1, hDb⟩ := flowDeriv_bound (B := Phase d) hS 2
  refine ⟨D, hD1, fun T K K₂ hT0 hK hK₂ => ?_⟩
  obtain ⟨C, hC0, hCm⟩ := hT1 T K K₂ D (D ^ 2) hT0 hK hK₂ hD1 (by positivity)
  refine ⟨C, hC0, fun {χ} hχ hχc hχ0 hχ1 hsupp {f₀} hg hgd hgi hmom {κ Φ} hΦc hΦ {fe} hfe
    {t A₀ Wb M Kκ} ht0 htT hA₀ hM hκ hKK hKK₂ hKS hsmall hWb hgb hQ => ?_⟩
  obtain ⟨Yi, hH, hΦH, hinv, hsm, hΦj, -, hDY, -, hfeq, -⟩ :=
    l4_setup hs hχ hχc hgi hmom κ hΦc hΦ hfe
  obtain ⟨hfe_all, -, hwq⟩ := l4_member_T hs hχ hχc hg hgd hgi hmom κ hΦc hΦ hfe ht0.le
  have h0 : Φ 0 = id := flow_zero hΦ
  set F : ℝ → Pos d → Pos d := fun r => rieszFieldSmooth s (mollPhase χ (fe r)) with hFdef
  have hKκ0 : 0 ≤ Kκ := (abs_nonneg κ).trans hκ
  set a : ℝ := Kκ * (cF * M) with ha
  have ha0 : 0 ≤ a := by positivity
  -- field bounds of orders 0..2
  have hFb : ∀ r ∈ Icc 0 t, ∀ j, j ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ j (F r) x‖ ≤ cF * M := fun r hr =>
    hlow hχ hχc hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2 M hM fun j hj1 hj3 I y =>
      ((hwq (d + 2) j).2 r hr I y).trans
        (mul_le_mul_of_nonneg_right (hQ r hr j hj1 hj3) (by positivity))
  have hκF : ∀ r ∈ Icc 0 t, ∀ j, j ≤ 2 → ∀ x, |κ| * ‖iteratedFDeriv ℝ j (F r) x‖ ≤ a := fun r hr j hj x =>
    mul_le_mul hκ (hFb r hr j hj x) (norm_nonneg _) hKκ0
  have hFs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r) := fun r =>
    FieldPackage.contDiff_rieszFieldSmooth hs (φ := fun _ : Unit => mollPhase χ (fe r))
      (fun _ => (moll_props hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2).1)
      (fun k L => ((moll_props hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2).2 k L).imp fun C hC _ z => hC z) ()
  have hJH : JC (fun t (p : Phase d) => (p.2, κ • F t p.1)) := ⟨hH.1, hH.2.1⟩
  have hJY : JC Φ := ⟨fun r => (hsm r).1, hΦj⟩
  have hHb : ∀ r ∈ Icc 0 t, ∀ p j, 1 ≤ j → j ≤ 2 →
      ‖iteratedFDeriv ℝ j (fun p : Phase d => (p.2, κ • F r p.1)) p‖ ≤ K := fun r hr p j hj1 hj2 =>
    (KineticRiesz.Impl.LaneA.kin_iteratedFDeriv_le (hFs r) κ hj1 p).trans (by linarith [hκF r hr j hj2 p.1])
  -- flow derivative bounds (orders ≤ 2) for every terminal time t' ∈ [0, t]
  have hfl : ∀ t' ∈ Icc 0 t, ∀ u ∈ Icc 0 t', ∀ z l, 1 ≤ l → l ≤ 2 →
      ‖iteratedFDeriv ℝ l (Φ u ∘ Yi t') z‖ ≤ D ^ l := by
    intro t' ht' u hu z l hl1 hl2
    obtain ⟨hJZ, hvar, -⟩ := l4_flow hJH hJY hinv hsm hDY t'
    refine hDb _ _ t' 0 K hJH hJZ hvar (by linarith) ?_ (fun r hr y j hj1 hj2 => hHb r ⟨hr.1, hr.2.trans ht'.2⟩ y j hj1 hj2)
      u hu z l hl1 hl2
    rw [sub_zero]; exact (mul_le_mul_of_nonneg_left ht'.2 (by linarith)).trans hKS
  -- weight
  have hJG : JC (fun r => κ • F r) := jc_of_kin hJH (fun _ _ => rfl)
  have hwt : ∀ z, 1 + ‖z‖ ≤ Wb * (1 + ‖Yi t z‖) := by
    intro z
    have h := one_add_norm_le_backward (G := fun r => κ • F r) (JC.continuous hJG) hΦc hΦH
      (fun r => (hinv r).2) ht0.le (a := a)
      (fun σ' hσ' x => by
        rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
        have := hκF σ' hσ' 0 (by norm_num) x
        rwa [norm_iteratedFDeriv_zero] at this) z
    rw [h0, id] at h
    exact h.trans (mul_le_mul_of_nonneg_right hWb (by positivity))
  have hWb0 : 0 < Wb := lt_of_lt_of_le (by positivity) hWb
  -- orders 1 and 2 by transport
  have hYt : ∀ l, 1 ≤ l → l ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ l (Yi t) z‖ ≤ D ^ l := fun l hl1 hl2 z => by
    have := hfl t ⟨ht0.le, le_rfl⟩ 0 ⟨le_rfl, ht0.le⟩ z l hl1 hl2
    rwa [h0] at this
  have hfet : fe t = f₀ ∘ Yi t := hfeq t
  have hQm : ∀ m, 1 ≤ m → m ≤ 2 → wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (fe t)) ≤
      (d : ℝ) ^ m * ((m.factorial * (A₀ * Wb ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) * D ^ m) *
        ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) := by
    intro m hm1 hm2
    rw [hfet]
    refine wq_comp_le hg (hsm t).2 (by rw [← hfet]; exact (hfe_all t).2) hA₀ (by linarith) hWb0
      (fun i hi y => hgb i (by omega) y) (fun l hl1 hl2 z => hYt l hl1 (by omega) z) hwt
  -- order 3 by l4_step at k = 1
  have h3 := hCm hχ hχc hχ0 hχ1 hsupp hg hgd hgi hmom hΦc hΦ hfe hinv (t := t) (A₀ := A₀) (W := Wb)
    (K₁ := a) (bH := fun _ => 0) (bZ := fun _ => 0) ht0 htT hA₀ hWb0 ha0
    hsmall
    (fun i hi y => hgb i (by omega) y) hwt continuous_const continuous_const (fun _ => le_rfl) (fun _ => le_rfl)
    (fun r hr x j hj1 hj2 => by linarith [hκF r hr j (by omega) x])
    (fun r hr x => by linarith [hκF r hr 2 le_rfl x])
    (fun r hr x => (hκF r hr 2 le_rfl x).trans hKK₂)
    (fun r hr x => hκF r hr 1 (by norm_num) x)
    (fun r hr z l hl1 hl2 => hfl t ⟨ht0.le, le_rfl⟩ r hr z l hl1 (by omega))
    (fun r hr z => by have := hfl t ⟨ht0.le, le_rfl⟩ r hr z 2 (by norm_num) le_rfl; simpa using this)
    (fun r hr p => hfl r hr 0 ⟨le_rfl, hr.1⟩ p 2 (by norm_num) le_rfl)
  have hem : (∫ r in (0 : ℝ)..t, emark 1 ((fun _ : ℝ => (0 : ℝ)) r) ((fun _ : ℝ => (0 : ℝ)) r)) = t := by
    simp [emark]
  rw [hem] at h3
  have hsing := sing_bound hσ1 ht0.le ((hwq (d + 2) 3).1.const_smul cm)
    (f := fun r => cm * wq ((d + 2 : ℕ) : ℝ) 3 (spatialDensity (fe r))) (M := cm * M)
    (fun r hr => mul_le_mul_of_nonneg_left (hQ r hr 3 (by norm_num) le_rfl) hcm)
  have hQ1 := hQm 1 le_rfl (by norm_num)
  have hQ2 := hQm 2 (by norm_num) le_rfl
  simp only [Nat.factorial, Nat.cast_one, Nat.succ_eq_add_one, zero_add, mul_one,
    pow_one, one_mul] at hQ1 hQ2
  set P : ℝ := A₀ * Wb ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) with hP
  set Iw : ℝ := ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) with hIw
  set J : ℝ := t + t ^ (1 - σ) / (1 - σ) with hJ
  set Λ : ℝ := C * (exp (K * T) + D ^ 2 * D + D * exp (K * T)) with hΛ
  have hP0 : 0 ≤ P := by positivity
  have hΛ0 : 0 ≤ Λ := by positivity
  have hX : |κ| * Λ * (∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) *
      (cm * wq ((d + 2 : ℕ) : ℝ) 3 (spatialDensity (fe r)))) ≤ Kκ * (Λ * (cm * (M * J))) := by
    calc |κ| * Λ * (∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) *
          (cm * wq ((d + 2 : ℕ) : ℝ) 3 (spatialDensity (fe r))))
        ≤ |κ| * Λ * (cm * M * J) := mul_le_mul_of_nonneg_left hsing (by positivity)
      _ ≤ Kκ * Λ * (cm * M * J) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ hΛ0) (by positivity)
      _ = _ := by ring
  have h3' : wq ((d + 2 : ℕ) : ℝ) 3 (spatialDensity (fe t)) ≤
      (d : ℝ) ^ 3 * (P * (D ^ 3 * Iw * (c₁ * (1 + 0) + c₂ * (exp (K * T) * (1 + K)) * t)) +
        Kκ * (Λ * (cm * (M * J))) * P) := by
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := mul_le_mul_of_nonneg_right hX hP0
    have e : P * (|κ| * C * (exp (K * T) + D ^ 2 * D + D * exp (K * T)) *
        ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * (cm * wq ((d + 2 : ℕ) : ℝ) 3 (spatialDensity (fe r)))) =
        |κ| * Λ * (∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) *
          (cm * wq ((d + 2 : ℕ) : ℝ) 3 (spatialDensity (fe r)))) * P := by rw [hΛ]; ring
    have e2 : P * (D ^ (1 + 2) * Iw * (c₁ * (1 + 0) + c₂ * (exp (K * T) * (1 + K)) * t) +
        |κ| * C * (exp (K * T) + D ^ 2 * D + D * exp (K * T)) *
          ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * (cm * wq ((d + 2 : ℕ) : ℝ) 3 (spatialDensity (fe r)))) =
        P * (D ^ 3 * Iw * (c₁ * (1 + 0) + c₂ * (exp (K * T) * (1 + K)) * t)) +
        P * (|κ| * C * (exp (K * T) + D ^ 2 * D + D * exp (K * T)) *
          ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * (cm * wq ((d + 2 : ℕ) : ℝ) 3 (spatialDensity (fe r)))) := by
      ring
    rw [e2, e]
    linarith
  calc _ ≤ (d : ℝ) * (P * D * Iw) + (d : ℝ) ^ 2 * (2 * P * D ^ 2 * Iw) +
        (d : ℝ) ^ 3 * (P * (D ^ 3 * Iw * (c₁ * (1 + 0) + c₂ * (exp (K * T) * (1 + K)) * t)) +
          Kκ * (Λ * (cm * (M * J))) * P) := by
        refine add_le_add (add_le_add ?_ ?_) h3'
        · convert hQ1 using 2
        · convert hQ2 using 2
    _ = _ := by rw [hΛ]; ring

end KineticRiesz.Impl.LaneD.L4Base
