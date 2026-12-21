module

public import KineticRiesz.Impl.LaneD.L4Close
public import KineticRiesz.Impl.LaneD.L4Gron
public import KineticRiesz.Impl.LaneD.FlowDerivInt

/-!
# lem:local, node L4 (L4Ind): all orders by induction (lane D)

Source: proof of lem:local, l.9812-9816. On a window `[0, T]` where the base bounds hold (`Q_1..Q_3 ≤ M` and the
smallness `|κ| ‖DF_t‖ ≤ K₁` with `K₁ T² ≤ 1/2`), every order `Q_m` is bounded with a constant chosen after `m`.
`ind_step`: if the orders `≤ k + 1` are `≤ C_l` (`k ≥ 2`), then
- the fields of orders `≤ k` are bounded, and the field of order `k + 1` is `≤ c_T Q_{k+2}` (L4Field);
- the flow orders `≤ k` are bounded (FlowDeriv), and the order `k + 1` satisfies `≤ D'(1 + ∫_r^t (K + b_H))` (FlowDerivInt);
- `L4Step.l4_step` gives the linear inequality, which `L4Gron.gronwall_closure` closes (`emark` is affine for `k ≥ 2`).
`l4_ind`: induction on the order.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneD.L4Ind

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4PtM KineticRiesz.Impl.LaneD.L4Step
  KineticRiesz.Impl.LaneD.L4Member KineticRiesz.Impl.LaneD.L4Field KineticRiesz.Impl.LaneD.L4Mol
  KineticRiesz.Impl.LaneD.L4Setup KineticRiesz.Impl.LaneD.L4Wt KineticRiesz.Impl.LaneD.L4Rep
  KineticRiesz.Impl.LaneD.L4Flow KineticRiesz.Impl.LaneD.FlowDeriv KineticRiesz.Impl.LaneD.FlowDerivInt
  KineticRiesz.Impl.LaneD.L4Gron KineticRiesz.Impl.LaneD.L4JC KineticRiesz.Impl.LaneD.L4Base
  KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneH.MollKernel KineticRiesz.LaneA.LocalFlow

variable {d : ℕ}

theorem cast_L : (((2 * d + 3 : ℕ) : ℝ)) = ((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1) := by push_cast; ring

theorem pow_le_pow_succ {j k : ℕ} (hj : j ≤ k) : (d : ℝ) ^ (j + 1) ≤ ((d : ℝ) + 1) ^ (k + 1) :=
  (pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) _).trans
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (by omega))

theorem continuous_clamp {T : ℝ} (hT : 0 ≤ T) {Q : ℝ → ℝ} (hQ : ContinuousOn Q (Icc 0 T)) :
    Continuous (fun r => Q (projIcc 0 T hT r)) :=
  hQ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ => Subtype.mem _

theorem continuous_tail {h : ℝ → ℝ} (hh : Continuous h) (t : ℝ) :
    Continuous (fun r => ∫ u in r..t, h u) := by
  have e : (fun r => ∫ u in r..t, h u) = fun r => -∫ u in t..r, h u :=
    funext fun r => intervalIntegral.integral_symm _ _
  rw [e]
  exact (intervalIntegral.continuous_primitive (fun a b => hh.intervalIntegrable a b) t).neg

theorem weight_mono {t T a : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (ha : 0 ≤ a) :
    (1 + t) * (1 + a * t) ≤ (1 + T) * (1 + a * T) :=
  mul_le_mul (by linarith) (by nlinarith) (by positivity) (by linarith)

/-- **L4Ind step.** Orders `≤ k + 1` bounded (`k ≥ 2`) ⇒ order `k + 2` bounded on `[0, T]`. -/
theorem ind_step {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) (hgi : Integrable f₀)
    (hmom : s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) {T Kκ K₁ : ℝ} (hT : 0 ≤ T) (hKκ : 0 ≤ Kκ)
    (hK₁ : 0 ≤ K₁) (hsm : K₁ * T ^ 2 ≤ 1 / 2) (k : ℕ) (hk : 2 ≤ k) (Cl : ℝ) :
    ∃ Cn : ℝ,
    ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
    ∀ {κ : ℝ} {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) →
    ∀ {fe : ℝ → Phase d → ℝ}, (∀ t z, fe t (Φ t z) = f₀ z) → |κ| ≤ Kκ →
      (∀ t ∈ Icc 0 T, ∀ x, |κ| * ‖iteratedFDeriv ℝ 1 (rieszFieldSmooth s (mollPhase χ (fe t))) x‖ ≤ K₁) →
      (∀ t ∈ Icc 0 T, ∀ j, 1 ≤ j → j ≤ k + 1 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe t)) ≤ Cl) →
      ∀ t ∈ Icc 0 T, wq ((d + 2 : ℕ) : ℝ) (k + 2) (spatialDensity (fe t)) ≤ Cn := by
  obtain ⟨σ, hσ0, hσ1, hstep⟩ := l4_step (d := d) hs
  obtain ⟨c₁, c₂, cm, hc₁, hc₂, hcm, hT1⟩ := hstep k (by omega)
  obtain ⟨KF, hKF, hfield⟩ := field_le (d := d) hs
  set Cl' : ℝ := max Cl 0 with hCl'
  have hCl0 : 0 ≤ Cl' := le_max_right _ _
  set Fb : ℝ := KF * (2 ^ ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ (k + 1) * Cl') with hFb
  have hFb0 : 0 ≤ Fb := by positivity
  set cT : ℝ := KF * (2 ^ ((d : ℝ) + 2) * (d : ℝ) ^ (k + 2)) with hcT
  have hcT0 : 0 ≤ cT := by positivity
  set K : ℝ := 1 + Kκ * Fb with hK
  have hK1 : 1 ≤ K := by have : 0 ≤ Kκ * Fb := by positivity
                         linarith
  obtain ⟨D, hD1, hDb⟩ := flowDeriv_bound (B := Phase d) (S := K * T) (by positivity) k
  obtain ⟨D', hD'0, hDi⟩ := flowDerivInt (B := Phase d) (k + 1) (by omega) (K * T) K T (by positivity)
    (by positivity) hT
  obtain ⟨C, hC0, hCm⟩ := hT1 T K (Kκ * Fb) D (D ^ 2) hT hK1 (by positivity) hD1 (by positivity)
  obtain ⟨A₀, hA₀, hgb0⟩ := weighted_of_decay hgd (k + 2) (2 * d + 3)
  have hgb : ∀ i, i ≤ k + 2 → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
      A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := fun i hi y => by
    rw [← cast_L]; exact hgb0 i hi y
  set Wb : ℝ := (1 + T) * (1 + Kκ * Fb * T) with hWb
  have hWb0 : 0 < Wb := by positivity
  set Iw : ℝ := ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) with hIw
  have hIw0 : 0 ≤ Iw := integral_nonneg fun v => by positivity
  set P : ℝ := A₀ * Wb ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) with hP
  have hP0 : 0 ≤ P := by positivity
  set A : ℝ := (d : ℝ) ^ (k + 2) * (P * (D ^ (k + 2) * Iw)) with hA
  have hA0 : 0 ≤ A := by positivity
  set e : ℝ := c₂ * (exp (K * T) * (1 + K)) with he
  have he0 : 0 ≤ e := by positivity
  set X : ℝ := C * (exp (K * T) + D ^ 2 * D + D * exp (K * T)) with hX
  have hX0 : 0 ≤ X := by positivity
  set C0 : ℝ := A * (c₁ + e * T) + (d : ℝ) ^ (k + 2) * (A₀ * Iw) with hC0d
  set C1 : ℝ := A * (c₁ + e) with hC1d
  set C2 : ℝ := (d : ℝ) ^ (k + 2) * (P * (Kκ * X)) * cm with hC2d
  obtain ⟨Mg, -, hG⟩ := gronwall_closure hσ1 (c := Kκ * cT) (C0 := C0) (C1 := C1) (C2 := C2) (D := D')
    (K := K) (T := T) (by positivity) (by positivity) (by positivity) (by positivity) hD'0 (by linarith) hT
  refine ⟨Mg, fun {χ} hχ hχc hχ0 hχ1 hsupp {κ Φ} hΦc hΦ {fe} hfe hκ hK1t hlow t ht => ?_⟩
  obtain ⟨Yi, hH, hΦH, hinv, hsm', hΦj, -, hDY, -, hfeq, -⟩ :=
    l4_setup hs hχ hχc hgi hmom κ hΦc hΦ hfe
  obtain ⟨hfe_all, -, hwq⟩ := l4_member_T hs hχ hχc hg hgd hgi hmom κ hΦc hΦ hfe hT
  have h0 : Φ 0 = id := flow_zero hΦ
  set F : ℝ → Pos d → Pos d := fun r => rieszFieldSmooth s (mollPhase χ (fe r)) with hFdef
  set Q : ℝ → ℝ := fun r => wq ((d + 2 : ℕ) : ℝ) (k + 2) (spatialDensity (fe r)) with hQdef
  have hQc : ContinuousOn Q (Icc 0 T) := (hwq (d + 2) (k + 2)).1
  have hQ0 : ∀ r ∈ Icc 0 T, 0 ≤ Q r := fun r hr => wq_nonneg ((hwq (d + 2) (k + 2)).2 r hr)
  -- fields
  have hFl : ∀ r ∈ Icc 0 T, ∀ j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j (F r) x‖ ≤ Fb := by
    intro r hr j hj x
    refine (hfield hχ hχc hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2 j Cl' hCl0 (fun I y => ?_) x).trans ?_
    · refine ((hwq (d + 2) (j + 1)).2 r hr I y).trans ?_
      rw [← cast_N]
      exact mul_le_mul_of_nonneg_right ((hlow r hr (j + 1) (by omega) (by omega)).trans (le_max_left _ _))
        (by positivity)
    · have := pow_le_pow_succ (d := d) hj
      calc KF * (2 ^ ((d : ℝ) + 2) * ((d : ℝ) ^ (j + 1) * Cl'))
          = KF * 2 ^ ((d : ℝ) + 2) * Cl' * (d : ℝ) ^ (j + 1) := by ring
        _ ≤ KF * 2 ^ ((d : ℝ) + 2) * Cl' * ((d : ℝ) + 1) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = Fb := by rw [hFb]; ring
  have hFt : ∀ r ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ (k + 1) (F r) x‖ ≤ cT * Q r := by
    intro r hr x
    refine (hfield hχ hχc hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2 (k + 1) (Q r) (hQ0 r hr)
      (fun I y => ?_) x).trans (le_of_eq (by rw [hcT]; ring))
    rw [← cast_N]; exact (hwq (d + 2) (k + 2)).2 r hr I y
  have hFs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r) := fun r =>
    FieldPackage.contDiff_rieszFieldSmooth hs (φ := fun _ : Unit => mollPhase χ (fe r))
      (fun _ => (moll_props hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2).1)
      (fun k L => ((moll_props hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2).2 k L).imp fun C hC _ z => hC z) ()
  have hκF : ∀ r ∈ Icc 0 T, ∀ j, j ≤ k → ∀ x, |κ| * ‖iteratedFDeriv ℝ j (F r) x‖ ≤ Kκ * Fb :=
    fun r hr j hj x => mul_le_mul hκ (hFl r hr j hj x) (norm_nonneg _) hKκ
  -- the clamped excess
  set bH : ℝ → ℝ := fun r => Kκ * cT * Q (projIcc 0 T hT r) with hbH
  have hbHc : Continuous bH := (continuous_clamp hT hQc).const_smul (Kκ * cT)
  have hbH0 : ∀ r, 0 ≤ bH r := fun r => mul_nonneg (by positivity) (hQ0 _ (Subtype.mem _))
  have hbHe : ∀ r ∈ Icc 0 T, bH r = Kκ * cT * Q r := fun r hr => by
    simp only [hbH, projIcc_of_mem hT hr]
  have hκFt : ∀ r ∈ Icc 0 T, ∀ x, |κ| * ‖iteratedFDeriv ℝ (k + 1) (F r) x‖ ≤ bH r := fun r hr x => by
    rw [hbHe r hr, mul_assoc]
    exact mul_le_mul hκ (hFt r hr x) (norm_nonneg _) hKκ
  have hJH : JC (fun t (p : Phase d) => (p.2, κ • F t p.1)) := ⟨hH.1, hH.2.1⟩
  have hJY : JC Φ := ⟨fun r => (hsm' r).1, hΦj⟩
  have hHk : ∀ r j p, 1 ≤ j → ‖iteratedFDeriv ℝ j (fun p : Phase d => (p.2, κ • F r p.1)) p‖ ≤
      1 + |κ| * ‖iteratedFDeriv ℝ j (F r) p.1‖ := fun r j p hj =>
    KineticRiesz.Impl.LaneA.kin_iteratedFDeriv_le (hFs r) κ hj p
  set bZ : ℝ → ℝ → ℝ := fun t r => D' * (1 + |∫ u in r..t, (K + bH u)|) with hbZ
  have hhc : Continuous (fun u => K + bH u) := continuous_const.add hbHc
  have hbZc : ∀ t, Continuous (bZ t) := fun t =>
    continuous_const.mul (continuous_const.add (continuous_tail hhc t).abs)
  have hbZ0 : ∀ t r, 0 ≤ bZ t r := fun t r => mul_nonneg hD'0 (by positivity)
  have hint0 : ∀ t r, r ≤ t → 0 ≤ ∫ u in r..t, (K + bH u) := fun t r hrt =>
    intervalIntegral.integral_nonneg hrt fun u _ => by linarith [hbH0 u]
  refine hG Q bH bZ hQc hQ0 hbHc.continuousOn (fun r _ => hbH0 r) (fun r hr => (hbHe r hr).le)
    (fun t _ => (hbZc t).continuousOn)
    (fun t _ r hr => by simp only [hbZ, abs_of_nonneg (hint0 t r hr.2)]; exact le_rfl) (fun t ht => ?_) t ht
  rcases eq_or_lt_of_le ht.1 with h | htpos
  · -- t = 0: data bound
    rw [← h]
    have hfe0 : fe 0 = f₀ := by rw [hfeq 0, inv_zero h0 fun t => (hinv t).1]; rfl
    have hQd : Q 0 ≤ (d : ℝ) ^ (k + 2) * (A₀ * Iw) := by
      simp only [hQdef, hfe0]; exact wq_le_of_phase hg hgd hA₀ (hgb (k + 2) le_rfl)
    simp only [intervalIntegral.integral_same, add_zero, mul_zero]
    have : 0 ≤ C1 * bZ 0 0 := mul_nonneg (by positivity) (hbZ0 0 0)
    have : 0 ≤ A * (c₁ + e * T) := by positivity
    linarith
  -- t > 0: l4_step at k
  have hwt : ∀ z, 1 + ‖z‖ ≤ Wb * (1 + ‖Yi t z‖) := by
    intro z
    have hJG : JC (fun r => κ • F r) := jc_of_kin hJH (fun _ _ => rfl)
    have h := one_add_norm_le_backward (G := fun r => κ • F r) (JC.continuous hJG) hΦc hΦH
      (fun r => (hinv r).2) ht.1 (a := Kκ * Fb)
      (fun σ' hσ' x => by
        rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
        have := hκF σ' ⟨hσ'.1, hσ'.2.trans ht.2⟩ 0 (by omega) x
        rwa [norm_iteratedFDeriv_zero] at this) z
    rw [h0, id] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact weight_mono ht.1 ht.2 (mul_nonneg hKκ hFb0)
  obtain ⟨hJZ, hvar, -⟩ := l4_flow hJH hJY hinv hsm' hDY t
  have hHb : ∀ r ∈ Icc 0 t, ∀ y j, 1 ≤ j → j ≤ k →
      ‖iteratedFDeriv ℝ j (fun p : Phase d => (p.2, κ • F r p.1)) y‖ ≤ K := fun r hr y j hj1 hjk =>
    (hHk r j y hj1).trans (by linarith [hκF r ⟨hr.1, hr.2.trans ht.2⟩ j hjk y.1])
  have hKt : ∀ t' ∈ Icc 0 t, K * (t' - 0) ≤ K * T := fun t' ht' => by
    rw [sub_zero]; exact mul_le_mul_of_nonneg_left (ht'.2.trans ht.2) (by linarith)
  have h3 := hCm hχ hχc hχ0 hχ1 hsupp hg hgd hgi hmom hΦc hΦ hfe hinv (t := t) (A₀ := A₀) (W := Wb)
    (K₁ := K₁) (bH := bH) (bZ := bZ t) htpos ht.2 hA₀ hWb0 hK₁
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) hK₁).trans hsm)
    hgb hwt hbHc (hbZc t) hbH0 (hbZ0 t)
    (fun r hr x j hj1 hjk => by linarith [hκF r ⟨hr.1, hr.2.trans ht.2⟩ j hjk x])
    (fun r hr x => by linarith [hκFt r ⟨hr.1, hr.2.trans ht.2⟩ x])
    (fun r hr x => hκF r ⟨hr.1, hr.2.trans ht.2⟩ 2 hk x)
    (fun r hr x => hK1t r ⟨hr.1, hr.2.trans ht.2⟩ x)
    (fun r hr z l hl1 hlk => hDb _ _ t 0 K hJH hJZ hvar (by linarith) (hKt t ⟨ht.1, le_rfl⟩) hHb r hr z l hl1 hlk)
    (fun r hr z => (hDi _ _ t 0 (fun u => K + bH u) hJH hJZ hvar ht.1 (by linarith [ht.2])
      (hKt t ⟨ht.1, le_rfl⟩) (fun r' hr' y j hj1 hjk => hHb r' hr' y j hj1 (by omega)) hhc
      (fun r' hr' y => (hHk r' (k + 1) y (by omega)).trans
        (by linarith [hκFt r' ⟨hr'.1, hr'.2.trans ht.2⟩ y.1])) r hr z).trans
      ((mul_le_mul_of_nonneg_left (by linarith [le_abs_self (∫ u in r..t, (K + bH u))]) hD'0).trans
        (le_add_of_nonneg_left (by positivity))))
    (fun r hr p => by
      obtain ⟨hJZr, hvarr, -⟩ := l4_flow hJH hJY hinv hsm' hDY r
      exact hDb _ _ r 0 K hJH hJZr hvarr (by linarith) (hKt r hr)
        (fun r' hr' y j hj1 hjk => hHb r' ⟨hr'.1, hr'.2.trans hr.2⟩ y j hj1 hjk) 0 ⟨le_rfl, hr.1⟩ p 2
        (by norm_num) hk)
  -- rearrangement into gronwall_closure's form
  have hem : ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ t r) = t + ∫ r in (0 : ℝ)..t, (bH r + bZ t r) := by
    have e1 : (fun r => emark k (bH r) (bZ t r)) = fun r => 1 + (bH r + bZ t r) :=
      funext fun r => by simp only [emark, show k ≠ 1 by omega, ite_false, add_zero]; ring
    rw [e1, intervalIntegral.integral_add (f := fun _ => (1 : ℝ)) (g := fun r => bH r + bZ t r)
      intervalIntegrable_const ((hbHc.add (hbZc t)).intervalIntegrable _ _), intervalIntegral.integral_const,
      smul_eq_mul, mul_one, sub_zero]
  have hcmI : ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * (cm * Q r) =
      cm * ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * Q r := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext r; ring
  have hI0 : 0 ≤ ∫ r in (0 : ℝ)..t, (bH r + bZ t r) :=
    intervalIntegral.integral_nonneg ht.1 fun r _ => add_nonneg (hbH0 r) (hbZ0 t r)
  have hG0 : 0 ≤ ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * Q r :=
    intervalIntegral.integral_nonneg ht.1 fun r hr =>
      mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.2 hr.2) _))
        (hQ0 r ⟨hr.1, hr.2.trans ht.2⟩)
  rw [hem, hcmI] at h3
  set b : ℝ := bZ t 0 with hb
  set I : ℝ := ∫ r in (0 : ℝ)..t, (bH r + bZ t r) with hI
  set G : ℝ := ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * Q r with hG'
  have hb0 : 0 ≤ b := hbZ0 t 0
  have hY0 : 0 ≤ exp (K * T) + D ^ 2 * D + D * exp (K * T) := by positivity
  calc Q t ≤ _ := h3
    _ = A * (c₁ + c₁ * b + e * t + e * I) + (d : ℝ) ^ (k + 2) * P * (|κ| * X) * cm * G := by
        rw [hA, hP, he, hX]; ring
    _ ≤ A * (c₁ + c₁ * b + e * T + e * I) + (d : ℝ) ^ (k + 2) * P * (Kκ * X) * cm * G := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          (by linarith [mul_le_mul_of_nonneg_left ht.2 he0]) hA0) ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ hX0) (by positivity)) hcm) hG0
    _ ≤ C0 + C1 * (b + I) + C2 * G := by
        have e2 : C0 + C1 * (b + I) + C2 * G -
            (A * (c₁ + c₁ * b + e * T + e * I) + (d : ℝ) ^ (k + 2) * P * (Kκ * X) * cm * G) =
            A * e * b + A * c₁ * I + (d : ℝ) ^ (k + 2) * (A₀ * Iw) := by
          rw [hC0d, hC1d, hC2d]; ring
        have : 0 ≤ A * e * b + A * c₁ * I + (d : ℝ) ^ (k + 2) * (A₀ * Iw) :=
          add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hA0 he0) hb0) (mul_nonneg (mul_nonneg hA0 hc₁) hI0))
            (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) (mul_nonneg hA₀ hIw0))
        linarith

/-- **L4Ind.** Every order is bounded on the base window, with constants chosen after the order. -/
theorem l4_ind {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) (hgi : Integrable f₀)
    (hmom : s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) {T Kκ M K₁ : ℝ} (hT : 0 ≤ T) (hKκ : 0 ≤ Kκ)
    (hK₁ : 0 ≤ K₁) (hsm : K₁ * T ^ 2 ≤ 1 / 2) :
    ∀ m : ℕ, ∃ C : ℝ,
    ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
    ∀ {κ : ℝ} {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) →
    ∀ {fe : ℝ → Phase d → ℝ}, (∀ t z, fe t (Φ t z) = f₀ z) → |κ| ≤ Kκ →
      (∀ t ∈ Icc 0 T,
        (∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe t)) ≤ M) ∧
        ∀ x, |κ| * ‖iteratedFDeriv ℝ 1 (rieszFieldSmooth s (mollPhase χ (fe t))) x‖ ≤ K₁) →
      ∀ t ∈ Icc 0 T, ∀ j, 1 ≤ j → j ≤ m → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe t)) ≤ C := by
  intro m
  induction m with
  | zero => exact ⟨0, fun {χ} _ _ _ _ _ {κ Φ} _ _ {fe} _ _ _ t _ j hj1 hj0 => absurd hj0 (by omega)⟩
  | succ m ih =>
    obtain ⟨Cl, hCl⟩ := ih
    by_cases hm : m + 1 ≤ 3
    · exact ⟨M, fun {χ} _ _ _ _ _ {κ Φ} _ _ {fe} _ _ hb t ht j hj1 hj => (hb t ht).1 j hj1 (by omega)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨Cn, hCn⟩ := ind_step hs hg hgd hgi hmom hT hKκ hK₁ hsm k (by omega) Cl
      refine ⟨max Cl Cn, fun {χ} hχ hχc hχ0 hχ1 hsupp {κ Φ} hΦc hΦ {fe} hfe hκ hb t ht j hj1 hj => ?_⟩
      rcases Nat.lt_or_ge j (k + 2) with hjk | hjk
      · exact (hCl hχ hχc hχ0 hχ1 hsupp hΦc hΦ hfe hκ hb t ht j hj1 (by omega)).trans (le_max_left _ _)
      · obtain rfl : j = k + 2 := by omega
        exact (hCn hχ hχc hχ0 hχ1 hsupp hΦc hΦ hfe hκ (fun t ht => (hb t ht).2)
          (fun t ht j hj1 hj => hCl hχ hχc hχ0 hχ1 hsupp hΦc hΦ hfe hκ hb t ht j hj1 hj) t ht).trans
          (le_max_right _ _)

end KineticRiesz.Impl.LaneD.L4Ind
