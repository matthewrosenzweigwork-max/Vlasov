module

public import KineticRiesz.Impl.LaneD.L4Ind

/-!
# lem:local, node L4 (L4Core): the export conclusions on `[0, T]` from the B-quantity bounds (lane D)

Source: proof of lem:local, l.9812-9820. Suppose every order is bounded on `[0, T]`, `Q_j ≤ C_q m` for `j ≤ m`, uniformly
over the members with `|κ| ≤ K_κ`. Then, uniformly over those members:
- `‖z‖^L ‖D^k fe_t z‖ ≤ C` (flow derivatives via FlowDeriv, weight via L4Wt, transport via ABound);
- `‖D^j rieszFieldSmooth s (mollPhase χ (fe t))‖ ≤ C` (L4Field.field_le).
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneD.L4Core

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4Step KineticRiesz.Impl.LaneD.L4Ind
  KineticRiesz.Impl.LaneD.L4Member KineticRiesz.Impl.LaneD.L4Field KineticRiesz.Impl.LaneD.L4Mol
  KineticRiesz.Impl.LaneD.L4Setup KineticRiesz.Impl.LaneD.L4Wt KineticRiesz.Impl.LaneD.L4Rep
  KineticRiesz.Impl.LaneD.L4Flow KineticRiesz.Impl.LaneD.FlowDeriv KineticRiesz.Impl.LaneD.ABound
  KineticRiesz.Impl.LaneD.L4JC KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneH.MollKernel
  KineticRiesz.LaneA.LocalFlow

variable {d : ℕ}

/-- Low fields of one member from the B-quantity bounds (orders `≤ k`). -/
theorem fields_of_Q {s : ℝ} {KF : ℝ} (hKF : 0 ≤ KF)
    (hfield : ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
      ∀ {f : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) →
      ∀ (k : ℕ) (A : ℝ), 0 ≤ A →
      (∀ (I : Fin (k + 1) → Fin d) x, |iteratedFDeriv ℝ (k + 1) (spatialDensity f) x (fun j => eb d (I j))| ≤
        A * (1 + ‖x‖) ^ (-((d : ℝ) + 2))) →
      ∀ x, ‖iteratedFDeriv ℝ k (rieszFieldSmooth s (mollPhase χ f)) x‖ ≤
        KF * (2 ^ ((d : ℝ) + 2) * ((d : ℝ) ^ (k + 1) * A)))
    {χ : Pos d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∫ x, χ x = 1) (hsupp : tsupport χ ⊆ Metric.closedBall 0 1)
    {f : Phase d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) {k : ℕ} {Cb : ℝ}
    (hQ : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ (I : Fin j → Fin d) x,
      |iteratedFDeriv ℝ j (spatialDensity f) x (fun i => eb d (I i))| ≤ Cb * (1 + ‖x‖) ^ (-(((d + 2 : ℕ) : ℝ))))
    (hCb : 0 ≤ Cb) :
    ∀ j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase χ f)) x‖ ≤
      KF * (2 ^ ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ (k + 1) * Cb) := by
  intro j hj x
  refine (hfield hχ hχc hχ0 hχ1 hsupp hf hdec j Cb hCb (fun I y => ?_) x).trans ?_
  · rw [← cast_N]; exact hQ (j + 1) (by omega) (by omega) I y
  · have := pow_le_pow_succ (d := d) hj
    calc KF * (2 ^ ((d : ℝ) + 2) * ((d : ℝ) ^ (j + 1) * Cb))
        = KF * 2 ^ ((d : ℝ) + 2) * Cb * (d : ℝ) ^ (j + 1) := by ring
      _ ≤ KF * 2 ^ ((d : ℝ) + 2) * Cb * ((d : ℝ) + 1) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-- **L4Core.** Export conclusions on `[0, T]` from per-order bounds `C_q`. -/
theorem core_member {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) (hgi : Integrable f₀)
    (hmom : s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) {T Kκ : ℝ} (hT : 0 ≤ T) (hKκ : 0 ≤ Kκ)
    (Cq : ℕ → ℝ) :
    (∀ k L : ℕ, ∃ C : ℝ,
      ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
        (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
      ∀ {κ : ℝ} {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
        (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
          ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) →
      ∀ {fe : ℝ → Phase d → ℝ}, (∀ t z, fe t (Φ t z) = f₀ z) → |κ| ≤ Kκ →
        (∀ m, ∀ t ∈ Icc 0 T, ∀ j, 1 ≤ j → j ≤ m → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe t)) ≤ Cq m) →
        ∀ t ∈ Icc 0 T, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe t) z‖ ≤ C) ∧
    (∀ j : ℕ, ∃ C : ℝ,
      ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
        (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
      ∀ {κ : ℝ} {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
        (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
          ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) →
      ∀ {fe : ℝ → Phase d → ℝ}, (∀ t z, fe t (Φ t z) = f₀ z) → |κ| ≤ Kκ →
        (∀ m, ∀ t ∈ Icc 0 T, ∀ j, 1 ≤ j → j ≤ m → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe t)) ≤ Cq m) →
        ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase χ (fe t))) x‖ ≤ C) := by
  obtain ⟨KF, hKF, hfield⟩ := field_le (d := d) hs
  refine ⟨fun k L => ?_, fun j => ?_⟩
  · set Cb : ℝ := max (Cq (k + 1)) 0 with hCb
    have hCb0 : 0 ≤ Cb := le_max_right _ _
    set Fk : ℝ := KF * (2 ^ ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ (k + 1) * Cb) with hFk
    have hFk0 : 0 ≤ Fk := by positivity
    set K : ℝ := 1 + Kκ * Fk with hK
    obtain ⟨D, hD1, hDb⟩ := flowDeriv_bound (B := Phase d) (S := K * T) (by positivity) k
    obtain ⟨AL, hAL, hgb⟩ := weighted_of_decay hgd k L
    set Wb : ℝ := (1 + T) * (1 + Kκ * Fk * T) with hWb
    have hWb0 : 0 < Wb := by positivity
    refine ⟨k.factorial * (AL * Wb ^ (L : ℝ)) * D ^ k,
      fun {χ} hχ hχc hχ0 hχ1 hsupp {κ Φ} hΦc hΦ {fe} hfe hκ hQ t ht z => ?_⟩
    obtain ⟨Yi, hH, hΦH, hinv, hsm', hΦj, -, hDY, -, hfeq, -⟩ :=
      l4_setup hs hχ hχc hgi hmom κ hΦc hΦ hfe
    obtain ⟨hfe_all, -, hwq⟩ := l4_member_T hs hχ hχc hg hgd hgi hmom κ hΦc hΦ hfe hT
    have h0 : Φ 0 = id := flow_zero hΦ
    set F : ℝ → Pos d → Pos d := fun r => rieszFieldSmooth s (mollPhase χ (fe r)) with hFdef
    have hFl : ∀ r ∈ Icc 0 T, ∀ j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j (F r) x‖ ≤ Fk := fun r hr =>
      fields_of_Q hKF hfield hχ hχc hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2
        (fun j hj1 hjk I y => ((hwq (d + 2) j).2 r hr I y).trans
          (mul_le_mul_of_nonneg_right ((hQ (k + 1) r hr j hj1 hjk).trans (le_max_left _ _)) (by positivity)))
        hCb0
    have hFs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r) := fun r =>
      FieldPackage.contDiff_rieszFieldSmooth hs (φ := fun _ : Unit => mollPhase χ (fe r))
        (fun _ => (moll_props hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2).1)
        (fun k L => ((moll_props hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2).2 k L).imp fun C hC _ z => hC z) ()
    have hκF : ∀ r ∈ Icc 0 T, ∀ j, j ≤ k → ∀ x, |κ| * ‖iteratedFDeriv ℝ j (F r) x‖ ≤ Kκ * Fk :=
      fun r hr j hj x => mul_le_mul hκ (hFl r hr j hj x) (norm_nonneg _) hKκ
    have hJH : JC (fun t (p : Phase d) => (p.2, κ • F t p.1)) := ⟨hH.1, hH.2.1⟩
    have hJY : JC Φ := ⟨fun r => (hsm' r).1, hΦj⟩
    have hwt : ∀ z, 1 + ‖z‖ ≤ Wb * (1 + ‖Yi t z‖) := by
      intro z
      have hJG : JC (fun r => κ • F r) := jc_of_kin hJH (fun _ _ => rfl)
      have h := one_add_norm_le_backward (G := fun r => κ • F r) (JC.continuous hJG) hΦc hΦH
        (fun r => (hinv r).2) ht.1 (a := Kκ * Fk)
        (fun σ' hσ' x => by
          rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
          have := hκF σ' ⟨hσ'.1, hσ'.2.trans ht.2⟩ 0 (by omega) x
          rwa [norm_iteratedFDeriv_zero] at this) z
      rw [h0, id] at h
      exact h.trans (mul_le_mul_of_nonneg_right (weight_mono ht.1 ht.2 (mul_nonneg hKκ hFk0)) (by positivity))
    obtain ⟨hJZ, hvar, -⟩ := l4_flow hJH hJY hinv hsm' hDY t
    have hDl : ∀ l, 1 ≤ l → l ≤ k → ∀ z, ‖iteratedFDeriv ℝ l (Yi t) z‖ ≤ D ^ l := fun l hl1 hlk z => by
      have := hDb _ _ t 0 K hJH hJZ hvar (by positivity)
        (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left ht.2 (by positivity))
        (fun r hr y j hj1 hjk => (KineticRiesz.Impl.LaneA.kin_iteratedFDeriv_le (hFs r) κ hj1 y).trans
          (by linarith [hκF r ⟨hr.1, hr.2.trans ht.2⟩ j hjk y.1])) 0 ⟨le_rfl, ht.1⟩ z l hl1 hlk
      rwa [h0] at this
    have htr := norm_iteratedFDeriv_transport_le hg (hsm' t).2 hAL hWb0 (Nat.cast_nonneg L)
      (fun i hi y => hgb i hi y) hDl hwt z
    rw [hfeq t]
    calc ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f₀ ∘ Yi t) z‖
        ≤ ‖z‖ ^ L * (k.factorial * (AL * Wb ^ (L : ℝ) * (1 + ‖z‖) ^ (-(L : ℝ))) * D ^ k) :=
          mul_le_mul_of_nonneg_left htr (by positivity)
      _ = k.factorial * (AL * Wb ^ (L : ℝ)) * D ^ k * (‖z‖ ^ L * (1 + ‖z‖) ^ (-(L : ℝ))) := by ring
      _ ≤ k.factorial * (AL * Wb ^ (L : ℝ)) * D ^ k * 1 :=
          mul_le_mul_of_nonneg_left (norm_pow_mul_rpow_neg_le z L) (by positivity)
      _ = _ := mul_one _
  · refine ⟨KF * (2 ^ ((d : ℝ) + 2) * ((d : ℝ) ^ (j + 1) * max (Cq (j + 1)) 0)),
      fun {χ} hχ hχc hχ0 hχ1 hsupp {κ Φ} hΦc hΦ {fe} hfe hκ hQ t ht x => ?_⟩
    obtain ⟨hfe_all, -, hwq⟩ := l4_member_T hs hχ hχc hg hgd hgi hmom κ hΦc hΦ hfe hT
    refine hfield hχ hχc hχ0 hχ1 hsupp (hfe_all t).1 (hfe_all t).2 j _ (le_max_right _ _)
      (fun I y => ?_) x
    rw [← cast_N]
    exact ((hwq (d + 2) (j + 1)).2 t ht I y).trans (mul_le_mul_of_nonneg_right
      ((hQ (j + 1) t ht (j + 1) (by omega) le_rfl).trans (le_max_left _ _)) (by positivity))

end KineticRiesz.Impl.LaneD.L4Core
