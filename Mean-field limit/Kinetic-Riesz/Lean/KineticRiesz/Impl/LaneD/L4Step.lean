module

public import KineticRiesz.Impl.LaneD.L4PtK
public import KineticRiesz.Impl.LaneD.L4Member
public import KineticRiesz.Impl.LaneD.L4Field
public import KineticRiesz.Impl.LaneA.LemLocalDer

/-!
# lem:local, node L4 (L4Step): the order-`m` B-inequality at one family member (lane D)

Source: proof of lem:local, l.9672-9748. `l4_step` instantiates `L4PtK.l4_pt_k1` at a regularised family member
(`χ, κ, Φ, fe`, data `f₀`), with flow `Φ`, inverse `Yi`, force `G r = κ • F r`,
`F r = rieszFieldSmooth s (mollPhase χ (fe r))`, mollified density `ρ̃_r = spatialDensity (mollPhase χ (fe r))`,
and `B_ρ r = c_m · wq N m ρ_r` (L4Mol.mol_bounds), `N = d + 2`, `m = k + 2`. The `x`-weight
`ω = A₀ W^{N+d+1} (1 + ‖x‖)^{-N}` comes from the data bound and the weight `1 + ‖z‖ ≤ W (1 + ‖Yi_t z‖)`.
The output is the weighted B-quantity `wq N m ρ_t`. The constants `σ, c₁, c₂, c_m` depend only on `(d, s, k)`, and `C`
on `(T, K, K₂, D, Pb2)`. Field and flow bounds are hypotheses here; the callers (L4Base, L4Ind) discharge them.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneD.L4Step

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4PtK KineticRiesz.Impl.LaneD.L4PtM
  KineticRiesz.Impl.LaneD.L4Member KineticRiesz.Impl.LaneD.L4Field KineticRiesz.Impl.LaneD.L4Mol
  KineticRiesz.Impl.LaneD.L4Setup KineticRiesz.Impl.LaneD.L4JC KineticRiesz.Impl.LaneD.L4Wt
  KineticRiesz.Impl.LaneD.ABound KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneD.FieldConv
  KineticRiesz.Impl.LaneD.FieldPackage KineticRiesz.Impl.LaneD.SpatialDecay
  KineticRiesz.Impl.LaneH.MollKernel KineticRiesz.LaneA.LocalFlow

variable {d : ℕ}

/-- Mollification keeps smoothness and rapid decay. -/
theorem moll_props {χ : Pos d → ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∫ x, χ x = 1)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 1) {f : Phase d → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollPhase χ f) ∧
      ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (mollPhase χ f) z‖ ≤ C := by
  obtain ⟨h1, h2⟩ := mollPhase_decay (χ := fun _ : Unit => χ) (f := fun _ : Unit => f)
    (fun _ => hχ0) (fun _ => hχ1) (fun _ => hsupp) (fun _ => hf)
    (fun k L => (hdec k L).imp fun C hC _ z => hC z)
  exact ⟨h1 () (), fun k L => (h2 k L).imp fun C hC z => hC () () z⟩

/-- Rapid decay of the density of a rapidly decreasing phase function. -/
theorem dens_rapid {f : Phase d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity f) ∧
      ∀ n L : ℕ, ∃ C : ℝ, ∀ y, ‖y‖ ^ L * ‖iteratedFDeriv ℝ n (spatialDensity f) y‖ ≤ C := by
  refine ⟨(bdd_spatialDensity hf hdec).1, fun n L => ?_⟩
  obtain ⟨-, h⟩ := decayAll_spatialDensity (φ := fun _ : Unit => f) (fun _ => hf)
    (fun k L => (hdec k L).imp fun C hC _ z => hC z) L
  obtain ⟨C, hC⟩ := h n
  refine ⟨|C|, fun y => ?_⟩
  have hb := hC () y
  have hw := norm_pow_mul_rpow_neg_le y L
  calc ‖y‖ ^ L * ‖iteratedFDeriv ℝ n (spatialDensity f) y‖
      ≤ ‖y‖ ^ L * (|C| * (1 + ‖y‖) ^ (-(L : ℝ))) :=
        mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
          (by positivity)
    _ = |C| * (‖y‖ ^ L * (1 + ‖y‖) ^ (-(L : ℝ))) := by ring
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hw (abs_nonneg C)
    _ = |C| := mul_one _

theorem norm_iter_smul {F : Pos d → Pos d} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (κ : ℝ) (j : ℕ)
    (y : Pos d) : ‖iteratedFDeriv ℝ j (κ • F) y‖ = |κ| * ‖iteratedFDeriv ℝ j F y‖ := by
  rw [iteratedFDeriv_const_smul_apply (hF.contDiffAt.of_le (le_top_nat j)), norm_smul, Real.norm_eq_abs]

theorem cast_N : (((d + 2 : ℕ) : ℝ)) = (d : ℝ) + 2 := by push_cast; ring

/-- Weighted data bound at a transported point. -/
theorem data_at {f₀ : Phase d → ℝ} {Yi : Phase d → Phase d} {A₀ W : ℝ} (hA₀ : 0 ≤ A₀) (hW : 0 < W) {n : ℕ}
    (hgb : ∀ i, i ≤ n → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
      A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))))
    (hwt : ∀ z, 1 + ‖z‖ ≤ W * (1 + ‖Yi z‖)) (x : Pos d) :
    ∀ i, i ≤ n → ∀ v, ‖iteratedFDeriv ℝ i f₀ (Yi (x, v))‖ ≤
      (A₀ * W ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) * (1 + ‖x‖) ^ (-(((d + 2 : ℕ) : ℝ)))) *
        (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by
  intro i hi v
  have hL : (0 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1) := by positivity
  have h1 := hgb i hi (Yi (x, v))
  have h2 := weight_transfer (a := 1 + ‖((x, v) : Phase d)‖) (b := 1 + ‖Yi (x, v)‖) (by positivity) hW hL
    (hwt (x, v))
  have h3 := one_add_norm_rpow_prod_le (L := ((d + 2 : ℕ) : ℝ)) (D := (d : ℝ) + 1) (by positivity)
    (by positivity) x v
  calc ‖iteratedFDeriv ℝ i f₀ (Yi (x, v))‖
      ≤ A₀ * (W ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
          (1 + ‖((x, v) : Phase d)‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hA₀)
    _ ≤ A₀ * (W ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
          ((1 + ‖x‖) ^ (-(((d + 2 : ℕ) : ℝ))) * (1 + ‖v‖) ^ (-((d : ℝ) + 1)))) := by
        gcongr
    _ = _ := by ring

/-- **L4Step.** The order-`k + 2` B-inequality at one regularised family member, in terms of the weighted
B-quantity `wq N (k+2) ρ_t` (`N = d + 2`). -/
theorem l4_step {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ k : ℕ, 1 ≤ k → ∃ c₁ c₂ cm : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ cm ∧
    ∀ T K K₂ D Pb2 : ℝ, 0 ≤ T → 1 ≤ K → 0 ≤ K₂ → 1 ≤ D → 0 ≤ Pb2 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
    ∀ {f₀ : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) → Integrable f₀ →
      (s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) →
    ∀ {κ : ℝ} {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) →
    ∀ {fe : ℝ → Phase d → ℝ}, (∀ t z, fe t (Φ t z) = f₀ z) →
    ∀ {Yi : ℝ → Phase d → Phase d}, (∀ t, LeftInverse (Yi t) (Φ t) ∧ RightInverse (Yi t) (Φ t)) →
    ∀ {t A₀ W K₁ : ℝ} {bH bZ : ℝ → ℝ}, 0 < t → t ≤ T → 0 ≤ A₀ → 0 < W → 0 ≤ K₁ → K₁ * t ^ 2 ≤ 1 / 2 →
      (∀ i, i ≤ k + 2 → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
        A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      (∀ z, 1 + ‖z‖ ≤ W * (1 + ‖Yi t z‖)) →
      Continuous bH → Continuous bZ → (∀ r, 0 ≤ bH r) → (∀ r, 0 ≤ bZ r) →
      (∀ r ∈ Icc 0 t, ∀ x j, 1 ≤ j → j ≤ k →
        1 + |κ| * ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase χ (fe r))) x‖ ≤ K) →
      (∀ r ∈ Icc 0 t, ∀ x,
        1 + |κ| * ‖iteratedFDeriv ℝ (k + 1) (rieszFieldSmooth s (mollPhase χ (fe r))) x‖ ≤ K + bH r) →
      (∀ r ∈ Icc 0 t, ∀ x, |κ| * ‖iteratedFDeriv ℝ 2 (rieszFieldSmooth s (mollPhase χ (fe r))) x‖ ≤ K₂) →
      (∀ r ∈ Icc 0 t, ∀ x, |κ| * ‖iteratedFDeriv ℝ 1 (rieszFieldSmooth s (mollPhase χ (fe r))) x‖ ≤ K₁) →
      (∀ r ∈ Icc 0 t, ∀ z l, 1 ≤ l → l ≤ k → ‖iteratedFDeriv ℝ l (Φ r ∘ Yi t) z‖ ≤ D ^ l) →
      (∀ r ∈ Icc 0 t, ∀ z, ‖iteratedFDeriv ℝ (k + 1) (Φ r ∘ Yi t) z‖ ≤ D ^ (k + 1) + bZ r) →
      (∀ r ∈ Icc 0 t, ∀ p, ‖iteratedFDeriv ℝ 2 (Φ 0 ∘ Yi r) p‖ ≤ Pb2) →
      wq ((d + 2 : ℕ) : ℝ) (k + 2) (spatialDensity (fe t)) ≤ (d : ℝ) ^ (k + 2) *
        (A₀ * W ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
          (D ^ (k + 2) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
            (c₁ * (1 + bZ 0) + c₂ * (exp (K * T) * (1 + K)) * ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r)) +
          |κ| * C * (exp (K * T) + Pb2 * D + D * exp (K * T)) *
            ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) *
              (cm * wq ((d + 2 : ℕ) : ℝ) (k + 2) (spatialDensity (fe r))))) := by
  obtain ⟨σ, hσ0, hσ1, hk⟩ := l4_pt_k1 (d := d) hs
  obtain ⟨KF, hKF, hfield⟩ := field_le (d := d) hs
  refine ⟨σ, hσ0, hσ1, fun k hk1 => ?_⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hT⟩ := hk k hk1
  set N : ℝ := ((d + 2 : ℕ) : ℝ) with hN
  have hNd : (d : ℝ) < N := by rw [hN, cast_N]; linarith
  set cm : ℝ := 2 ^ N * (d : ℝ) ^ (k + 2) * (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-N)) with hcm
  have hIN : 0 ≤ ∫ y : Pos d, (1 + ‖y‖) ^ (-N) := integral_nonneg fun y => by positivity
  refine ⟨c₁, c₂, cm, hc₁, hc₂, by positivity, fun T K K₂ D Pb2 hT0 hK hK₂ hD hPb => ?_⟩
  obtain ⟨C, hC0, hCm⟩ := hT T K K₂ D Pb2 hT0 (by linarith) hK₂ hD hPb
  refine ⟨C, hC0, fun {χ} hχ hχc hχ0 hχ1 hsupp {f₀} hg hgd hgi hmom {κ Φ} hΦc hΦ {fe} hfe {Yi} hinv
    {t A₀ W K₁ bH bZ} ht0 htT hA₀ hW hK₁ hK₁t hgb hwt hbHc hbZc hbH0 hbZ0 hF1 hFt hF2 hF1s hfl1 hflt
    hPb2 => ?_⟩
  -- member facts
  obtain ⟨Yi', hH, hΦH, hinv', hsm, hΦj, -, hDY, -, hfeq, -⟩ :=
    l4_setup hs hχ hχc hgi hmom κ hΦc hΦ hfe
  have hYY : Yi = Yi' := funext fun r => funext fun z => by
    rw [← (hinv' r).2 z, (hinv r).1, (hinv' r).1]
  subst hYY
  obtain ⟨hfe_all, -, hwq⟩ := l4_member_T hs hχ hχc hg hgd hgi hmom κ hΦc hΦ hfe ht0.le
  have h0 : Φ 0 = id := flow_zero hΦ
  set F : ℝ → Pos d → Pos d := fun r => rieszFieldSmooth s (mollPhase χ (fe r)) with hFdef
  set ρt : ℝ → Pos d → ℝ := fun r => spatialDensity (mollPhase χ (fe r)) with hρdef
  set Q : ℝ → ℝ := fun r => wq N (k + 2) (spatialDensity (fe r)) with hQdef
  have hmo : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollPhase χ (fe r)) ∧
      ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (mollPhase χ (fe r)) z‖ ≤ C :=
    fun r => moll_props hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2
  have hFs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r) := fun r =>
    contDiff_rieszFieldSmooth hs (φ := fun _ : Unit => mollPhase χ (fe r)) (fun _ => (hmo r).1)
      (fun k L => ((hmo r).2 k L).imp fun C hC _ z => hC z) ()
  have hFeq : ∀ r, F r = fun y => -conv (rieszPotential s) (gradient (ρt r)) y := fun r =>
    funext fun y => rieszFieldSmooth_eq_neg_conv s _ y
  have hJH : JC (fun t (p : Phase d) => (p.2, κ • F t p.1)) := ⟨hH.1, hH.2.1⟩
  have hJY : JC Φ := ⟨fun r => (hsm r).1, hΦj⟩
  have hG : ∀ r j y, ‖iteratedFDeriv ℝ j (κ • F r) y‖ = |κ| * ‖iteratedFDeriv ℝ j (F r) y‖ :=
    fun r j y => norm_iter_smul (hFs r) κ j y
  have hHk : ∀ r j p, 1 ≤ j → ‖iteratedFDeriv ℝ j (fun p : Phase d => (p.2, κ • F r p.1)) p‖ ≤
      1 + |κ| * ‖iteratedFDeriv ℝ j (F r) p.1‖ := fun r j p hj =>
    KineticRiesz.Impl.LaneA.kin_iteratedFDeriv_le (hFs r) κ hj p
  -- qualitative bound of the order-(k+2) field on [0, t]
  obtain ⟨hQ3c, hQ3p⟩ := (hwq (d + 2) (k + 3))
  obtain ⟨A3, hA3⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hQ3c
  have hCF : ∀ r ∈ Icc 0 t, ∀ y, ‖iteratedFDeriv ℝ (k + 2) (F r) y‖ ≤
      KF * (2 ^ ((d : ℝ) + 2) * ((d : ℝ) ^ (k + 2 + 1) * |A3|)) := by
    intro r hr y
    refine hfield hχ hχc hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2 (k + 2) |A3| (abs_nonneg _)
      (fun I x => ?_) y
    refine (hQ3p r hr I x).trans ?_
    rw [← cast_N]
    have := hA3 r hr
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_right (((le_abs_self _).trans this).trans (le_abs_self _)) (by positivity)
  -- B_ρ
  obtain ⟨hQc, hQp⟩ := hwq (d + 2) (k + 2)
  have hQ0 : ∀ r ∈ Icc 0 t, 0 ≤ Q r := fun r hr => wq_nonneg (hQp r hr)
  have hmb : ∀ r ∈ Icc 0 t, _ := fun r hr =>
    mol_bounds hχ hχc hχ0 hχ1 hsupp (hfe_all r).1 (hfe_all r).2 (hQ0 r hr) hNd (hQp r hr)
  have hBs : ∀ r ∈ Ioo 0 t, ∀ (J : Fin (k + 2) → Fin d) y,
      |iteratedFDeriv ℝ (k + 2) (ρt r) y (fun j => eb d (J j))| ≤ cm * Q r := by
    intro r hr J y
    refine ((hmb r (Ioo_subset_Icc_self hr)).2.1 J y).trans (le_of_eq ?_)
    rw [hcm]; ring
  have hBl : ∀ r ∈ Ioo 0 t, ∀ J : Fin (k + 2) → Fin d,
      ∫ y, |iteratedFDeriv ℝ (k + 2) (ρt r) y (fun j => eb d (J j))| ≤ cm * Q r := by
    intro r hr J
    refine ((hmb r (Ioo_subset_Icc_self hr)).2.2 J).trans (le_of_eq ?_)
    rw [hcm]; ring
  have hBc : ContinuousOn (fun r => cm * Q r) (Icc 0 t) := hQc.const_smul cm
  have hρs : ∀ r ∈ Ioo 0 t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρt r) := fun r _ =>
    (dens_rapid (hmo r).1 (hmo r).2).1
  have hρd : ∀ r ∈ Ioo 0 t, ∀ n L : ℕ, ∃ C' : ℝ, ∀ y, ‖y‖ ^ L * ‖iteratedFDeriv ℝ n (ρt r) y‖ ≤ C' :=
    fun r _ => (dens_rapid (hmo r).1 (hmo r).2).2
  -- the per-point inequality
  set P : ℝ := A₀ * W ^ (N + ((d : ℝ) + 1)) with hP
  set ω : Pos d → ℝ := fun x => P * (1 + ‖x‖) ^ (-N) with hω
  have hcomp : f₀ ∘ (Φ 0 ∘ Yi t) = fe t := by rw [h0, hfeq t]; rfl
  have hpt : ∀ (I : Fin (k + 2) → Fin d) (x : Pos d),
      (1 + ‖x‖) ^ N * |iteratedFDeriv ℝ (k + 2) (spatialDensity (fe t)) x (fun j => eb d (I j))| ≤
      P * (D ^ (k + 2) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
            (c₁ * (1 + bZ 0) + c₂ * (exp (K * T) * (1 + K)) * ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r)) +
          |κ| * C * (exp (K * T) + Pb2 * D + D * exp (K * T)) *
            ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * (cm * Q r)) := by
    intro I x
    have hdat : ∀ i, i ≤ k + 2 → ∀ v, ‖iteratedFDeriv ℝ i f₀ (Φ 0 (Yi t (x, v)))‖ ≤
        ω x * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := fun i hi v => by
      rw [h0]; exact data_at hA₀ hW hgb hwt x i hi v
    have key := hCm (f₀ := f₀) (H := fun t (p : Phase d) => (p.2, κ • F t p.1)) (Y := Φ) (Yi := Yi)
      (G := fun r => κ • F r) (F := F) (ρ := ρt) (κ := κ) (t := t) (ω := ω x)
      (CF := KF * (2 ^ ((d : ℝ) + 2) * ((d : ℝ) ^ (k + 2 + 1) * |A3|))) (K₁ := K₁) (bH := bH) (bZ := bZ)
      (Bρ := fun r => cm * Q r) x I hg hJH hJY hinv' hsm hDY (fun _ _ => rfl) (fun _ => rfl) hFs hFeq ht0 htT
      hK₁ hK₁t
      (fun r hr y => by
        rw [← norm_iteratedFDeriv_one, hG]; exact hF1s r hr y)
      (by positivity) hbHc hbZc hbH0 hbZ0
      (fun r hr p j hj1 hjk => (hHk r j p hj1).trans (hF1 r hr p.1 j hj1 hjk))
      (fun r hr p => (hHk r (k + 1) p (by omega)).trans (hFt r hr p.1))
      (fun r hr y j hj1 hjk => by rw [hG]; linarith [hF1 r hr y j hj1 hjk])
      (fun r hr y => by rw [hG]; linarith [hFt r hr y])
      (fun r hr y => by rw [hG]; exact hF2 r hr y)
      hfl1 hflt hPb2 hCF hdat hBc hρs hρd hBs hBl
    rw [hcomp, ← iteratedFDeriv_spatialDensity_apply (hfe_all t).1 (hfe_all t).2] at key
    have hx0 : 0 < 1 + ‖x‖ := by positivity
    have hxx : (1 + ‖x‖) ^ N * (1 + ‖x‖) ^ (-N) = 1 := by
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
    calc (1 + ‖x‖) ^ N * |iteratedFDeriv ℝ (k + 2) (spatialDensity (fe t)) x (fun j => eb d (I j))|
        ≤ (1 + ‖x‖) ^ N * (ω x * (D ^ (k + 2) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
            (c₁ * (1 + bZ 0) + c₂ * (exp (K * T) * (1 + K)) * ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r))) +
          |κ| * C * (ω x * (exp (K * T) + Pb2 * D + D * exp (K * T))) *
            ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * (cm * Q r)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = ((1 + ‖x‖) ^ N * (1 + ‖x‖) ^ (-N)) * (P * (D ^ (k + 2) *
            (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
            (c₁ * (1 + bZ 0) + c₂ * (exp (K * T) * (1 + K)) * ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r)) +
          |κ| * C * (exp (K * T) + Pb2 * D + D * exp (K * T)) *
            ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * (cm * Q r))) := by
          simp only [hω]; ring
      _ = _ := by rw [hxx, one_mul]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun I _ => ciSup_le fun x => hpt I x
  rw [sum_const_coord] at hsum
  exact hsum

end KineticRiesz.Impl.LaneD.L4Step
