module

public import KineticRiesz.Impl.LaneH.RemStab.PtExt
public import KineticRiesz.Impl.LaneD.L4Step
public import KineticRiesz.Impl.LaneA.LocalUniqFlow

/-! # Lane H checked helper: rem:stability node RS4, part c1 (`l4_step` with an external field)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: D (fork of D's files), C (rem:stability).
Source: rem:stability l.9844-9858 (the higher-order convolution argument with an added external field), on top of the
proof of lem:local l.9672-9748.
`l4_step_ext` is lane D's `L4Step.l4_step` (staged, sha256 ec86bdc9…) for the PERTURBED kinetic field
`H r p = (p.2, κ • F[fe r] p.1 + X r p.1)`, `F[g] = rieszFieldSmooth s g`, with no mollification. Differences:
* the member set-up (`l4_setup`, `l4_member_T`) is replaced by A's `flow_smooth` applied to the field above, which is an
  `IsSmoothBddField` because `F[fe r]` and `X r` are `JC` with global derivative bounds (callers clamp time to the
  existence interval); the flow `Φ` is identified with A's flow by A's uniqueness clause;
* `wq` continuity and the pointwise weighted bound come from D's generic `L4Dens.wq_transport`
  (with `fe r = f₀ ∘ Yi r` on `[0, t]`), the weight from D's `L4Member.weight_any`;
* the B-quantity of the unmollified density is `cm · wq N (k+2) ρ_r` with `cm = 1 + ∫ (1 + |y|)^{-N}`
  (no `mol_bounds`); the order-`k+2` field bound is the qualitative global bound of `F[fe r]`;
* the per-point inequality is RS4-b2 `l4_pt_ext`, which adds the term with the `C^{k+2}` bound `CX` of `X`.
PROVENANCE: proof structure copied from LaneD/L4Step.lean (ec86bdc9…) and LaneD/L4Member.lean (aa8b656f…).
Hypotheses on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneH.RemStab

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4PtM
  KineticRiesz.Impl.LaneD.L4Member KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.L4Dens
  KineticRiesz.Impl.LaneD.L4Step KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneD.FieldConv
  KineticRiesz.Impl.LaneD.FieldPackage KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq

variable {d : ℕ}

/-- `D^j (κ • F + X) = κ • D^j F + D^j X`. -/
theorem iteratedFDeriv_smul_add {F X : Pos d → Pos d} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hX : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) X) (κ : ℝ) (j : ℕ) (x : Pos d) :
    iteratedFDeriv ℝ j (fun y => κ • F y + X y) x =
      κ • iteratedFDeriv ℝ j F x + iteratedFDeriv ℝ j X x := by
  have h1 : ContDiffAt ℝ j (κ • F) x := (hF.const_smul κ).contDiffAt.of_le (le_top_nat j)
  have h2 : ContDiffAt ℝ j X x := hX.contDiffAt.of_le (le_top_nat j)
  rw [show (fun y => κ • F y + X y) = (κ • F) + X from rfl, iteratedFDeriv_add_apply h1 h2,
    iteratedFDeriv_const_smul_apply (hF.contDiffAt.of_le (le_top_nat j))]

theorem norm_iteratedFDeriv_smul_add_le {F X : Pos d → Pos d} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hX : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) X) (κ : ℝ) (j : ℕ) (x : Pos d) :
    ‖iteratedFDeriv ℝ j (fun y => κ • F y + X y) x‖ ≤
      |κ| * ‖iteratedFDeriv ℝ j F x‖ + ‖iteratedFDeriv ℝ j X x‖ := by
  rw [iteratedFDeriv_smul_add hF hX]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, Real.norm_eq_abs]

/-- The weighted B-quantity bounds the coordinate derivatives of the density pointwise (by `wq`) and in `L¹`. -/
theorem wq_sup_l1 {N Q : ℝ} {m : ℕ} {ρ : Pos d → ℝ} (hNd : (d : ℝ) < N) (hQ : 0 ≤ Q)
    (hb : ∀ (I : Fin m → Fin d) x, |iteratedFDeriv ℝ m ρ x (fun j => eb d (I j))| ≤ Q * (1 + ‖x‖) ^ (-N))
    (J : Fin m → Fin d) :
    (∀ y, |iteratedFDeriv ℝ m ρ y (fun j => eb d (J j))| ≤ (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-N)) * Q) ∧
      ∫ y, |iteratedFDeriv ℝ m ρ y (fun j => eb d (J j))| ≤ (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-N)) * Q := by
  have hIN : 0 ≤ ∫ y : Pos d, (1 + ‖y‖) ^ (-N) := integral_nonneg fun y => by positivity
  have hint : Integrable (fun y : Pos d => (1 + ‖y‖) ^ (-N)) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace, Fintype.card_fin]; exact hNd)
  refine ⟨fun y => ?_, ?_⟩
  · have hw : (1 + ‖y‖) ^ (-N) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
    calc |iteratedFDeriv ℝ m ρ y (fun j => eb d (J j))| ≤ Q * (1 + ‖y‖) ^ (-N) := hb J y
      _ ≤ Q * 1 := mul_le_mul_of_nonneg_left hw hQ
      _ ≤ (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-N)) * Q := by nlinarith
  · calc ∫ y, |iteratedFDeriv ℝ m ρ y (fun j => eb d (J j))|
        ≤ ∫ y, Q * (1 + ‖y‖) ^ (-N) :=
          integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _) (hint.const_mul Q)
            (ae_of_all _ fun y => hb J y)
      _ = Q * ∫ y : Pos d, (1 + ‖y‖) ^ (-N) := integral_const_mul _ _
      _ ≤ (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-N)) * Q := by nlinarith

/-- **RS4-c1.** `L4Step.l4_step` for the perturbed field `κ • F[fe r] + X r` (unmollified self-field). The output
is the weighted B-quantity `wq N (k+2) ρ_t` (`N = d + 2`); the extra last term carries the `C^{k+2}` bound `CX`
of the external field on `[0, t]`. -/
theorem l4_step_ext {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ k : ℕ, 1 ≤ k → ∃ c₁ c₂ cm : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ cm ∧
    ∀ T K K₂ D Pb2 : ℝ, 0 ≤ T → 1 ≤ K → 0 ≤ K₂ → 1 ≤ D → 0 ≤ Pb2 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {f₀ : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) →
    ∀ {κ : ℝ} {fe : ℝ → Phase d → ℝ} {X : ℝ → Pos d → Pos d},
      (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe r)) →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ r z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe r) z‖ ≤ C) →
      JC (fun r => rieszFieldSmooth s (fe r)) → JC X →
      (∀ j : ℕ, ∃ C : ℝ, ∀ r x, ‖iteratedFDeriv ℝ j (X r) x‖ ≤ C) →
    ∀ {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • rieszFieldSmooth s (fe u) (Φ u z).1 + X u (Φ u z).1)) →
    ∀ {Yi : ℝ → Phase d → Phase d}, (∀ t, LeftInverse (Yi t) (Φ t) ∧ RightInverse (Yi t) (Φ t)) →
    ∀ {t A₀ W K₁ CX : ℝ} {bH bZ : ℝ → ℝ}, 0 < t → t ≤ T → 0 ≤ A₀ → 0 < W → 0 ≤ K₁ → K₁ * t ^ 2 ≤ 1 / 2 →
      (∀ r ∈ Icc 0 t, ∀ z, fe r (Φ r z) = f₀ z) →
      (∀ i, i ≤ k + 2 → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
        A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      (∀ z, 1 + ‖z‖ ≤ W * (1 + ‖Yi t z‖)) →
      Continuous bH → Continuous bZ → (∀ r, 0 ≤ bH r) → (∀ r, 0 ≤ bZ r) →
      (∀ r ∈ Icc 0 t, ∀ x j, 1 ≤ j → j ≤ k →
        1 + ‖iteratedFDeriv ℝ j (fun y => κ • rieszFieldSmooth s (fe r) y + X r y) x‖ ≤ K) →
      (∀ r ∈ Icc 0 t, ∀ x,
        1 + ‖iteratedFDeriv ℝ (k + 1) (fun y => κ • rieszFieldSmooth s (fe r) y + X r y) x‖ ≤ K + bH r) →
      (∀ r ∈ Icc 0 t, ∀ x, ‖iteratedFDeriv ℝ 2 (fun y => κ • rieszFieldSmooth s (fe r) y + X r y) x‖ ≤ K₂) →
      (∀ r ∈ Icc 0 t, ∀ x, ‖iteratedFDeriv ℝ 1 (fun y => κ • rieszFieldSmooth s (fe r) y + X r y) x‖ ≤ K₁) →
      (∀ r ∈ Icc 0 t, ∀ z l, 1 ≤ l → l ≤ k → ‖iteratedFDeriv ℝ l (Φ r ∘ Yi t) z‖ ≤ D ^ l) →
      (∀ r ∈ Icc 0 t, ∀ z, ‖iteratedFDeriv ℝ (k + 1) (Φ r ∘ Yi t) z‖ ≤ D ^ (k + 1) + bZ r) →
      (∀ r ∈ Icc 0 t, ∀ p, ‖iteratedFDeriv ℝ 2 (Φ 0 ∘ Yi r) p‖ ≤ Pb2) →
      (∀ r ∈ Icc 0 t, ∀ y, ‖iteratedFDeriv ℝ (k + 2) (X r) y‖ ≤ CX) →
      wq ((d + 2 : ℕ) : ℝ) (k + 2) (spatialDensity (fe t)) ≤ (d : ℝ) ^ (k + 2) *
        (A₀ * W ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
          (D ^ (k + 2) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
            (c₁ * (1 + bZ 0) + c₂ * (exp (K * T) * (1 + K)) * ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r)) +
          |κ| * C * (exp (K * T) + Pb2 * D + D * exp (K * T)) *
            (∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) *
              (cm * wq ((d + 2 : ℕ) : ℝ) (k + 2) (spatialDensity (fe r))))) +
          A₀ * W ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) *
            (exp (K * T) * (((Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1)).card : ℝ) *
              (CX * D ^ (k + 2))) * t * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)))) := by
  obtain ⟨σ, hσ0, hσ1, hk⟩ := l4_pt_ext (d := d) hs
  refine ⟨σ, hσ0, hσ1, fun k hk1 => ?_⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hT⟩ := hk k hk1
  set N : ℝ := ((d + 2 : ℕ) : ℝ) with hN
  have hNd : (d : ℝ) < N := by rw [hN, cast_N]; linarith
  set cm : ℝ := 1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-N) with hcm
  have hIN : 0 ≤ ∫ y : Pos d, (1 + ‖y‖) ^ (-N) := integral_nonneg fun y => by positivity
  refine ⟨c₁, c₂, cm, hc₁, hc₂, by positivity, fun T K K₂ D Pb2 hT0 hK hK₂ hD hPb => ?_⟩
  obtain ⟨C, hC0, hCm⟩ := hT T K K₂ D Pb2 hT0 (by linarith) hK₂ hD hPb
  refine ⟨C, hC0, fun {f₀} hg hgd {κ fe X} hfes hfed hFJ hXJ hXb {Φ} hΦc hΦ {Yi} hinv
    {t A₀ W K₁ CX bH bZ} ht0 htT hA₀ hW hK₁ hK₁t hfe hgb hwt hbHc hbZc hbH0 hbZ0 hF1 hFt hF2 hF1s hfl1 hflt
    hPb2 hXk => ?_⟩
  set F : ℝ → Pos d → Pos d := fun r => rieszFieldSmooth s (fe r) with hFdef
  set G : ℝ → Pos d → Pos d := fun r y => κ • F r y + X r y with hGdef
  have hfed' : ∀ r, ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe r) z‖ ≤ C :=
    fun r k L => (hfed k L).imp fun C hC z => hC r z
  have hFs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r) := fun r => contDiff_rieszFieldSmooth hs hfes hfed r
  have hFb : ∀ j : ℕ, ∃ C : ℝ, ∀ r x, ‖iteratedFDeriv ℝ j (F r) x‖ ≤ C := fun j =>
    bdd_iteratedFDeriv_rieszFieldSmooth hs hfes hfed j
  have hXs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X r) := hXJ.1
  have hGJ : IsJC G := isJC_add (isJC_smul_fun continuous_const ⟨hFJ.1, hFJ.2⟩) ⟨hXJ.1, hXJ.2⟩
  have hGb : ∀ j : ℕ, ∃ C : ℝ, ∀ r x, ‖iteratedFDeriv ℝ j (G r) x‖ ≤ C := fun j => by
    obtain ⟨CF, hCF⟩ := hFb j
    obtain ⟨CX', hCX'⟩ := hXb j
    exact ⟨|κ| * CF + CX', fun r x => (norm_iteratedFDeriv_smul_add_le (hFs r) (hXs r) κ j x).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hCF r x) (abs_nonneg κ)) (hCX' r x))⟩
  set H : ℝ → Phase d → Phase d := fun r (p : Phase d) => (p.2, G r p.1) with hHdef
  have hHB : IsSmoothBddField H := by
    have h := kin_isSmoothBddField hGJ hGb 1
    simpa only [one_smul] using h
  obtain ⟨Y, Yi', hYeq, hYuniq, hinv', hsm, hYj, hYic, hDY, -, hYb⟩ := flow_smooth hHB
  have hΦY : ∀ t z, Φ t z = Y t z := fun t z =>
    hYuniq z (fun t => Φ t z) (hΦc.comp (continuous_id.prodMk continuous_const)) (fun t => hΦ t z) t
  have hYe : Y = Φ := funext fun t => funext fun z => (hΦY t z).symm
  subst hYe
  have hYY : Yi = Yi' := funext fun r => funext fun z => by
    rw [← (hinv' r).2 z, (hinv r).1, (hinv' r).1]
  subst hYY
  have h0 : Y 0 = id := flow_zero hYeq
  have hJH : JC H := ⟨hHB.1, hHB.2.1⟩
  have hJY : JC Y := ⟨fun r => (hsm r).1, hYj⟩
  have hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2) := JC.continuous hJH
  have hHk : ∀ r j p, 1 ≤ j → ‖iteratedFDeriv ℝ j (H r) p‖ ≤ 1 + ‖iteratedFDeriv ℝ j (G r) p.1‖ :=
    fun r j p hj => by
      have h := KineticRiesz.Impl.LaneA.kin_iteratedFDeriv_le (hGJ.1 r) 1 hj p
      simpa only [one_smul, abs_one, one_mul] using h
  -- the transported density on `[0, t]`
  have hfeq : ∀ r ∈ Icc 0 t, fe r = f₀ ∘ Yi r := fun r hr => funext fun w => by
    rw [Function.comp_apply, ← hfe r hr (Yi r w), (hinv r).2 w]
  -- weight and wq on `[0, t]`
  obtain ⟨Bd, hBd⟩ := hGb 0
  have hBd' : ∀ r x, ‖G r x‖ ≤ Bd := fun r x => by
    have := hBd r x; rwa [norm_iteratedFDeriv_zero] at this
  have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans (hBd' 0 0)
  have hwa : ∀ r z, 1 + ‖z‖ ≤ (1 + |r| + Bd * (r ^ 2 + |r|)) * (1 + ‖Yi r z‖) :=
    weight_any hHc (fun _ _ => rfl) (fun r p => hBd' r p.1) hΦc hYeq (fun r => (hinv r).2)
  set WT : ℝ := 1 + t + Bd * (t ^ 2 + t) with hWT
  have hWT0 : 0 < WT := by positivity
  have hwtT : ∀ r ∈ Icc 0 t, ∀ z, 1 + ‖z‖ ≤ WT * (1 + ‖Yi r z‖) := by
    intro r hr z
    refine (hwa r z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [abs_of_nonneg hr.1]
    have := hr.2
    have h2 : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr.1 this 2
    nlinarith
  have hYib : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ r ∈ Icc 0 t, ∀ z, ‖iteratedFDeriv ℝ j (Yi r) z‖ ≤ C :=
    fun j hj => by
      obtain ⟨C', hC'⟩ := hYb t j hj
      exact ⟨C', fun r hr z => (hC' r ⟨by linarith [hr.1], hr.2⟩ z).2⟩
  obtain ⟨hQc', hQp'⟩ := wq_transport hg hgd (H := H) (G := G) ht0.le hWT0 hYeq hΦc hHc hYic hinv
    (fun r => (hsm r).2) hYib hwtT (fun _ _ => rfl) (fun r _ x => hBd' r x) (d + 2) (k + 2)
  set ρt : ℝ → Pos d → ℝ := fun r => spatialDensity (fe r) with hρdef
  set Q : ℝ → ℝ := fun r => wq N (k + 2) (spatialDensity (fe r)) with hQdef
  have hQc : ContinuousOn Q (Icc 0 t) := hQc'.congr fun r hr => by
    show wq N (k + 2) (spatialDensity (fe r)) = _
    rw [hfeq r hr]
  have hQp : ∀ r ∈ Icc 0 t, ∀ (I : Fin (k + 2) → Fin d) x,
      |iteratedFDeriv ℝ (k + 2) (ρt r) x (fun j => eb d (I j))| ≤ Q r * (1 + ‖x‖) ^ (-N) := by
    intro r hr I x
    have h := hQp' r hr I x
    show |iteratedFDeriv ℝ (k + 2) (spatialDensity (fe r)) x (fun j => eb d (I j))| ≤
      wq N (k + 2) (spatialDensity (fe r)) * (1 + ‖x‖) ^ (-N)
    rw [hfeq r hr]
    exact h
  have hQ0 : ∀ r ∈ Icc 0 t, 0 ≤ Q r := fun r hr => wq_nonneg (hQp r hr)
  have hBs : ∀ r ∈ Ioo 0 t, ∀ (J : Fin (k + 2) → Fin d) y,
      |iteratedFDeriv ℝ (k + 2) (ρt r) y (fun j => eb d (J j))| ≤ cm * Q r := fun r hr J y =>
    (wq_sup_l1 hNd (hQ0 r (Ioo_subset_Icc_self hr)) (hQp r (Ioo_subset_Icc_self hr)) J).1 y
  have hBl : ∀ r ∈ Ioo 0 t, ∀ J : Fin (k + 2) → Fin d,
      ∫ y, |iteratedFDeriv ℝ (k + 2) (ρt r) y (fun j => eb d (J j))| ≤ cm * Q r := fun r hr J =>
    (wq_sup_l1 hNd (hQ0 r (Ioo_subset_Icc_self hr)) (hQp r (Ioo_subset_Icc_self hr)) J).2
  have hBc : ContinuousOn (fun r => cm * Q r) (Icc 0 t) := hQc.const_smul cm
  have hρs : ∀ r ∈ Ioo 0 t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρt r) := fun r _ =>
    (dens_rapid (hfes r) (hfed' r)).1
  have hρd : ∀ r ∈ Ioo 0 t, ∀ n L : ℕ, ∃ C' : ℝ, ∀ y, ‖y‖ ^ L * ‖iteratedFDeriv ℝ n (ρt r) y‖ ≤ C' :=
    fun r _ => (dens_rapid (hfes r) (hfed' r)).2
  have hFeq : ∀ r, F r = fun y => -conv (rieszPotential s) (gradient (ρt r)) y := fun r =>
    funext fun y => rieszFieldSmooth_eq_neg_conv s _ y
  obtain ⟨CF, hCF⟩ := hFb (k + 2)
  -- the per-point inequality
  set P : ℝ := A₀ * W ^ (N + ((d : ℝ) + 1)) with hP
  set ω : Pos d → ℝ := fun x => P * (1 + ‖x‖) ^ (-N) with hω
  have hcomp : f₀ ∘ (Y 0 ∘ Yi t) = fe t := by rw [h0, hfeq t ⟨ht0.le, le_rfl⟩]; rfl
  have hpt : ∀ (I : Fin (k + 2) → Fin d) (x : Pos d),
      (1 + ‖x‖) ^ N * |iteratedFDeriv ℝ (k + 2) (spatialDensity (fe t)) x (fun j => eb d (I j))| ≤
      P * (D ^ (k + 2) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
            (c₁ * (1 + bZ 0) + c₂ * (exp (K * T) * (1 + K)) * ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r)) +
          |κ| * C * (exp (K * T) + Pb2 * D + D * exp (K * T)) *
            (∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * (cm * Q r))) +
          P * (exp (K * T) * (((Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1)).card : ℝ) *
              (CX * D ^ (k + 2))) * t * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) := by
    intro I x
    have hdat : ∀ i, i ≤ k + 2 → ∀ v, ‖iteratedFDeriv ℝ i f₀ (Y 0 (Yi t (x, v)))‖ ≤
        ω x * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := fun i hi v => by
      rw [h0]; exact data_at hA₀ hW hgb hwt x i hi v
    have key := hCm (f₀ := f₀) (H := H) (Y := Y) (Yi := Yi) (G := G) (F := F) (X := X) (ρ := ρt) (κ := κ)
      (t := t) (ω := ω x) (CF := CF) (K₁ := K₁) (CX := CX) (bH := bH) (bZ := bZ) (Bρ := fun r => cm * Q r)
      x I hg hJH hJY hinv hsm hDY (fun _ _ => rfl) (fun _ => rfl) hXs hXJ hFJ hFs hFeq ht0 htT hK₁ hK₁t
      (fun r hr y => by rw [← norm_iteratedFDeriv_one]; exact hF1s r hr y)
      (by positivity) hbHc hbZc hbH0 hbZ0
      (fun r hr p j hj1 hjk => (hHk r j p hj1).trans (hF1 r hr p.1 j hj1 hjk))
      (fun r hr p => (hHk r (k + 1) p (by omega)).trans (hFt r hr p.1))
      (fun r hr y j hj1 hjk => by linarith [hF1 r hr y j hj1 hjk])
      (fun r hr y => by linarith [hFt r hr y])
      (fun r hr y => hF2 r hr y)
      hfl1 hflt hPb2 (fun r _ y => hCF r y) hXk hdat hBc hρs hρd hBs hBl
    rw [hcomp, ← iteratedFDeriv_spatialDensity_apply (hfes t) (hfed' t)] at key
    beta_reduce at key
    have hx0 : 0 < 1 + ‖x‖ := by positivity
    have hxx : (1 + ‖x‖) ^ N * (1 + ‖x‖) ^ (-N) = 1 := by
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
    calc (1 + ‖x‖) ^ N * |iteratedFDeriv ℝ (k + 2) (spatialDensity (fe t)) x (fun j => eb d (I j))|
        ≤ (1 + ‖x‖) ^ N * (ω x * (D ^ (k + 2) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
            (c₁ * (1 + bZ 0) + c₂ * (exp (K * T) * (1 + K)) * ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r))) +
          |κ| * C * (ω x * (exp (K * T) + Pb2 * D + D * exp (K * T))) *
            (∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * (cm * Q r)) +
          ω x * (exp (K * T) * (((Finset.univ.filter
              (fun c : OrderedFinpartition (k + 1) => c.length = k + 1)).card : ℝ) *
              (CX * D ^ (k + 2))) * t * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = ((1 + ‖x‖) ^ N * (1 + ‖x‖) ^ (-N)) * (P * (D ^ (k + 2) *
            (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
            (c₁ * (1 + bZ 0) + c₂ * (exp (K * T) * (1 + K)) * ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r)) +
          |κ| * C * (exp (K * T) + Pb2 * D + D * exp (K * T)) *
            (∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * (cm * Q r))) +
          P * (exp (K * T) * (((Finset.univ.filter
              (fun c : OrderedFinpartition (k + 1) => c.length = k + 1)).card : ℝ) *
              (CX * D ^ (k + 2))) * t * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)))) := by
          simp only [hω]; ring
      _ = _ := by rw [hxx, one_mul]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun I _ => ciSup_le fun x => hpt I x
  rw [sum_const_coord] at hsum
  exact hsum

end KineticRiesz.Impl.LaneH.RemStab
