module

public import KineticRiesz.Impl.LaneE.CriterionNormalizationFlow
public import KineticRiesz.Impl.LaneE.CriterionNormalizationBasic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# prop:criterion #normalization: N6 (l.1099-1100), amended form

`sup_{t ≤ T} |D_b Φ_{bt}(D_{1/b} z) - Φ_t(z)| → 0` as `b → 1⁻` for every `z`, dominated by
`C (1 + |v|)` for `b ∈ [1/2, 1]` ("by the characteristic equations and Gronwall").
The source's rate `C_T |1 - b| (1 + |v|)` would need a time-Lipschitz force, which the `T_*` class
does not provide directly; the dominated pointwise form suffices for the C2 transfer (N7) by
dominated convergence. `t ↦ D_b Φ_{bt}(D_{1/b} z)` solves the characteristic system with force
`b² F_{bt}`; Gronwall against `Φ_t z` with the defect measured along the fixed path `X_t z`, which
is small by uniform continuity of `(u, t) ↦ F_u(X_t z)` on `[0,T]²`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

open KineticRiesz

variable {d : ℕ}

/-- `D_c` as a continuous linear map on phase space. -/
@[expose] noncomputable def phaseScaleL (c : ℝ) : Phase d →L[ℝ] Phase d :=
  (ContinuousLinearMap.id ℝ (Pos d)).prodMap (c • ContinuousLinearMap.id ℝ (Pos d))

theorem phaseScaleL_apply (c : ℝ) (z : Phase d) : phaseScaleL c z = velScale c z := rfl

theorem norm_velScale_sub_le {c : ℝ} (hc : |c| ≤ 1) (p q : Phase d) :
    ‖velScale c p - velScale c q‖ ≤ ‖p - q‖ := by
  have e : velScale c p - velScale c q = ((p - q).1, c • (p - q).2) := by
    refine Prod.ext ?_ ?_
    · simp [velScale]
    · simp [velScale, smul_sub]
  rw [e, Prod.norm_def, Prod.norm_def (p - q), norm_smul, Real.norm_eq_abs]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) hc)

/-- Joint continuity of `(u, t) ↦ F_u(X_t)`. -/
theorem continuousOn_field_path₂ {E : Type*} [PseudoMetricSpace E] {G : Type*}
    [PseudoMetricSpace G] {F : ℝ → E → G} {X : ℝ → E} {S S' : Set ℝ} {L : ℝ≥0}
    (hL : ∀ u ∈ S, LipschitzWith L (F u)) (hF : ∀ x, ContinuousOn (fun u => F u x) S)
    (hX : ContinuousOn X S') : ContinuousOn (fun p : ℝ × ℝ => F p.1 (X p.2)) (S ×ˢ S') := by
  rintro ⟨u₀, t₀⟩ ⟨hu₀, ht₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hF (X t₀) u₀ hu₀) _ hε2
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.1 (hX t₀ ht₀) (ε / 2 / (L + 1))
    (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {p} hp hd => ?_⟩
  obtain ⟨hpu, hpt⟩ := hp
  rw [Prod.dist_eq] at hd
  have hd1 : dist p.1 u₀ < δ₁ := (le_max_left _ _).trans_lt (hd.trans_le (min_le_left _ _))
  have hd2 : dist p.2 t₀ < δ₂ := (le_max_right _ _).trans_lt (hd.trans_le (min_le_right _ _))
  have hX' := h2 hpt hd2
  have hF' := h1 hpu hd1
  have hLd : dist (F p.1 (X p.2)) (F p.1 (X t₀)) ≤ L * dist (X p.2) (X t₀) :=
    (hL p.1 hpu).dist_le_mul _ _
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hLX : (L : ℝ) * dist (X p.2) (X t₀) ≤ ε / 2 := by
    have : (L : ℝ) * dist (X p.2) (X t₀) ≤ (L + 1) * (ε / 2 / (L + 1)) :=
      mul_le_mul (by linarith) hX'.le dist_nonneg (by linarith)
    rwa [mul_div_cancel₀ _ (by positivity : (L : ℝ) + 1 ≠ 0)] at this
  calc dist (F p.1 (X p.2)) (F u₀ (X t₀))
      ≤ dist (F p.1 (X p.2)) (F p.1 (X t₀)) + dist (F p.1 (X t₀)) (F u₀ (X t₀)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Gronwall core: a solution of the characteristic system with force `G` versus one with force
`F`, the defect `G - F` measured along the second path. -/
theorem char_gronwall {T L η' : ℝ} (hT : 0 ≤ T) (hL0 : 0 ≤ L) {ψ φ : ℝ → Phase d}
    {G F : ℝ → Pos d → Pos d}
    (hψ : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt ψ ((ψ u).2, G u (ψ u).1) (Icc 0 T) u)
    (hφ : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt φ ((φ u).2, F u (φ u).1) (Icc 0 T) u)
    (h0 : ψ 0 = φ 0) (hGL : ∀ u ∈ Icc (0 : ℝ) T, ∀ p q, ‖G u p - G u q‖ ≤ L * ‖p - q‖)
    (hdef : ∀ u ∈ Icc (0 : ℝ) T, ‖G u (φ u).1 - F u (φ u).1‖ ≤ η') :
    ∀ t ∈ Icc (0 : ℝ) T, ‖ψ t - φ t‖ ≤ η' * Real.exp (max 1 L * T) := by
  set Kg : ℝ := max 1 L with hKg
  have hK1 : 1 ≤ Kg := le_max_left _ _
  have hη0 : 0 ≤ η' := (norm_nonneg _).trans (hdef 0 ⟨le_rfl, hT⟩)
  have hgc : ContinuousOn (fun u => ψ u - φ u) (Icc 0 T) := fun u hu =>
    ((hψ u hu).sub (hφ u hu)).continuousWithinAt
  have hgd : ∀ x ∈ Ico (0 : ℝ) T, HasDerivWithinAt (fun u => ψ u - φ u)
      (((ψ x).2, G x (ψ x).1) - ((φ x).2, F x (φ x).1)) (Ici x) x := fun x hx =>
    ((hψ x (Ico_subset_Icc_self hx)).sub (hφ x (Ico_subset_Icc_self hx))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)
  have hbound : ∀ x ∈ Ico (0 : ℝ) T,
      ‖((ψ x).2, G x (ψ x).1) - ((φ x).2, F x (φ x).1)‖ ≤ Kg * ‖ψ x - φ x‖ + η' := by
    intro x hx
    have hx' := Ico_subset_Icc_self hx
    have hg2 : ‖(ψ x).2 - (φ x).2‖ ≤ ‖ψ x - φ x‖ := by
      have := norm_snd_le (ψ x - φ x); simpa using this
    have hg1 : ‖(ψ x).1 - (φ x).1‖ ≤ ‖ψ x - φ x‖ := by
      have := norm_fst_le (ψ x - φ x); simpa using this
    have hs : ‖G x (ψ x).1 - F x (φ x).1‖ ≤ L * ‖ψ x - φ x‖ + η' := by
      have e : G x (ψ x).1 - F x (φ x).1 =
          (G x (ψ x).1 - G x (φ x).1) + (G x (φ x).1 - F x (φ x).1) := by abel
      rw [e]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ L * ‖(ψ x).1 - (φ x).1‖ + η' := add_le_add (hGL x hx' _ _) (hdef x hx')
        _ ≤ L * ‖ψ x - φ x‖ + η' := by gcongr
    rw [Prod.mk_sub_mk, Prod.norm_def]
    have hgn := norm_nonneg (ψ x - φ x)
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith [le_max_right 1 L]
  intro t ht
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hgc hgd
    (by rw [h0, sub_self, norm_zero]) hbound t ht
  rw [gronwallBound_of_K_ne_0 (by linarith), sub_zero] at hgr
  refine hgr.trans ?_
  have hK0 : 0 < Kg := by linarith
  have hexpt : Real.exp (Kg * t) ≤ Real.exp (Kg * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK0.le)
  have h1 : η' / Kg ≤ η' := div_le_self hη0 hK1
  have h3 : 0 ≤ Real.exp (Kg * t) - 1 := by
    have := Real.add_one_le_exp (Kg * t)
    nlinarith [mul_nonneg hK0.le ht.1]
  show 0 * Real.exp (Kg * t) + η' / Kg * (Real.exp (Kg * t) - 1) ≤ η' * Real.exp (Kg * T)
  rw [zero_mul, zero_add]
  exact mul_le_mul h1 (by linarith) h3 hη0

/-- N6 (l.1099-1100), amended: pointwise convergence as `b → 1⁻` with a `C (1 + |v|)` domination. -/
theorem char_normB_tendsto (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    (∀ z : Phase d, Tendsto (fun b : ℝ => ⨆ t : Icc (0 : ℝ) T,
        edist (velScale b (Φ (b * t) (velScale b⁻¹ z))) (Φ t z)) (𝓝[<] 1) (𝓝 0)) ∧
    ∃ C : ℝ, ∀ b ∈ Icc (1 / 2 : ℝ) 1, ∀ z : Phase d, ⨆ t : Icc (0 : ℝ) T,
      edist (velScale b (Φ (b * t) (velScale b⁻¹ z))) (Φ t z) ≤ ENNReal.ofReal (C * (1 + ‖z.2‖)) := by
  obtain ⟨L, B, -, -, κ, -, hκ0, hL, hB, hFc, -, -, -, -, hspeed⟩ :=
    flow_package hd hKreg hK hrange hw hf₀ hT0.le hsol
  have hode := hsol.flow_ode
  have hΦ0 := hsol.flow_zero
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hL0 : (0 : ℝ) ≤ L := L.2
  constructor
  · intro z
    have hφc : ContinuousOn (fun t => Φ t z) (Icc 0 T) := fun t ht =>
      (hode z t ht).continuousWithinAt
    have hX : ContinuousOn (fun t => (Φ t z).1) (Icc 0 T) := continuous_fst.comp_continuousOn hφc
    have hjc : ContinuousOn (fun p : ℝ × ℝ => vlasovForce K (f p.1) (Φ p.2 z).1)
        (Icc 0 T ×ˢ Icc 0 T) :=
      continuousOn_field_path₂ (F := fun u => vlasovForce K (f u)) (X := fun t => (Φ t z).1)
        (L := L) hL hFc hX
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hjc
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
      rcases eq_or_ne ε ⊤ with h | h
      · exact ⟨1, one_pos, h ▸ le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, by rw [ENNReal.ofReal_toReal h]⟩
    have hexp : 0 < Real.exp (max 1 (L : ℝ) * T) := Real.exp_pos _
    obtain ⟨η', hη'⟩ : ∃ η' : ℝ, η' = η / Real.exp (max 1 (L : ℝ) * T) := ⟨_, rfl⟩
    have hη'0 : 0 < η' := hη' ▸ div_pos hη hexp
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 huc (η' / 2) (by positivity)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (min (δ / (T + 1)) (1 / 2)) (η' / (4 * (B + 1))) :=
      ⟨_, rfl⟩
    have hr0 : 0 < r := hr ▸ lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
    have hev : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Ioo (1 - r) 1 := Ioo_mem_nhdsLT (by linarith)
    filter_upwards [hev] with b hb
    refine le_trans (iSup_le fun t => ?_) hηε
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr1 : r ≤ 1 / 2 := hr ▸ (min_le_left _ _).trans (min_le_right _ _)
    have hrδ : r ≤ δ / (T + 1) := hr ▸ (min_le_left _ _).trans (min_le_left _ _)
    have hrB : r ≤ η' / (4 * (B + 1)) := hr ▸ min_le_right _ _
    have hb1 : b < 1 := hb.2
    have hb12 : 1 / 2 < b := by linarith [hb.1]
    have hbpos : 0 < b := by linarith
    obtain ⟨y, hy⟩ : ∃ y : Phase d, y = velScale b⁻¹ z := ⟨_, rfl⟩
    have hmaps : MapsTo (fun u : ℝ => b * u) (Icc 0 T) (Icc 0 T) := fun u hu =>
      ⟨mul_nonneg hbpos.le hu.1, (mul_le_of_le_one_left hu.1 hb1.le).trans hu.2⟩
    have hψd : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => velScale b (Φ (b * u) y))
        ((velScale b (Φ (b * u) y)).2,
          (b ^ 2) • vlasovForce K (f (b * u)) (velScale b (Φ (b * u) y)).1) (Icc 0 T) u := by
      intro u hu
      have h1 := hode y (b * u) (hmaps hu)
      have h2 : HasDerivWithinAt (fun u : ℝ => b * u) b (Icc 0 T) u := by
        simpa using ((hasDerivAt_id u).const_mul b).hasDerivWithinAt
      have h3 := h1.scomp u h2 hmaps
      have h4 := (phaseScaleL (d := d) b).hasFDerivAt.comp_hasDerivWithinAt u h3
      refine h4.congr_deriv ?_
      simp only [phaseScaleL_apply, velScale, Prod.smul_mk, smul_smul, sq]
    have hdef : ∀ x ∈ Icc (0 : ℝ) T, ‖(b ^ 2) • vlasovForce K (f (b * x)) (Φ x z).1 -
        vlasovForce K (f x) (Φ x z).1‖ ≤ η' := by
      intro x hx'
      have hbx : b * x ∈ Icc (0 : ℝ) T := hmaps hx'
      have huc' : dist (vlasovForce K (f (b * x)) (Φ x z).1) (vlasovForce K (f x) (Φ x z).1)
          < η' / 2 := by
        have hmem1 : ((b * x, x) : ℝ × ℝ) ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T := ⟨hbx, hx'⟩
        have hmem2 : ((x, x) : ℝ × ℝ) ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T := ⟨hx', hx'⟩
        have hd : dist ((b * x, x) : ℝ × ℝ) (x, x) < δ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          have e : b * x - x = -((1 - b) * x) := by ring
          rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hx'.1)]
          refine max_lt ?_ hδ
          have h1 : (1 - b) * x ≤ r * T := mul_le_mul (by linarith [hb.1]) hx'.2 hx'.1 hr0.le
          have h2 : r * T < δ := by
            have : r * (T + 1) ≤ δ := by rwa [le_div_iff₀ (by linarith)] at hrδ
            nlinarith
          linarith
        have := hδu _ hmem1 _ hmem2 hd
        exact this
      have hFb : ‖(b ^ 2) • vlasovForce K (f (b * x)) (Φ x z).1 -
          vlasovForce K (f (b * x)) (Φ x z).1‖ ≤ η' / 2 := by
        have e : ∀ X : Pos d, (b ^ 2) • X - X = (b ^ 2 - 1) • X := fun X => by
          rw [sub_smul, one_smul]
        rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by nlinarith)]
        have h1 : 1 - b ^ 2 ≤ 2 * r := by nlinarith [hb.1]
        have h2 : 2 * r * (B + 1) ≤ η' / 2 := by
          have := hrB; rw [le_div_iff₀ (by positivity)] at this; linarith
        calc -(b ^ 2 - 1) * ‖vlasovForce K (f (b * x)) (Φ x z).1‖ ≤ (2 * r) * (B + 1) :=
              mul_le_mul (by linarith) ((hB _ hbx _).trans (by linarith)) (norm_nonneg _)
                (by positivity)
          _ ≤ η' / 2 := h2
      have e := (sub_add_sub_cancel ((b ^ 2) • vlasovForce K (f (b * x)) (Φ x z).1)
        (vlasovForce K (f (b * x)) (Φ x z).1) (vlasovForce K (f x) (Φ x z).1)).symm
      rw [e]
      have h3 := huc'; rw [dist_eq_norm] at h3
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ η' / 2 + η' / 2 := add_le_add hFb h3.le
        _ = η' := add_halves η'
    have hGL : ∀ u ∈ Icc (0 : ℝ) T, ∀ p q : Pos d,
        ‖(b ^ 2) • vlasovForce K (f (b * u)) p - (b ^ 2) • vlasovForce K (f (b * u)) q‖ ≤
          L * ‖p - q‖ := by
      intro u hu p q
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg b)]
      have hl := (hL _ (hmaps hu)).dist_le_mul p q
      rw [dist_eq_norm, dist_eq_norm] at hl
      calc b ^ 2 * ‖vlasovForce K (f (b * u)) p - vlasovForce K (f (b * u)) q‖
          ≤ 1 * (L * ‖p - q‖) := mul_le_mul (by nlinarith) hl (norm_nonneg _) zero_le_one
        _ = L * ‖p - q‖ := one_mul _
    have h0 : velScale b (Φ (b * 0) y) = Φ 0 z := by
      rw [mul_zero, hΦ0, hΦ0, hy, velScale_velScale_inv hbpos.ne']
    have hgr := char_gronwall hT0.le hL0 hψd (fun u hu => hode z u hu) h0 hGL hdef (t : ℝ) t.2
    rw [← dist_eq_norm] at hgr
    rw [← hy]
    refine hgr.trans (le_of_eq ?_)
    rw [hη']; field_simp
  · refine ⟨3 * T + 2 * T * κ, fun b hb z => iSup_le fun t => ?_⟩
    have ht := t.2
    have hbpos : 0 < b := by linarith [hb.1]
    have hbt : b * t ∈ Icc (0 : ℝ) T :=
      ⟨mul_nonneg hbpos.le ht.1, (mul_le_of_le_one_left ht.1 hb.2).trans ht.2⟩
    set y := velScale b⁻¹ z with hy
    have hzy : velScale b y = z := velScale_velScale_inv hbpos.ne' z
    have hy2 : ‖y.2‖ ≤ 2 * ‖z.2‖ := by
      simp only [hy, velScale, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hbpos]
      have : b⁻¹ ≤ 2 := by rw [inv_le_comm₀ hbpos (by norm_num)]; linarith [hb.1]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have h1 : ‖velScale b (Φ (b * t) y) - z‖ ≤ T * (2 * ‖z.2‖ + κ) := by
      have hle := norm_velScale_sub_le (c := b) (by rw [abs_of_pos hbpos]; exact hb.2)
        (Φ (b * t) y) y
      rw [hzy] at hle
      refine hle.trans ?_
      have := hspeed _ hbt 0 ⟨le_rfl, hT0.le⟩ y
      rw [hΦ0, sub_zero, abs_of_nonneg hbt.1] at this
      have hk : ‖y.2‖ + κ ≤ 2 * ‖z.2‖ + κ := by linarith
      exact this.trans (mul_le_mul hbt.2 hk (by positivity) hT0.le)
    have h2 : ‖z - Φ t z‖ ≤ T * (‖z.2‖ + κ) := by
      have := hspeed 0 ⟨le_rfl, hT0.le⟩ _ ht z
      rw [hΦ0, zero_sub, abs_neg, abs_of_nonneg ht.1] at this
      exact this.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    calc dist (velScale b (Φ (b * t) y)) (Φ t z)
        ≤ ‖velScale b (Φ (b * t) y) - z‖ + ‖z - Φ t z‖ := by
          rw [dist_eq_norm]
          have e : velScale b (Φ (b * t) y) - Φ t z =
              (velScale b (Φ (b * t) y) - z) + (z - Φ t z) := by abel
          rw [e]; exact norm_add_le _ _
      _ ≤ T * (2 * ‖z.2‖ + κ) + T * (‖z.2‖ + κ) := add_le_add h1 h2
      _ ≤ (3 * T + 2 * T * κ) * (1 + ‖z.2‖) := by
          nlinarith [norm_nonneg z.2, mul_nonneg hT0.le hκ0, mul_nonneg (mul_nonneg hT0.le hκ0)
            (norm_nonneg z.2)]

end KineticRiesz.Impl.LaneE.Criterion
