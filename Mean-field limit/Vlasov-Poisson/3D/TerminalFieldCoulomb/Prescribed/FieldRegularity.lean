import Mathlib
import TerminalFieldCoulomb.Frozen.IsC1VlasovPoissonSolution
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Glassey.Classical.FieldC1Discharged
import TerminalFieldCoulomb.Glassey.Analytic.WeakFormTime

/-!
# Regularity of the Vlasov field (supporting estimate `vp_regularity`, manuscript the corresponding source passage)

For a `C¹` Vlasov–Poisson solution `f` in the manuscript's normalization (`c = 1`, `E = K * ρ`)
with locally bounded support, and every horizon `T`:

* (common compact support) `f` and its first (joint) derivatives vanish outside a fixed ball on
  `[0, T]`;
* `E = coulombField f` is bounded on `[0, T] × ℝ³`;
* `D_x E` exists, is jointly continuous, bounded, and uniformly continuous in space uniformly
  for `t ∈ [0, T]`;
* `∂_t E` exists (as a derivative within `[0, ∞)`, i.e. two-sided for `t > 0`) and is bounded; in
  particular `E` is Lipschitz in time uniformly in space.

Routes. `D_x E`: the reviewed (4.23)-type bound `Analytic.field_derivative_lipschitz` is stated
for nonnegative densities; we apply it to the positive and negative parts of `ρ` (no sign
assumption on `f` is needed). Boundedness takes `d = R = 1`; uniform continuity combines
continuity on compacts with the decay `‖D_x E(t, x)‖ ≤ C ‖ρ_t‖₁ (‖x‖ - R₀)⁻³` far from the
support (the source's translate argument is replaced by this equivalent decay argument).
`∂_t E`: the source differentiates `ρ` in time; we do so directly (`∂_t ρ = ∫ ∂_t f dv`, the
difference quotients of `f` converge uniformly by uniform continuity of `∂_t f` on compacts),
and the linear bound `‖K * g‖_∞ ≤ ‖g‖_∞ · kernelConst` (reviewed `Glassey.field_bound`,
the `K ∈ L¹(B₁)`, `|K| ≤ 1` outside argument of the corresponding source passage) transfers the uniform convergence to `E`.
The continuity-equation form `∂_t ρ = -∇_x · ∫ v f dv` is not needed.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function Asymptotics
open TerminalFieldCoulomb.Glassey

/-! ### The signed field-derivative bound -/

/-- `x ↦ ∫ ρ(y) K(x - y) dy`. -/
noncomputable abbrev fieldOfDensity (ρ : Space → ℝ) : Space → Space :=
  fun x => ∫ y, ρ y • coulombForce (x - y)

theorem integrable_of_bounded_support {ρ : Space → ℝ} (hρ : Continuous ρ) {R₀ : ℝ}
    (hs : ∀ y, ρ y ≠ 0 → ‖y‖ < R₀) : Integrable ρ :=
  hρ.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : Space) R₀)
    fun y hy => by
      by_contra hne
      exact hy (mem_closedBall_zero_iff.2 (hs y hne).le))

/-- (4.23)-type bound for a signed, bounded, compactly supported, Lipschitz density. -/
theorem exists_fderiv_field_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : Space → ℝ) (M R₀ L S : ℝ) (x : Space) (d R : ℝ),
      Continuous ρ → (∀ y, |ρ y| ≤ M) → (∀ y, ρ y ≠ 0 → ‖y‖ < R₀) →
      (∀ y y', |ρ y - ρ y'| ≤ L * ‖y - y'‖) → (∀ y, ‖y - x‖ ≤ R → |ρ y| ≤ S) →
      0 < d → d ≤ R →
      DifferentiableAt ℝ (fieldOfDensity ρ) x ∧
      ‖fderiv ℝ (fieldOfDensity ρ) x‖ ≤
        C * ((1 + Real.log (R / d)) * S + d * L + R ^ (-3 : ℤ) * ∫ y, |ρ y|) := by
  obtain ⟨C₀, hC₀, H⟩ := Analytic.field_derivative_lipschitz
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro ρ M R₀ L S x d R hρ hM hs hL hS hd hdR
  set p : Space → ℝ := fun y => max (ρ y) 0 with hp
  set n : Space → ℝ := fun y => max (-ρ y) 0 with hn
  have hpc : Continuous p := hρ.max continuous_const
  have hnc : Continuous n := hρ.neg.max continuous_const
  have hp0 : ∀ y, 0 ≤ p y := fun y => le_max_right _ _
  have hn0 : ∀ y, 0 ≤ n y := fun y => le_max_right _ _
  have hpn : ∀ y, ρ y = p y - n y := fun y => by
    simp only [hp, hn]
    rcases le_total 0 (ρ y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hpn' : ∀ y, p y + n y = |ρ y| := fun y => by
    simp only [hp, hn]
    rcases le_total 0 (ρ y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  have hpa : ∀ y, |p y| ≤ |ρ y| := fun y => by
    rw [abs_of_nonneg (hp0 y)]; have := hpn' y; linarith [hn0 y]
  have hna : ∀ y, |n y| ≤ |ρ y| := fun y => by
    rw [abs_of_nonneg (hn0 y)]; have := hpn' y; linarith [hp0 y]
  have hps : ∀ y, p y ≠ 0 → ‖y‖ < R₀ := fun y hy => hs y fun h0 => hy (by simp [hp, h0])
  have hns : ∀ y, n y ≠ 0 → ‖y‖ < R₀ := fun y hy => hs y fun h0 => hy (by simp [hn, h0])
  have hpL : ∀ y y', |p y - p y'| ≤ L * ‖y - y'‖ := fun y y' =>
    (abs_max_sub_max_le_abs _ _ _).trans (hL y y')
  have hnL : ∀ y y', |n y - n y'| ≤ L * ‖y - y'‖ := fun y y' => by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show -ρ y - -ρ y' = -(ρ y - ρ y') by ring, abs_neg]; exact hL y y'
  have hpi := integrable_of_bounded_support hpc hps
  have hni := integrable_of_bounded_support hnc hns
  have hpS : ∀ y, ‖y - x‖ ≤ R → p y ≤ S := fun y hy =>
    (le_abs_self _).trans ((hpa y).trans (hS y hy))
  have hnS : ∀ y, ‖y - x‖ ≤ R → n y ≤ S := fun y hy =>
    (le_abs_self _).trans ((hna y).trans (hS y hy))
  obtain ⟨hpd, hpb⟩ := H p S L x d R hp0 hpi hpL hpS hd hdR
  obtain ⟨hnd, hnb⟩ := H n S L x d R hn0 hni hnL hnS hd hdR
  -- the field of `ρ` is the difference of the fields of `p` and `n`
  have hfield : fieldOfDensity ρ = fun x' => (∫ y, p y • coulombForce (x' - y)) -
      ∫ y, n y • coulombForce (x' - y) := by
    funext x'
    have hpM : ∀ y, |p y| ≤ M := fun y => (hpa y).trans (hM y)
    have hnM : ∀ y, |n y| ≤ M := fun y => (hna y).trans (hM y)
    rw [field_sub (field_bound hpc.aestronglyMeasurable hpM hps x').1
      (field_bound hnc.aestronglyMeasurable hnM hns x').1]
    simp only [fieldOfDensity, ← hpn]
  have hdiff : DifferentiableAt ℝ (fieldOfDensity ρ) x := by rw [hfield]; exact hpd.sub hnd
  refine ⟨hdiff, ?_⟩
  rw [hfield, fderiv_fun_sub hpd hnd]
  have hR : 0 < R := hd.trans_le hdR
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS x (by simp [hR.le]))
  have hL0 : 0 ≤ L := Analytic.lipschitz_nonneg hL
  have hlog : 0 ≤ Real.log (R / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hR3 : 0 ≤ R ^ (-3 : ℤ) := zpow_nonneg hR.le _
  have hI : (∫ y, p y) + ∫ y, n y = ∫ y, |ρ y| := by
    rw [← integral_add hpi hni]; simp only [hpn']
  have hIp : 0 ≤ ∫ y, p y := integral_nonneg hp0
  have hIn : 0 ≤ ∫ y, n y := integral_nonneg hn0
  calc ‖fderiv ℝ (fun x' => ∫ y, p y • coulombForce (x' - y)) x -
        fderiv ℝ (fun x' => ∫ y, n y • coulombForce (x' - y)) x‖
      ≤ ‖fderiv ℝ (fun x' => ∫ y, p y • coulombForce (x' - y)) x‖ +
        ‖fderiv ℝ (fun x' => ∫ y, n y • coulombForce (x' - y)) x‖ := norm_sub_le _ _
    _ ≤ C₀ * ((1 + Real.log (R / d)) * S + d * L + R ^ (-3 : ℤ) * ∫ y, p y) +
        C₀ * ((1 + Real.log (R / d)) * S + d * L + R ^ (-3 : ℤ) * ∫ y, n y) := add_le_add hpb hnb
    _ = C₀ * (2 * ((1 + Real.log (R / d)) * S + d * L) + R ^ (-3 : ℤ) * ∫ y, |ρ y|) := by
        rw [← hI]; ring
    _ ≤ 2 * C₀ * ((1 + Real.log (R / d)) * S + d * L + R ^ (-3 : ℤ) * ∫ y, |ρ y|) := by
        have hIa : 0 ≤ ∫ y, |ρ y| := integral_nonneg fun y => abs_nonneg _
        have h1 : 0 ≤ (1 + Real.log (R / d)) * S + d * L := by positivity
        have h2 : 0 ≤ R ^ (-3 : ℤ) * ∫ y, |ρ y| := mul_nonneg hR3 hIa
        nlinarith

/-! ### Bounded `C¹` densities: support of the derivatives and `D_x E` -/

section Bounded

variable {u : ℝ → Phase → ℝ} {T R : ℝ}

theorem isC1Bounded_mono_time (h : IsC1Bounded u T R) {T' : ℝ} (hT' : T' ≤ T) :
    IsC1Bounded u T' R :=
  ⟨h.1, fun t ht => h.2 t ⟨ht.1, ht.2.trans hT'⟩⟩

/-- The joint derivative vanishes outside the support ball, on `[0, T]` (support known on
`[0, T + 1]`, so that the time derivative at `t = T` is also covered). -/
theorem fderivWithin_eq_zero_of_norm_gt (h : IsC1Bounded u (T + 1) R) {t : ℝ}
    (ht : t ∈ Icc 0 T) {z : Phase} (hz : 2 * R < ‖z‖) :
    fderivWithin ℝ (fun p : ℝ × Phase => u p.1 p.2) (Ici 0 ×ˢ univ) (t, z) = 0 := by
  have hmem : (t, z) ∈ (Ici (0 : ℝ) ×ˢ (univ : Set Phase)) := ⟨ht.1, trivial⟩
  have hopen : IsOpen {p : ℝ × Phase | p.1 < T + 1 ∧ 2 * R < ‖p.2‖} :=
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
  have hev : (fun p : ℝ × Phase => u p.1 p.2) =ᶠ[𝓝[Ici 0 ×ˢ univ] (t, z)] fun _ => (0 : ℝ) := by
    filter_upwards [inter_mem_nhdsWithin _
      (hopen.mem_nhds (show (t, z).1 < T + 1 ∧ 2 * R < ‖(t, z).2‖ from
        ⟨by linarith [ht.2], hz⟩))] with p hp
    exact h.eq_zero_of_norm_gt ⟨hp.1.1, hp.2.1.le⟩ hp.2.2
  have h0 : u t z = 0 := h.eq_zero_of_norm_gt ⟨ht.1, by linarith [ht.2]⟩ hz
  have hd : HasFDerivWithinAt (fun p : ℝ × Phase => u p.1 p.2) (0 : ℝ × Phase →L[ℝ] ℝ)
      (Ici 0 ×ˢ univ) (t, z) :=
    (hasFDerivWithinAt_const _ _ _).congr_of_eventuallyEq hev h0
  exact hd.fderivWithin (Analytic.uniqueDiffOn_halfSpace _ hmem)

theorem integral_abs_density_le (h : IsC1Bounded u T R) {M : ℝ}
    (hM : ∀ t ∈ Icc 0 T, ∀ z, |u t z| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ y, |spatialDensity u t y| ≤ M * cBallVol R * cBallVol R := by
  have := abs_integral_le_of_support (g := fun y => |spatialDensity u t y|)
    (η := M * cBallVol R) (R := R) (fun y => by rw [abs_abs]; exact h.density_bound hM ht y)
    (fun y hy => h.density_support ht fun h0 => hy (by simp [h0]))
  exact (le_abs_self _).trans this

/-- **`D_x E`**: exists, jointly continuous, bounded, and uniformly continuous in space uniformly
on `[0, T]`. -/
theorem fieldDeriv_regularity (h : IsC1Bounded u T R) (hT : 0 ≤ T) :
    ∃ DE : ℝ → Space → Space →L[ℝ] Space,
      (∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (coulombField u t) (DE t x) x) ∧
      ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ) ∧
      (∃ M, ∀ t ∈ Icc 0 T, ∀ x, ‖DE t x‖ ≤ M) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE t x - DE t x'‖ < ε := by
  obtain ⟨DE, hDE, hDEc⟩ := h.fieldC1 hT
  obtain ⟨C, hC0, HC⟩ := exists_fderiv_field_bound
  obtain ⟨Mu, hMu0, hMu⟩ := h.exists_bound
  obtain ⟨Λu, hΛu0, hΛu⟩ := h.exists_lipschitz
  have hV := cBallVol_nonneg R
  set M := Mu * cBallVol R with hMdef
  set Λ := Λu * cBallVol R with hΛdef
  set I := M * cBallVol R with hIdef
  have hM0 : 0 ≤ M := mul_nonneg hMu0 hV
  have hΛ0 : 0 ≤ Λ := mul_nonneg hΛu0 hV
  have hI0 : 0 ≤ I := mul_nonneg hM0 hV
  have key : ∀ t ∈ Icc 0 T, ∀ x S d r, (∀ y, ‖y - x‖ ≤ r → |spatialDensity u t y| ≤ S) →
      0 < d → d ≤ r →
      ‖DE t x‖ ≤ C * ((1 + Real.log (r / d)) * S + d * Λ + r ^ (-3 : ℤ) * I) := by
    intro t ht x S d r hS hd hdr
    obtain ⟨-, hb⟩ := HC (spatialDensity u t) M (R + 1) Λ S x d r (h.continuous_density ht)
      (h.density_bound hMu ht) (fun y hy => by linarith [h.density_support ht hy])
      (h.density_lipschitz hΛu ht) hS hd hdr
    have he : fderiv ℝ (fieldOfDensity (spatialDensity u t)) x = DE t x := (hDE t ht x).fderiv
    rw [he] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have hr : 0 < r := hd.trans_le hdr
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_abs_density_le h hMu ht)
      (zpow_nonneg hr.le _))
  -- bound
  have hbound : ∀ t ∈ Icc 0 T, ∀ x, ‖DE t x‖ ≤ C * (M + Λ + I) := by
    intro t ht x
    have := key t ht x M 1 1 (fun y _ => h.density_bound hMu ht y) one_pos le_rfl
    simpa using this
  -- decay far from the support
  have hdecay : ∀ t ∈ Icc 0 T, ∀ r, 1 ≤ r → ∀ x, R + 1 + r ≤ ‖x‖ →
      ‖DE t x‖ ≤ C * (Λ + I) * r⁻¹ := by
    intro t ht r hr x hx
    have hr0 : 0 < r := by linarith
    have hS : ∀ y, ‖y - x‖ ≤ r → |spatialDensity u t y| ≤ 0 := by
      intro y hy
      by_contra hne
      have hne' : spatialDensity u t y ≠ 0 := fun h0 => hne (by simp [h0])
      have h1 := h.density_support ht hne'
      have h2 : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
        have := norm_sub_le y (y - x); simpa using this
      linarith
    have hd : r⁻¹ ≤ r := by
      rw [inv_le_iff_one_le_mul₀ hr0]; nlinarith
    have := key t ht x 0 r⁻¹ r hS (inv_pos.2 hr0) hd
    have h3 : r ^ (-3 : ℤ) ≤ r⁻¹ := by
      rw [zpow_neg]
      refine inv_anti₀ hr0 ?_
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
      nlinarith [mul_nonneg (mul_nonneg hr0.le (sub_nonneg.2 hr)) (by linarith : (0 : ℝ) ≤ r + 1)]
    calc ‖DE t x‖ ≤ C * ((1 + Real.log (r / r⁻¹)) * 0 + r⁻¹ * Λ + r ^ (-3 : ℤ) * I) := this
      _ ≤ C * (r⁻¹ * Λ + r⁻¹ * I) := by
          rw [mul_zero, zero_add]
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right h3 hI0)) hC0
      _ = C * (Λ + I) * r⁻¹ := by ring
  refine ⟨DE, hDE, hDEc, ⟨_, hbound⟩, fun ε hε => ?_⟩
  -- uniform continuity: compact part plus decay
  set A := C * (Λ + I) with hA
  have hA0 : 0 ≤ A := mul_nonneg hC0 (add_nonneg hΛ0 hI0)
  set r := 2 * A / ε + 1 with hr
  have hr1 : 1 ≤ r := by have : 0 ≤ 2 * A / ε := by positivity
                         linarith
  have hr0 : 0 < r := by linarith
  have hsmall : A * r⁻¹ < ε / 2 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hr0, hr]
    have : ε / 2 * (2 * A / ε + 1) = A + ε / 2 := by field_simp
    rw [this]; linarith
  set K : Set (ℝ × Space) := Icc 0 T ×ˢ closedBall (0 : Space) (R + 1 + r + 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hUC := hK.uniformContinuousOn_of_continuous
    (hDEc.mono (prod_mono subset_rfl (subset_univ _)))
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.uniformContinuousOn_iff.1 hUC ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun t ht x x' hxx' => ?_⟩
  have hd1 : dist x x' < 1 := hxx'.trans_le (min_le_right _ _)
  have hdδ : dist x x' < δ₀ := hxx'.trans_le (min_le_left _ _)
  have hn1 : ‖x‖ ≤ ‖x'‖ + dist x x' := by
    rw [dist_eq_norm]; have := norm_sub_norm_le x x'; linarith
  have hn2 : ‖x'‖ ≤ ‖x‖ + dist x x' := by
    rw [dist_eq_norm, norm_sub_rev]; have := norm_sub_norm_le x' x; linarith
  by_cases hin : ‖x‖ ≤ R + 1 + r + 1 ∧ ‖x'‖ ≤ R + 1 + r + 1
  · have := hδ₀' (t, x) ⟨ht, mem_closedBall_zero_iff.2 hin.1⟩ (t, x')
      ⟨ht, mem_closedBall_zero_iff.2 hin.2⟩ (by
        rw [Prod.dist_eq, dist_self]; simpa using hdδ)
    rwa [dist_eq_norm] at this
  · have hfar : R + 1 + r ≤ ‖x‖ ∧ R + 1 + r ≤ ‖x'‖ := by
      rcases not_and_or.1 hin with h1 | h1 <;> rw [not_le] at h1 <;> constructor <;> linarith
    have e1 := hdecay t ht r hr1 x hfar.1
    have e2 := hdecay t ht r hr1 x' hfar.2
    calc ‖DE t x - DE t x'‖ ≤ ‖DE t x‖ + ‖DE t x'‖ := norm_sub_le _ _
      _ ≤ A * r⁻¹ + A * r⁻¹ := add_le_add e1 e2
      _ < ε := by linarith

end Bounded

/-! ### The time derivative of the field -/

section TimeDeriv

variable {u : ℝ → Phase → ℝ} {T R : ℝ}

/-- `∂_t ρ(t, y) = ∫ ∂_t f(t, y, v) dv`. -/
noncomputable def densityTimeDeriv (u : ℝ → Phase → ℝ) (t : ℝ) (y : Space) : ℝ :=
  ∫ v, Analytic.tderiv u t (phase y v)

/-- `∂_t E(t, x) = ∫ ∂_t ρ(t, y) K(x - y) dy`. -/
noncomputable def fieldTimeDeriv (u : ℝ → Phase → ℝ) (t : ℝ) (x : Space) : Space :=
  ∫ y, densityTimeDeriv u t y • coulombForce (x - y)

theorem continuousOn_tderiv_time
    (hu : ContDiffOn ℝ 1 (fun p : ℝ × Phase => u p.1 p.2) (Ici 0 ×ˢ univ)) {a b : ℝ} (ha : 0 ≤ a)
    (z : Phase) : ContinuousOn (fun τ => Analytic.tderiv u τ z) (Icc a b) := by
  have hmaps : MapsTo (fun τ : ℝ => (τ, z)) (Icc a b) Analytic.halfSpace :=
    fun τ hτ => ⟨le_trans ha hτ.1, mem_univ _⟩
  exact ((Analytic.continuousOn_jointDeriv hu).comp
    (continuous_id.prodMk continuous_const).continuousOn hmaps).clm_apply continuousOn_const

theorem continuous_tderiv_slice
    (hu : ContDiffOn ℝ 1 (fun p : ℝ × Phase => u p.1 p.2) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (Analytic.tderiv u t) := by
  have hmaps : MapsTo (fun z : Phase => (t, z)) univ Analytic.halfSpace :=
    fun z _ => ⟨ht, mem_univ _⟩
  have := ((Analytic.continuousOn_jointDeriv hu).comp
    (continuous_const.prodMk continuous_id).continuousOn hmaps).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : Phase))))
  exact continuousOn_univ.1 this

theorem tderiv_eq_zero_of_norm_gt' (h : IsC1Bounded u T R) (hpde : Analytic.VlasovEqOn 1 u T)
    {t : ℝ} (ht : t ∈ Icc 0 T) {z : Phase} (hz : 2 * R < ‖z‖) : Analytic.tderiv u t z = 0 :=
  Analytic.tderiv_eq_zero_of_norm_gt h.toAnalytic hpde ht hz

/-- `∂_t f` is uniformly continuous in time, uniformly in phase space, on `[0, T]`. -/
theorem tderiv_uniform_time (h : IsC1Bounded u T R) (hpde : Analytic.VlasovEqOn 1 u T) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, |t - t'| < δ → ∀ z,
      |Analytic.tderiv u t z - Analytic.tderiv u t' z| < ε := by
  intro ε hε
  set K : Set (ℝ × Phase) := Icc 0 T ×ˢ closedBall (0 : Phase) (2 * R)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKs : K ⊆ Analytic.halfSpace := fun p hp => ⟨hp.1.1, mem_univ _⟩
  have hc : ContinuousOn (fun p : ℝ × Phase => Analytic.tderiv u p.1 p.2) K :=
    ((Analytic.continuousOn_jointDeriv h.contDiffOn).mono hKs).clm_apply continuousOn_const
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ, hδ, fun t ht t' ht' htt' z => ?_⟩
  by_cases hz : ‖z‖ ≤ 2 * R
  · have hz' : z ∈ closedBall (0 : Phase) (2 * R) := mem_closedBall_zero_iff.2 hz
    have := hδ' (t, z) ⟨ht, hz'⟩ (t', z) ⟨ht', hz'⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq]; simpa using htt')
    rwa [Real.dist_eq] at this
  · rw [not_le] at hz
    rw [tderiv_eq_zero_of_norm_gt' h hpde ht hz, tderiv_eq_zero_of_norm_gt' h hpde ht' hz,
      sub_zero, abs_zero]
    exact hε

/-- First-order Taylor bound in time for `f`, uniform in phase space. -/
theorem taylor_time (h : IsC1Bounded u T R) {ε δ : ℝ}
    (hδ' : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, |t - t'| < δ → ∀ z,
      |Analytic.tderiv u t z - Analytic.tderiv u t' z| < ε)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : |s - t| < δ) (z : Phase) :
    |u s z - u t z - (s - t) * Analytic.tderiv u t z| ≤ ε * |s - t| := by
  have hu := h.contDiffOn
  have hI : u s z - u t z = ∫ τ in t..s, Analytic.tderiv u τ z := by
    rcases le_total t s with hts | hts
    · exact Analytic.sub_eq_integral_tderiv hu ht.1 hts z
    · rw [intervalIntegral.integral_symm, ← Analytic.sub_eq_integral_tderiv hu hs.1 hts z]; ring
  have hsub : ∀ τ ∈ uIcc t s, τ ∈ Icc 0 T := fun τ hτ => by
    rcases le_total t s with hts | hts
    · rw [uIcc_of_le hts] at hτ; exact ⟨ht.1.trans hτ.1, hτ.2.trans hs.2⟩
    · rw [uIcc_of_ge hts] at hτ; exact ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩
  have hcont : ContinuousOn (fun τ => Analytic.tderiv u τ z) (uIcc t s) := by
    have := continuousOn_tderiv_time hu (le_min ht.1 hs.1) (b := max t s) z
    exact this.mono (fun τ hτ => hτ)
  have hint : IntervalIntegrable (fun τ => Analytic.tderiv u τ z) volume t s :=
    hcont.intervalIntegrable
  have he : u s z - u t z - (s - t) * Analytic.tderiv u t z =
      ∫ τ in t..s, (Analytic.tderiv u τ z - Analytic.tderiv u t z) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
      hI, smul_eq_mul]
  rw [he, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
  have hτ' : τ ∈ uIcc t s := uIoc_subset_uIcc hτ
  have hτt : |τ - t| < δ := by
    refine lt_of_le_of_lt ?_ hst
    rcases le_total t s with hts | hts
    · rw [uIcc_of_le hts] at hτ'
      rw [abs_of_nonneg (by linarith [hτ'.1]), abs_of_nonneg (by linarith)]; linarith [hτ'.2]
    · rw [uIcc_of_ge hts] at hτ'
      rw [abs_of_nonpos (by linarith [hτ'.2]), abs_of_nonpos (by linarith)]; linarith [hτ'.1]
  rw [Real.norm_eq_abs]
  exact (hδ' τ (hsub τ hτ') t ht hτt z).le

section Density

variable (h : IsC1Bounded u T R) (hpde : Analytic.VlasovEqOn 1 u T)
include h hpde

theorem integrable_tderiv_slice {t : ℝ} (ht : t ∈ Icc 0 T) (y : Space) :
    Integrable fun v => Analytic.tderiv u t (phase y v) := by
  refine ((continuous_tderiv_slice h.contDiffOn ht.1).comp
    (phaseL.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Space) (2 * R)) fun v hv => ?_)
  rw [mem_closedBall_zero_iff, not_le] at hv
  exact tderiv_eq_zero_of_norm_gt' h hpde ht (hv.trans_le (norm_vel_le (phase y v)))

theorem densityTimeDeriv_support {t : ℝ} (ht : t ∈ Icc 0 T) {y : Space}
    (hy : densityTimeDeriv u t y ≠ 0) : ‖y‖ ≤ 2 * R := by
  by_contra hlt
  rw [not_le] at hlt
  apply hy
  unfold densityTimeDeriv
  have : (fun v => Analytic.tderiv u t (phase y v)) = fun _ => 0 := by
    funext v
    exact tderiv_eq_zero_of_norm_gt' h hpde ht (hlt.trans_le (norm_pos_le (phase y v)))
  rw [this, integral_zero]

theorem densityTimeDeriv_bound {C : ℝ} (hC : ∀ t ∈ Icc 0 T, ∀ z, |Analytic.tderiv u t z| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) (y : Space) : |densityTimeDeriv u t y| ≤ C * cBallVol (2 * R) :=
  abs_integral_le_of_support (fun _ => hC t ht _) fun v hv => by
    by_contra hlt
    rw [not_le] at hlt
    exact hv (tderiv_eq_zero_of_norm_gt' h hpde ht (hlt.trans_le (norm_vel_le (phase y v))))

omit hpde in
theorem stronglyMeasurable_densityTimeDeriv {t : ℝ} (ht : t ∈ Icc 0 T) :
    StronglyMeasurable (densityTimeDeriv u t) := by
  have hc : Continuous (uncurry fun (y v : Space) => Analytic.tderiv u t (phase y v)) :=
    (continuous_tderiv_slice h.contDiffOn ht.1).comp
      (phaseL.continuous.comp (continuous_fst.prodMk continuous_snd))
  exact hc.stronglyMeasurable.integral_prod_right

/-- Taylor bound for the density, uniform in space. -/
theorem density_taylor_time {ε δ : ℝ}
    (hδ' : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, |t - t'| < δ → ∀ z,
      |Analytic.tderiv u t z - Analytic.tderiv u t' z| < ε)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : |s - t| < δ) (y : Space) :
    |spatialDensity u s y - spatialDensity u t y - (s - t) * densityTimeDeriv u t y| ≤
      ε * |s - t| * cBallVol (2 * R) := by
  unfold spatialDensity densityTimeDeriv
  have hF : Integrable fun v => u s (phase y v) - u t (phase y v) :=
    (h.integrable_slice hs y).sub (h.integrable_slice ht y)
  have hG : Integrable fun v => (s - t) * Analytic.tderiv u t (phase y v) :=
    (integrable_tderiv_slice h hpde ht y).const_mul (s - t)
  rw [← integral_const_mul, ← integral_sub (h.integrable_slice hs y) (h.integrable_slice ht y),
    ← integral_sub hF hG]
  refine abs_integral_le_of_support (fun v => taylor_time h hδ' hs ht hst _) fun v hv => ?_
  by_contra hlt
  rw [not_le] at hlt
  apply hv
  have e1 : u s (phase y v) = 0 := by
    by_contra hne; have := (h.support s hs y v hne).2; linarith [norm_nonneg v]
  have e2 : u t (phase y v) = 0 := by
    by_contra hne; have := (h.support t ht y v hne).2; linarith [norm_nonneg v]
  have e3 := tderiv_eq_zero_of_norm_gt' h hpde ht (hlt.trans_le (norm_vel_le (phase y v)))
  simp only [e1, e2, e3, mul_zero, sub_zero]

end Density

/-- **`∂_t E`** exists as a derivative within `[0, ∞)` (two-sided for `t > 0`), given the support
bound on `[0, T + 1]` and the equation there. -/
theorem hasDerivWithinAt_field_time (h : IsC1Bounded u (T + 1) R)
    (hpde : Analytic.VlasovEqOn 1 u (T + 1)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space) :
    HasDerivWithinAt (fun s => coulombField u s x) (fieldTimeDeriv u t x) (Ici 0) t := by
  have ht1 : t ∈ Icc 0 (T + 1) := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨Cd, hCd⟩ := Analytic.exists_tderiv_bound h.toAnalytic hpde
  have hV := cBallVol_nonneg (2 * R)
  have hKc := kernelConst_nonneg (2 * R + 1)
  have hmem : Icc 0 (T + 1) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith [ht.2]))
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  set B := cBallVol (2 * R) * kernelConst (2 * R + 1) with hB
  obtain ⟨δ, hδ, hδ'⟩ := tderiv_uniform_time h hpde (c / (B + 1)) (by positivity)
  have hball : ball t δ ∈ 𝓝[Icc 0 (T + 1)] t := nhdsWithin_le_nhds (ball_mem_nhds t hδ)
  filter_upwards [self_mem_nhdsWithin, hball] with s hs hsb
  have hst : |s - t| < δ := by rwa [mem_ball, Real.dist_eq] at hsb
  -- integrability of the three pieces
  obtain ⟨Mu, -, hMu⟩ := h.exists_bound
  have hsupp : ∀ r ∈ Icc 0 (T + 1), ∀ y, spatialDensity u r y ≠ 0 → ‖y‖ < 2 * R + 1 := by
    intro r hr y hy
    have h1 := h.density_support hr hy
    have : 0 ≤ R := by
      by_contra hR; rw [not_le] at hR
      exact hy (by
        unfold spatialDensity
        have : (fun v => u r (phase y v)) = fun _ => 0 := by
          funext v; by_contra hne; have := (h.support r hr y v hne).2
          linarith [norm_nonneg v]
        rw [this, integral_zero])
    linarith
  have hIs := (field_bound (h.continuous_density hs).aestronglyMeasurable
    (h.density_bound hMu hs) (hsupp s hs) x).1
  have hIt := (field_bound (h.continuous_density ht1).aestronglyMeasurable
    (h.density_bound hMu ht1) (hsupp t ht1) x).1
  have hdsupp : ∀ y, densityTimeDeriv u t y ≠ 0 → ‖y‖ < 2 * R + 1 := fun y hy => by
    linarith [densityTimeDeriv_support h hpde ht1 hy]
  have hId := (field_bound (stronglyMeasurable_densityTimeDeriv h ht1).aestronglyMeasurable
    (densityTimeDeriv_bound h hpde hCd ht1) hdsupp x).1
  have heq : coulombField u s x - coulombField u t x - (s - t) • fieldTimeDeriv u t x =
      ∫ y, (spatialDensity u s y - spatialDensity u t y - (s - t) * densityTimeDeriv u t y) •
        coulombForce (x - y) := by
    unfold coulombField fieldTimeDeriv
    have hF : Integrable fun y => spatialDensity u s y • coulombForce (x - y) -
        spatialDensity u t y • coulombForce (x - y) := hIs.sub hIt
    have hG : Integrable fun y => (s - t) • (densityTimeDeriv u t y • coulombForce (x - y)) :=
      hId.smul (s - t)
    rw [← integral_smul, ← integral_sub hIs hIt, ← integral_sub hF hG]
    congr 1; funext y
    simp only [sub_smul, mul_smul]
  rw [heq, Real.norm_eq_abs]
  have hg : ∀ y, |spatialDensity u s y - spatialDensity u t y - (s - t) * densityTimeDeriv u t y|
      ≤ c / (B + 1) * |s - t| * cBallVol (2 * R) :=
    density_taylor_time h hpde hδ' hs ht1 hst
  have hgs : ∀ y, spatialDensity u s y - spatialDensity u t y - (s - t) * densityTimeDeriv u t y
      ≠ 0 → ‖y‖ < 2 * R + 1 := by
    intro y hy
    by_contra hlt
    apply hy
    have e1 : spatialDensity u s y = 0 := by
      by_contra hne; exact hlt (hsupp s hs y hne)
    have e2 : spatialDensity u t y = 0 := by
      by_contra hne; exact hlt (hsupp t ht1 y hne)
    have e3 : densityTimeDeriv u t y = 0 := by
      by_contra hne; exact hlt (hdsupp y hne)
    rw [e1, e2, e3]; ring
  have hmeas : AEStronglyMeasurable (fun y => spatialDensity u s y - spatialDensity u t y -
      (s - t) * densityTimeDeriv u t y) := by
    exact (((h.continuous_density hs).sub (h.continuous_density ht1)).aestronglyMeasurable.sub
      ((stronglyMeasurable_densityTimeDeriv h ht1).aestronglyMeasurable.const_mul _))
  have := (field_bound hmeas hg hgs x).2
  calc _ ≤ c / (B + 1) * |s - t| * cBallVol (2 * R) * kernelConst (2 * R + 1) := this
    _ = c * |s - t| * (B / (B + 1)) := by rw [hB]; field_simp
    _ ≤ c * |s - t| * 1 := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = c * |s - t| := mul_one _

/-- **`∂_t E` is bounded** on `[0, T] × ℝ³`. -/
theorem fieldTimeDeriv_bound (h : IsC1Bounded u (T + 1) R)
    (hpde : Analytic.VlasovEqOn 1 u (T + 1)) :
    ∃ M, ∀ t ∈ Icc 0 T, ∀ x, ‖fieldTimeDeriv u t x‖ ≤ M := by
  obtain ⟨Cd, hCd⟩ := Analytic.exists_tderiv_bound h.toAnalytic hpde
  refine ⟨Cd * cBallVol (2 * R) * kernelConst (2 * R + 1), fun t ht x => ?_⟩
  have ht1 : t ∈ Icc 0 (T + 1) := ⟨ht.1, by linarith [ht.2]⟩
  exact (field_bound (stronglyMeasurable_densityTimeDeriv h ht1).aestronglyMeasurable
    (densityTimeDeriv_bound h hpde hCd ht1)
    (fun y hy => by linarith [densityTimeDeriv_support h hpde ht1 hy]) x).2

end TimeDeriv

/-! ### Main export: `vp_regularity` -/

section VP

variable {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}

/-- The support bound of the frozen interface, as the classical-lane `IsC1Bounded` on `[0, T]`
with a nonnegative radius. -/
theorem exists_isC1Bounded (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) (T : ℝ) : ∃ R, 0 ≤ R ∧ IsC1Bounded f T R := by
  obtain ⟨R, hR⟩ := hfs T
  refine ⟨max R 0, le_max_right _ _, hf.1, fun t ht x v hne => ?_⟩
  obtain ⟨h1, h2⟩ := hR t ht x v hne
  exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩

/-- The equation conjunct of the frozen interface, in the analytic lane's `VlasovEqOn` form. -/
theorem vlasovEqOn (hf : IsC1VlasovPoissonSolution 1 f₀ f) (T : ℝ) :
    Analytic.VlasovEqOn 1 f T :=
  fun t ht x v => hf.2.2.2.2 t ht.1 x v

/-- **Regularity of the Vlasov field** (supporting estimate `vp_regularity`, manuscript the corresponding source passage). For a `C¹`
VP solution (`c = 1`) with locally bounded support and any horizon `T ≥ 0`:
1. `f` and its first derivatives have a common compact support on `[0, T]`;
2. `E = K * ρ` is bounded on `[0, T] × ℝ³`;
3. `D_x E` exists, is jointly continuous and bounded, and is uniformly continuous in space,
   uniformly on `[0, T]`;
4. `∂_t E` exists (derivative within `[0, ∞)`) and is bounded on `[0, T] × ℝ³`. -/
theorem vp_regularity {T : ℝ} (hT : 0 ≤ T) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) :
    (∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ z : Phase, R < ‖z‖ →
        f t z = 0 ∧ fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) (Ici 0 ×ˢ univ) (t, z) = 0) ∧
    (∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖coulombField f t x‖ ≤ M) ∧
    (∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (coulombField f t) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ) ∧
        (∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖DE t x‖ ≤ M) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE t x - DE t x'‖ < ε) ∧
    (∃ dE : ℝ → Space → Space,
        (∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => coulombField f s x) (dE t x) (Ici 0) t) ∧
        ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖dE t x‖ ≤ M) := by
  obtain ⟨R₁, -, hB1⟩ := exists_isC1Bounded hf hfs (T + 1)
  have hB := isC1Bounded_mono_time hB1 (by linarith : T ≤ T + 1)
  obtain ⟨Mu, -, hMu⟩ := hB.exists_bound
  refine ⟨⟨2 * R₁, fun t ht z hz => ⟨hB.eq_zero_of_norm_gt ht hz,
      fderivWithin_eq_zero_of_norm_gt hB1 ht hz⟩⟩,
    ⟨Mu * cBallVol R₁ * kernelConst (R₁ + 1), fun t ht x =>
      (field_bound (hB.continuous_density ht).aestronglyMeasurable (hB.density_bound hMu ht)
        (fun y hy => by linarith [hB.density_support ht hy]) x).2⟩,
    fieldDeriv_regularity hB hT,
    ⟨fieldTimeDeriv f, fun t ht x => hasDerivWithinAt_field_time hB1 (vlasovEqOn hf _) ht x,
      fieldTimeDeriv_bound hB1 (vlasovEqOn hf _)⟩⟩

/-- `E` is Lipschitz in space, uniformly on `[0, T]`. -/
theorem coulombField_lipschitz_space (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) (T : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ x x', ‖coulombField f t x - coulombField f t x'‖ ≤ L * ‖x - x'‖ := by
  obtain ⟨R, -, hB⟩ := exists_isC1Bounded hf hfs T
  exact hB.exists_field_lipschitz

/-- `E` is Lipschitz in time, uniformly in space, on `[0, T]` (the bounded `∂_t E`). -/
theorem coulombField_lipschitz_time {T : ℝ} (hT : 0 ≤ T) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x,
      ‖coulombField f s x - coulombField f t x‖ ≤ M * |s - t| := by
  obtain ⟨-, -, -, dE, hdE, M, hM⟩ := vp_regularity hT hf hfs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩ 0)
  refine ⟨M, hM0, fun s hs t ht x => ?_⟩
  have := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => coulombField f r x) (f' := fun r => dE r x)
    (fun r hr => (hdE r hr x).mono Icc_subset_Ici_self) (fun r hr => hM r hr x) ht hs
  rwa [Real.norm_eq_abs] at this

end VP

end TerminalFieldCoulomb.Prescribed
