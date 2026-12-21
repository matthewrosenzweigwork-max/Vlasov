module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Impl.LaneE.X5b
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Impl.LaneI.X7gIC3Flow
public import KineticRiesz.Impl.LaneI.X7gIC3Meas
public import KineticRiesz.Impl.LaneI.X7gIC3Slice
public import KineticRiesz.Impl.LaneI.X7gIC7Interp
public import KineticRiesz.Impl.LaneI.X7gIC7Force
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# X7g IC.7a, the integrated force before the energy bound

`J_0 = ∫₀ᵇ∫ ρ |E_t| ≤ b + C ∫₀ᵇ∫ ρ^{p_*}` for a smooth solution with mass-one compactly supported data (`d ≥ 4`,
`0 < s ≤ 2`), source l.9033-9041.  Per slice: `|K_s| ≤ 1 + |y|^{-3}` and mass one (`force_slice`), Hardy-Littlewood-
Sobolev and Hölder interpolation (`kernel_interp`); then Tonelli in `(t, x)`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC7a

open MeasureTheory Set KineticRiesz
open scoped ENNReal

theorem tail_force_bound : ∀ {d : ℕ} (hd : 4 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) (hc₀ : HasCompactSupport f₀)
      {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f),
      ∫⁻ p in Set.Ioo (0 : ℝ) b ×ˢ (Set.univ : Set (Pos d)),
        ENNReal.ofReal (spatialDensity (f p.1) p.2 * ‖rieszFieldSmooth s (f p.1) p.2‖) ≤
      ENNReal.ofReal b + ENNReal.ofReal C *
        ∫⁻ p in Set.Ioo (0 : ℝ) b ×ˢ (Set.univ : Set (Pos d)),
          ENNReal.ofReal (spatialDensity (f p.1) p.2 ^ (((d : ℝ) + 3) / d)) := by
  intro d hd s hs0 hs2
  obtain ⟨C, hC, hK⟩ := KineticRiesz.Impl.LaneI.X7gIC7Interp.kernel_interp hd
  refine ⟨C, hC, ?_⟩
  intro f₀ hp hc₀ b hb f hf
  have hd' : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsd : s + 1 < d := by linarith
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  obtain ⟨hf0, -, hmass0⟩ := hp
  obtain ⟨Φ, hΦ⟩ := KineticRiesz.Impl.LaneE.X5b.exists_charFlow hs hb hf
  obtain ⟨R, C₀, hR0, hC0, hnn, hsupp, hbd, hpush⟩ :=
    KineticRiesz.Impl.LaneI.X7gIC3Flow.flow_facts hs hf0 hc₀ hb hf hΦ
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  -- the slice package
  have hslice : ∀ t ∈ Icc (0 : ℝ) b, ContDiff ℝ 1 (spatialDensity (f t)) ∧
      HasCompactSupport (spatialDensity (f t)) ∧ (∀ x, 0 ≤ spatialDensity (f t) x) ∧
      ∫⁻ x, ENNReal.ofReal (spatialDensity (f t) x) = 1 := by
    intro t ht
    have hφs := KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht hf'.smooth
    obtain ⟨hρ1, hρc⟩ := KineticRiesz.Impl.LaneI.X7gIC3Meas.rho_facts hφs (hnn t ht) (hsupp t ht)
      (hbd t ht)
    have hρ0 : ∀ x, 0 ≤ spatialDensity (f t) x := fun x => integral_nonneg fun v => hnn t ht (x, v)
    refine ⟨hρ1, hρc, hρ0, ?_⟩
    have hcs : HasCompactSupport (f t) :=
      KineticRiesz.Impl.LaneI.X7gIC3Slice.compactSupport_of_vanish (hsupp t ht)
    have hintφ : Integrable (f t) := hφs.continuous.integrable_of_hasCompactSupport hcs
    have hρint : Integrable (spatialDensity (f t)) :=
      hρ1.continuous.integrable_of_hasCompactSupport hρc
    have hmass : ∫ x, spatialDensity (f t) x = 1 := by
      have h1 : ∫ x, spatialDensity (f t) x = ∫ z, f t z := by
        have := integral_prod (f t) (by simpa [Measure.volume_eq_prod] using hintφ)
        rw [← Measure.volume_eq_prod] at this
        exact this.symm
      have h2 := hpush t ht (fun _ => (1 : ℝ))
      simp only [mul_one] at h2
      rw [h1, h2, hmass0]
    rw [← ofReal_integral_eq_lintegral_ofReal hρint (Filter.Eventually.of_forall hρ0), hmass,
      ENNReal.ofReal_one]
  -- the exponent
  set pe : ℝ := ((d : ℝ) + 3) / d with hpe
  -- per-slice inequality
  have hper : ∀ t ∈ Icc (0 : ℝ) b, ∫⁻ x, ENNReal.ofReal (spatialDensity (f t) x *
        ‖rieszFieldSmooth s (f t) x‖) ≤
      1 + ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (spatialDensity (f t) x ^ pe) := by
    intro t ht
    obtain ⟨hρ1, hρc, hρ0, hm⟩ := hslice t ht
    refine (KineticRiesz.Impl.LaneI.X7gIC7Force.force_slice hs0 hs2 hsd hρ1 hρc hρ0 hm).trans ?_
    exact add_le_add le_rfl (hK _ hρ0 hρ1.continuous.measurable hm)
  -- joint measurability of the extended density
  set ρe : ℝ × Pos d → ℝ := fun q => ∫ v, f (projIcc 0 b hb.le q.1 : ℝ) (q.2, v) with hρe
  have hFc : Continuous fun r : (ℝ × Pos d) × Pos d => f (projIcc 0 b hb.le r.1.1 : ℝ) (r.1.2, r.2) :=
    (KineticRiesz.Impl.LaneI.X7gIC3Flow.continuous_ext_f hb hf).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hρeM : Measurable ρe := hFc.stronglyMeasurable.integral_prod_right'.measurable
  have hρe_eq : ∀ t ∈ Icc (0 : ℝ) b, ∀ x, ρe (t, x) = spatialDensity (f t) x := by
    intro t ht x
    simp only [hρe, spatialDensity, projIcc_of_mem hb.le ht]
  have hG : Measurable fun q : ℝ × Pos d => ENNReal.ofReal (ρe q ^ pe) :=
    ENNReal.measurable_ofReal.comp (hρeM.pow_const _)
  -- reduce to the iterated integral
  have hS : MeasurableSet (Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hH : ∫⁻ p in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)),
        ENNReal.ofReal (spatialDensity (f p.1) p.2 ^ pe) =
      ∫⁻ p in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)), ENNReal.ofReal (ρe p ^ pe) :=
    setLIntegral_congr_fun hS fun p hp => by rw [hρe_eq p.1 (Ioo_subset_Icc_self hp.1) p.2]
  have hmeas : (volume : Measure (ℝ × Pos d)).restrict (Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d))) =
      (volume.restrict (Ioo (0 : ℝ) b)).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hH, hmeas]
  calc ∫⁻ p, ENNReal.ofReal (spatialDensity (f p.1) p.2 * ‖rieszFieldSmooth s (f p.1) p.2‖)
        ∂((volume.restrict (Ioo (0 : ℝ) b)).prod (volume : Measure (Pos d)))
      ≤ ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ x : Pos d, ENNReal.ofReal
          (spatialDensity (f t) x * ‖rieszFieldSmooth s (f t) x‖) := lintegral_prod_le _
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) b, (1 + ENNReal.ofReal C * ∫⁻ x : Pos d, ENNReal.ofReal (ρe (t, x) ^ pe)) := by
        refine lintegral_mono_ae ?_
        refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun t ht => ?_)
        have ht' : t ∈ Icc (0 : ℝ) b := Ioo_subset_Icc_self ht
        have e : ∫⁻ x : Pos d, ENNReal.ofReal (ρe (t, x) ^ pe) =
            ∫⁻ x : Pos d, ENNReal.ofReal (spatialDensity (f t) x ^ pe) :=
          lintegral_congr fun x => by rw [hρe_eq t ht' x]
        rw [e]
        exact hper t ht'
    _ = ENNReal.ofReal b + ENNReal.ofReal C *
          ∫⁻ p, ENNReal.ofReal (ρe p ^ pe)
            ∂((volume.restrict (Ioo (0 : ℝ) b)).prod (volume : Measure (Pos d))) := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod _ hG.aemeasurable,
          Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, one_mul]

end KineticRiesz.Impl.LaneI.X7gIC7a
