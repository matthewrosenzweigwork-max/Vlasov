module

public import KineticRiesz.Pro.ThMainMix
public import KineticRiesz.Impl.LaneE.X5dDensP
public import KineticRiesz.Impl.LaneF.RestorePotential
public import KineticRiesz.Frozen.Shared.IsRotationAdmissible
public import KineticRiesz.Frozen.Shared.EnergyCond
public import KineticRiesz.LaneG.FailureFlow
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}
open KineticRiesz.Impl.LaneE.X5d

theorem rho_bound (hf : IsRotationAdmissible s q hq f) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᵐ x : Pos d, spatialDensityL f x ≤ M := by
  obtain ⟨g, -, hg, -, hS, -⟩ := hf.2.2
  refine ⟨densPConstE g 1 0, densPConstE_ne_top hS _ _, ?_⟩
  rw [Measure.volume_eq_prod] at hg
  have hfg : ∀ᵐ x : Pos d, ∀ᵐ y, g (x,y) = f (x,y) := Measure.ae_ae_of_ae_prod hg
  filter_upwards [hfg] with x hx
  have hle := lintegral_slice_le (g := g) (F₀ := g) (Ψ := id) (P := 0)
    (c := 1) zero_le_one (fun z => by simp) (fun y => by simp) x
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hle
  filter_upwards [hx] with y hy using congrArg ENNReal.ofReal hy.symm

def error (s E : ℝ) (P : Measure (Config d N)) :=
  ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E| ∂P

theorem small_error (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsRotationAdmissible s q hq f) (he : VlasovEnergyFinite s f)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop (𝓝 0))
    (r : ℕ → Measure (Phase d)) [∀ n, IsProbabilityMeasure (r n)]
    (hr : ∀ n, ENNReal.ofReal (b n) • r n ≤ densMeas f) :
    Tendsto (fun n => ENNReal.ofReal (b n) *
      error s (vlasovEnergy s f) (Measure.pi fun _ : Fin n => r n)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hρ⟩ := rho_bound hf
  have hkin : ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(densMeas f) ≠ ⊤ := by
    rw [restore_kinetic_eq hf.1]; exact he.1.ne

  obtain ⟨G,hGm,hGi,hG⟩ : ∃ G : Phase d → ℝ≥0∞, Measurable G ∧
      ∫⁻ z, G z ∂(densMeas f) ≠ ⊤ ∧
      ∀ z w : Phase d, ENNReal.ofReal (-rieszPotential s (z.1 - w.1)) ≤ G z + G w := by
    by_cases hs' : s = 0
    · subst hs'
      exact ⟨fun z => ENNReal.ofReal (Real.log (1 + ‖z.1‖)),
        ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
          (measurable_const.add measurable_fst.norm)),
        restore_log_moment hf.1 he.2.2, restore_rieszPotential_neg_zero⟩
    · exact ⟨fun _ => 0, measurable_const, by simp,
        restore_rieszPotential_neg_pos (lt_of_le_of_ne hs0 (Ne.symm hs'))⟩
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨c,hc,h⟩ := restore_energy_small (by omega : 1 ≤ d) hf.1 hM hρ hkin
    (restore_measurable_rieszPotential s) (restore_rieszPotential_ball hd hs0 hs)
    (fun _ hR => restore_rieszPotential_far hs0 hR) hGm hGi hG (vlasovEnergy s f) hε
  filter_upwards [ht.eventually_lt_const hc] with n hn
  exact h (b n) (hb n) hn n (r n) (by infer_instance) (hr n)

theorem error_const {P : Measure (Config d N)} [IsProbabilityMeasure P]
    (s E F : ℝ) :
    error s F P ≤ error s E P + ENNReal.ofReal |E-F| := by
  calc
    _ ≤ ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E| + ENNReal.ofReal |E-F| ∂P :=
      lintegral_mono fun Z => (ENNReal.ofReal_le_ofReal (abs_sub_le _ E _)).trans
        ENNReal.ofReal_add_le
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rfl

theorem energy_blend (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsRotationAdmissible s q hq f) (he : VlasovEnergyFinite s f)
    {a : ℕ → ℝ} (ha1 : ∀ n, a n < 1) (ht : Tendsto a atTop (𝓝 1))
    {Q : (N : ℕ) → Config d N → ℝ} {P : (N : ℕ) → Measure (Config d N)}
    [∀ n, IsProbabilityMeasure (P n)]
    (r : ℕ → Measure (Phase d)) [∀ n, IsProbabilityMeasure (r n)]
    (hr : ∀ n, ENNReal.ofReal (1-a n) • r n ≤ densMeas f)
    (hQ : ∀ n, configMeas (Q n) = blend (a n) (P n) (Measure.pi fun _ => r n))
    (E : ℕ → ℝ) (hE : Tendsto E atTop (𝓝 (vlasovEnergy s f)))
    (hP : Tendsto (fun n => error s (E n) (P n)) atTop (𝓝 0)) :
    EnergyCond s f (fun n => configMeas (Q n)) := by
  have hb : Tendsto (fun n => 1 - a n) atTop (𝓝 0) := by simpa using ht.const_sub 1
  have hsmall := small_error hd hs0 hs hf he (fun n => sub_pos.2 (ha1 n)) hb r hr

  have hlim := (hP.add (ENNReal.tendsto_ofReal ((hE.sub_const (vlasovEnergy s f)).abs))).add hsmall
  simp only [sub_self, abs_zero, ENNReal.ofReal_zero, zero_add] at hlim
  refine ⟨he, fun n => Impl.LaneG.Failure.densLaw_collision (by omega : 1 ≤ d) (Q n),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_⟩
  simp only [hQ, blend, lintegral_add_measure, lintegral_smul_measure]
  exact add_le_add_left ((mul_le_of_le_one_left zero_le (by simpa using (ha1 n).le)).trans
    (error_const (P := P n) s (E n) (vlasovEnergy s f))) _

