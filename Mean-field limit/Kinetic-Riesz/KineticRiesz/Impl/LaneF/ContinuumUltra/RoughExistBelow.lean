module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughPass
public import KineticRiesz.Impl.LaneE.X5cBootAux
public import KineticRiesz.Impl.LaneE.X5cUnifLe

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra
open MeasureTheory Set Filter Topology Metric
open KineticRiesz KineticRiesz.Impl.LaneE KineticRiesz.Impl.LaneE.X5d
open scoped ENNReal NNReal

variable {d : ℕ}

/-- At/below Coulomb, uniform velocity increments are the only continuation input
needed to produce the rough law on a fixed horizon. Lagrangian convergence follows from
the Osgood estimator, using actual jointly transported envelopes. -/
theorem rough_exists_below_from_uniform (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s ≤ (d : ℝ) - 2) {T : ℝ} (hT : 0 ≤ T)
    {f g : Phase d → ℝ} (hf : IsProbDensity f) (hgm : Measurable g) (hgf : g =ᵐ[volume] f)
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    {F : ℕ → Phase d → ℝ} {Φj : ℕ → ℝ → Phase d → Phase d}
    (hF : ∀ᶠ j in atTop, IsProbDensity (F j) ∧ Measurable (F j) ∧ ∀ z, F j z ≤ 2 * g z)
    (hL1 : Tendsto (fun j => ∫ z, |f z - F j z|) atTop (𝓝 0))
    (hSol : ∀ᶠ j in atTop, IsRieszCharSol s (F j) T (Φj j) ∧
      ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
        LipschitzWith L (rieszField s ((pushDensity (F j) (Φj j) t).map Prod.fst)))
    {P : ℝ} (hP : ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(Φj j t z).2 - z.2‖ ≤ P) :
    ∃ Φ, IsRieszCharSol s f T Φ := by
  have hs1 : s + 1 < d := by linarith
  have hd1 : 1 ≤ d := by omega
  have hg0 : ∀ z, 0 ≤ g z := by
    obtain ⟨j,hj⟩ := hF.exists
    intro z
    linarith [hj.1.1 z,hj.2.2 z]
  have hg : IsProbDensity g :=
    ⟨hg0,hf.2.1.congr hgf.symm,(integral_congr_ae hgf).trans hf.2.2⟩
  let R₀ := max (densPConst g 2 P) (densPConst g 1 P)
  have hR₀ : ∀ᶠ j in atTop,
      ∀ t ∈ Icc (0 : ℝ) T,
        (pushDensity g (Φj j) t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume ∧
        ∀ F' : Phase d → ℝ, Measurable F' → (∀ z, F' z ≤ 2 * g z) →
          (pushDensity F' (Φj j) t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume := by
    filter_upwards [hF,hSol,hP] with j hj hSj hPj t ht
    obtain ⟨hSj, L, hLj⟩ := hSj
    obtain ⟨Rj, hRj⟩ := hSj.density_bound
    have hBj := field_bound_sol hd1 hs0 hs1 hSj (X5c.mass_le_one hj.1) hRj
    exact ⟨(X5c.map_fst_le_densP_gen hSj hLj hBj zero_le_one hS hgm
      (fun z => by rw [one_mul]) ht (hPj t ht)).trans (X5c.smul_vol_mono (le_max_right _ _)),
      fun F' hFm hFg => (X5c.map_fst_le_densP_gen hSj hLj hBj (by norm_num) hS hFm hFg ht
        (hPj t ht)).trans (X5c.smul_vol_mono (le_max_left _ _))⟩
  have hCC : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ i ≥ n, ∀ j ≥ n, ∀ t ∈ Icc 0 T,
      ∀ z, ‖Φj i t z - Φj j t z‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ,hδ,hstable⟩ := X5c.stab_le_unif hd hs0 hsd T R₀ 1 hε
    have hδL := hL1.eventually_le_const (show 0 < δ / 2 from half_pos hδ)
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hF.and (hSol.and (hR₀.and hδL)))
    refine ⟨n, fun i hi j hj t ht z => ?_⟩
    obtain ⟨hFi,hΦi,hRi,hai⟩ := hn i hi
    obtain ⟨hFj,hΦj,hRj,haj⟩ := hn j hj
    have hdiff : ∫ w, |F i w - F j w| ≤ δ := by
      have hI : Integrable (fun w => |F i w - f w|) := (hFi.1.2.1.sub hf.2.1).abs
      have hJ : Integrable (fun w => |f w - F j w|) := (hf.2.1.sub hFj.1.2.1).abs
      have hh := integral_mono (hFi.1.2.1.sub hFj.1.2.1).abs (hI.add hJ)
        (fun w => abs_sub_le (F i w) (f w) (F j w))
      change (∫ w, |F i w - F j w|) ≤ ∫ w, (|F i w - f w| + |f w - F j w|) at hh
      rw [integral_add hI hJ] at hh
      simp_rw [abs_sub_comm (F i _) (f _)] at hh
      linarith
    exact hstable T le_rfl (F i) (F j) (Φj i) (Φj j) hFi.1.2.1 hFj.1.2.1 hFi.1.1 hFj.1.1
      hΦi.1 hΦj.1 (X5c.mass_le_one hFi.1) (X5c.mass_le_one hFj.1)
      (fun v hv => (hRi v hv).2 (F i) hFi.2.1 hFi.2.2)
      (fun v hv => (hRj v hv).2 (F i) hFi.2.1 hFi.2.2)
      (fun v hv => (hRj v hv).2 (F j) hFj.2.1 hFj.2.2) δ hδ le_rfl hdiff t ht z
  have hgL1 : Tendsto (fun j => ∫ z, |g z - F j z|) atTop (𝓝 0) := by
    refine hL1.congr fun j => (integral_congr_ae ?_).symm
    exact hgf.mono fun z hz => congrArg (fun a : ℝ => |a - F j z|) hz
  have hgR : ∃ R : ℝ≥0, ∀ᶠ j in atTop, ∀ t ∈ Icc 0 T,
      (pushDensity g (Φj j) t).map Prod.fst ≤ (R : ℝ≥0∞) • volume ∧
      (pushDensity (F j) (Φj j) t).map Prod.fst ≤ (R : ℝ≥0∞) • volume :=
    ⟨R₀, (hF.and hR₀).mono fun j hj t ht =>
      ⟨(hj.2 t ht).1,(hj.2 t ht).2 (F j) hj.1.2.1 hj.1.2.2⟩⟩
  obtain ⟨Φ,hΦ⟩ := rough_limit_charSol hd1 hs0 hs1 hT hg hg0
    (hF.mono fun _ hj => ⟨hj.1,hj.1.1⟩) (hSol.mono fun _ => And.left)
    hgL1 hCC hgR (fun hs' => (not_lt_of_ge hsd hs').elim)
  exact ⟨Φ,X5c.isRieszCharSol_congr_ae hgf hΦ⟩

end KineticRiesz.Impl.LaneF.ContinuumUltra
