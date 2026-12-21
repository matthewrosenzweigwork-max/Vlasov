module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughPass
public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughPairStab
public import KineticRiesz.Impl.LaneE.X5cBootAux
public import KineticRiesz.Impl.LaneE.X5dStabLip

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra
open MeasureTheory Set Filter Topology Metric
open KineticRiesz KineticRiesz.Impl.LaneE KineticRiesz.Impl.LaneE.X5d
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Lagrangian limit of the actual smooth approximants above Coulomb. -/
theorem rough_exists_above_from_uniform (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s + 1 < d) {T : ℝ} (hT : 0 ≤ T)
    {f g : Phase d → ℝ} (hf : IsProbDensity f) (hgm : Measurable g) (hgf : g =ᵐ[volume] f)
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hΛ : (∑' ν, KineticRiesz.Impl.IntFlow.slabLip g ν) < ⊤)
    {F : ℕ → Phase d → ℝ} {Φj : ℕ → ℝ → Phase d → Phase d}
    (hF : ∀ᶠ j in atTop, IsProbDensity (F j) ∧ Measurable (F j) ∧ ∀ z, F j z ≤ 2 * g z)
    (hL1 : Tendsto (fun j => ∫ z, |f z - F j z|) atTop (𝓝 0))
    (hSol : ∀ᶠ j in atTop, IsRieszCharSol s (F j) T (Φj j))
    {L : ℝ≥0}
    (hLip : ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzWith L (rieszField s ((pushDensity (F j) (Φj j) t).map Prod.fst)))
    {P : ℝ} (hP : ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(Φj j t z).2 - z.2‖ ≤ P) :
    ∃ Φ, IsRieszCharSol s f T Φ := by
  have hd1 : 1 ≤ d := by omega
  have hg0 : ∀ z, 0 ≤ g z := by
    obtain ⟨j,hj⟩ := hF.exists
    intro z
    linarith [hj.1.1 z,hj.2.2 z]
  have hg : IsProbDensity g :=
    ⟨hg0,hf.2.1.congr hgf.symm,(integral_congr_ae hgf).trans hf.2.2⟩
  let R₀ := max (densPConst g 2 P) (densPConst g 1 P)
  have hR₀ : ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      (pushDensity g (Φj j) t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume ∧
      (pushDensity (F j) (Φj j) t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume := by
    filter_upwards [hF,hSol,hLip,hP] with j hj hSj hLj hPj t ht
    obtain ⟨Rj,hRj⟩ := hSj.density_bound
    have hBj := field_bound_sol hd1 hs0 hs1 hSj (X5c.mass_le_one hj.1) hRj
    exact ⟨(X5c.map_fst_le_densP_gen hSj hLj hBj zero_le_one hS hgm
      (fun z => by rw [one_mul]) ht (hPj t ht)).trans (X5c.smul_vol_mono (le_max_right _ _)),
      (X5c.map_fst_le_densP_gen hSj hLj hBj (by norm_num) hS hj.2.1 hj.2.2 ht (hPj t ht)).trans
        (X5c.smul_vol_mono (le_max_left _ _))⟩
  have hgL1 : Tendsto (fun j => ∫ z, |g z - F j z|) atTop (𝓝 0) := by
    refine hL1.congr fun j => (integral_congr_ae ?_).symm
    exact hgf.mono fun z hz => congrArg (fun a : ℝ => |a - F j z|) hz
  obtain ⟨C,_hC,hstable⟩ := uniform_pair_stab hd hs0 hs1 hg hS hΛ (T := T) R₀ L
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hβ : 0 < 1 - (s + 1) / (d : ℝ) := sub_pos.2 ((div_lt_one hdR).2 hs1)
  have hCC : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ i ≥ n, ∀ j ≥ n, ∀ t ∈ Icc 0 T,
      ∀ z, ‖Φj i t z - Φj j t z‖ ≤ ε := by
    intro ε hε
    have hc : ContinuousAt (fun x : ℝ => C * x ^ (1 - (s + 1) / d)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr hβ.le))
    obtain ⟨r,hr,hrε⟩ := X5d.exists_pos_le_of_continuousAt hc
      (by simp only [Real.zero_rpow hβ.ne',mul_zero]) hε
    have hh := hgL1.eventually_le_const hr
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hF.and (hSol.and (hLip.and (hR₀.and hh))))
    refine ⟨n,fun i hi j hj t ht z => ?_⟩
    obtain ⟨hFi,hiS,hiL,hiR,hiδ⟩ := hn i hi
    obtain ⟨hFj,hjS,hjL,hjR,hjδ⟩ := hn j hj
    exact (hstable hFi.1 hFj.1 hiS hjS
      (fun u hu => ⟨(hiR u hu).2,(hjR u hu).2,(hiR u hu).1,(hjR u hu).1⟩)
      hiL hjL r hr hiδ hjδ t ht z).trans (hrε r hr.le le_rfl)
  obtain ⟨Φ,hΦ⟩ := rough_limit_charSol hd1 hs0 hs1 hT hg hg0
    (hF.mono fun _ hj => ⟨hj.1,hj.1.1⟩) hSol hgL1 hCC ⟨R₀,hR₀⟩
    (fun _ => ⟨L,hLip⟩)
  exact ⟨Φ,X5c.isRieszCharSol_congr_ae hgf hΦ⟩

end KineticRiesz.Impl.LaneF.ContinuumUltra
