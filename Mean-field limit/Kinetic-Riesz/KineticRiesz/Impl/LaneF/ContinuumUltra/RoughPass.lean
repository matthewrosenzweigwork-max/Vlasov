module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughLimit
public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughIntegral
public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughForce
public import KineticRiesz.Impl.LaneE.X5dStabLip
public import KineticRiesz.Impl.LaneE.X5dMass
public import KineticRiesz.Impl.LaneE.X5cApriori

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra
open MeasureTheory Set Filter Topology Metric
open KineticRiesz KineticRiesz.LaneA KineticRiesz.Impl.LaneE KineticRiesz.Impl.LaneE.X5d
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem meas_pos_slice {T : ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measurable (fun z => (Φ t z).1) := by
  have hc : Continuous (Φ t) :=
    h.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)
  exact measurable_fst.comp hc.measurable

/-- Pass uniformly Cauchy approximating characteristics to the exact rough solution class.
The actual projected densities, fields and time integrals are identified; no additional
inverse-flow or derivative convergence is assumed. -/
theorem rough_limit_charSol (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {T : ℝ} (_hT : 0 ≤ T) {f : Phase d → ℝ} (hf : IsProbDensity f) (hf0 : ∀ z, 0 ≤ f z)
    {F : ℕ → Phase d → ℝ} {Φj : ℕ → ℝ → Phase d → Phase d}
    (hF : ∀ᶠ j in atTop, IsProbDensity (F j) ∧ ∀ z, 0 ≤ F j z)
    (hsol : ∀ᶠ j in atTop, IsRieszCharSol s (F j) T (Φj j))
    (hL1 : Tendsto (fun j => ∫ z, |f z - F j z|) atTop (𝓝 0))
    (hC : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ i ≥ n, ∀ j ≥ n, ∀ t ∈ Icc 0 T,
      ∀ z, ‖Φj i t z - Φj j t z‖ ≤ ε)
    (hR : ∃ R : ℝ≥0, ∀ᶠ j in atTop, ∀ t ∈ Icc 0 T,
      (pushDensity f (Φj j) t).map Prod.fst ≤ (R : ℝ≥0∞) • volume ∧
      (pushDensity (F j) (Φj j) t).map Prod.fst ≤ (R : ℝ≥0∞) • volume)
    (hLip : (d : ℝ) - 2 < s → ∃ L : ℝ≥0, ∀ᶠ j in atTop, ∀ t ∈ Icc 0 T,
      LipschitzWith L (rieszField s ((pushDensity (F j) (Φj j) t).map Prod.fst))) :
    ∃ Φ, IsRieszCharSol s f T Φ := by
  classical
  obtain ⟨R,hR⟩ := hR
  obtain ⟨P,hP,hU⟩ := exists_continuousOn_of_uniformCauchy
    (F := fun j => Function.uncurry (Φj j)) (A := Icc (0 : ℝ) T ×ˢ (univ : Set (Phase d)))
    (hsol.mono fun _ hj => hj.flow_continuous) (by
      intro ε hε
      obtain ⟨n, hn⟩ := hC ε hε
      exact ⟨n, fun i hi j hj tz htz => by
        rw [dist_eq_norm]
        exact hn i hi j hj tz.1 htz.1 tz.2⟩)
  let Φ := Function.curry P
  have hΦ : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ) := hP
  have hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 T, ∀ z,
      ‖Φj j t z - Φ t z‖ ≤ ε := by
    rw [Metric.tendstoUniformlyOn_iff] at hU
    intro ε hε
    refine (hU ε hε).mono fun j hj t ht z => ?_
    rw [← dist_eq_norm, dist_comm]
    exact (hj (t,z) ⟨ht, mem_univ _⟩).le
  let μ : Measure (Phase d) := volume.withDensity fun z => ENNReal.ofReal (f z)
  have hμ : μ univ ≤ (1 : ℝ≥0) := X5c.mass_le_one hf
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt (by simp)⟩
  let X := fun t z => (Φ t z).1
  let Xj := fun j t z => (Φj j t z).1
  have hXm (t : ℝ) (ht : t ∈ Icc 0 T) : Measurable (X t) := meas_pos_slice hΦ ht
  have hmap (t : ℝ) (ht : t ∈ Icc 0 T) :
      (pushDensity f Φ t).map Prod.fst = μ.map (X t) := by
    apply pushDensity_map_fst
    exact (hΦ.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht, mem_univ _⟩)).measurable
  have hmapj (j : ℕ) (hj : IsRieszCharSol s (F j) T (Φj j)) (g : Phase d → ℝ)
      (t : ℝ) (ht : t ∈ Icc 0 T) :
      (pushDensity g (Φj j) t).map Prod.fst =
        (volume.withDensity fun z => ENNReal.ofReal (g z)).map (Xj j t) :=
    pushDensity_map_fst g (rieszCharSol_continuous_slice hj ht).measurable
  have hr : ∀ t ∈ Icc 0 T, μ.map (X t) ≤ (R : ℝ≥0∞) • volume := by
    intro t ht
    have : IsFiniteMeasureOnCompacts ((R : ℝ≥0∞) • (volume : Measure (Pos d))) :=
      IsFiniteMeasureOnCompacts.smul _ ENNReal.coe_ne_top
    refine map_le_of_uniform (hXm t ht) ?_
    intro ε hε
    obtain ⟨j, hDj, hSj, hRj⟩ := ((hD ε hε).and (hsol.and hR)).exists
    refine ⟨Xj j t, meas_pos_slice hSj.flow_continuous ht, ?_, fun z => ?_⟩
    · rw [← hmapj j hSj f t ht]
      exact (hRj t ht).1
    · rw [dist_eq_norm]
      exact (norm_fst_le (Φj j t z - Φ t z)).trans (hDj t ht z)
  have hmax (t : ℝ) (ht : t ∈ Icc 0 T) : μ.map (X t) univ ≤ (1 : ℝ≥0) := by
    rwa [Measure.map_apply (hXm t ht) MeasurableSet.univ, preimage_univ]
  -- Reuse the fixed-radius proof with an independently small transport gap.
  have hfield' : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ j in atTop, ∀ t ∈ Icc 0 T, ∀ x x' : Pos d, ‖x - x'‖ ≤ δ →
        ‖rieszField s (μ.map (X t)) x -
          rieszField s ((pushDensity (F j) (Φj j) t).map Prod.fst) x'‖ ≤ η := by
    intro η hη
    let a := (d : ℝ) - (s + 1)
    have ha : 0 < a := by dsimp [a]; linarith
    let fnear : ℝ → ℝ := fun r => 2 * R * (ballConst d * ((3 * r) ^ a / a))
    have hnear : ContinuousAt fnear 0 := by
      dsimp [fnear]
      fun_prop (disch := exact ha.le)
    have hnear0 : fnear 0 = 0 := by simp [fnear, Real.zero_rpow ha.ne']
    obtain ⟨r, hfr, hnear'⟩ := exists_pos_le_of_continuousAt hnear hnear0 (show 0 < η / 3 by positivity)
    have hrn : fnear r ≤ η / 3 := hnear' r hfr.le le_rfl
    let c : ℝ := (s + 3) * 2 ^ (s + 2) * (2 * r) ^ (-(s + 2))
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    let β := 1 - (s + 1) / d
    have hβ : 0 < β := by dsimp [β]; rw [sub_pos, div_lt_one hdR]; exact hsd
    have hbnd : ContinuousAt (fun δ : ℝ => massConst d s R * δ ^ β) 0 := by
      fun_prop (disch := exact hβ.le)
    have h0 : massConst d s R * (0 : ℝ) ^ β = 0 := by simp [Real.zero_rpow hβ.ne']
    obtain ⟨δm, hδm, hmass'⟩ := exists_pos_le_of_continuousAt hbnd h0 (show 0 < η / 3 by positivity)
    let δ := min δm (min (r / 2) (η / (6 * (c + 1))))
    have hδ : 0 < δ := lt_min hδm (lt_min (half_pos hfr) (by positivity))
    have hδmin : δ ≤ min (r / 2) (η / (6 * (c + 1))) := min_le_right _ _
    have hmass : massConst d s R * δ ^ β ≤ η / 3 := hmass' δ hδ.le (min_le_left _ _)
    have hδr : 2 * δ ≤ r := by linarith [le_trans hδmin (min_le_left (r / 2) (η / (6 * (c + 1))))]
    have hδc : c * (2 * δ) ≤ η / 3 := by
      have h₁ := le_trans hδmin (min_le_right (r / 2) (η / (6 * (c + 1))))
      have h₂ := (le_div_iff₀ (show 0 < 6 * (c + 1) by positivity)).1 h₁
      have : 0 < δ := hδ
      nlinarith
    refine ⟨δ, hδ, ?_⟩
    have hLδ := hL1.eventually_le_const (show 0 < δ from hδ)
    filter_upwards [hD δ hδ,hR,hsol,hF,hLδ] with j hDj hRj hSj hFj hLδ t ht x x' hxx
    have hXjm := meas_pos_slice hSj.flow_continuous ht
    have hρj : μ.map (Xj j t) ≤ (R : ℝ≥0∞) • volume := by
      rw [← hmapj j hSj f t ht]
      exact (hRj t ht).1
    have hρF : (volume.withDensity fun z => ENNReal.ofReal (F j z)).map (Xj j t) ≤
        (R : ℝ≥0∞) • volume := by
      rw [← hmapj j hSj (F j) t ht]
      exact (hRj t ht).2
    have hg := force_map_gap_fixed_radius hd hs0 hsd hfr
      (by have : 0 < δ := hδ; positivity : 0 ≤ 2 * δ) hδr
      hμ (hXm t ht) hXjm (hr t ht) hρj x x' (fun z => by
        have heq : (x - X t z) - (x' - Xj j t z) = (x - x') - (X t z - Xj j t z) := by abel
        rw [heq]
        have hdz : ‖X t z - Xj j t z‖ ≤ δ := by
           rw [norm_sub_rev]
           exact (norm_fst_le (Φj j t z - Φ t z)).trans (hDj t ht z)
        exact (norm_sub_le _ _).trans (by linarith))
    have hmj := norm_rieszField_sub_le_mass hd hs0 hsd hf0 hFj.2 hf.2.1 hFj.1.2.1
      hXjm hρj hρF hδ hLδ x'
    rw [hmapj j hSj (F j) t ht]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (rieszField s (μ.map (Xj j t)) x') _).trans
      ((add_le_add hg hmj).trans ?_)
    change fnear r + c * (2 * δ) * (↑(1 : ℝ≥0) : ℝ) + massConst d s R * δ ^ β ≤ η
    push_cast
    linarith
  refine ⟨Φ, hΦ, ?_, ?_, ?_, ⟨R, fun t ht => hmap t ht ▸ hr t ht⟩, ?_⟩
  · intro t ht x
    rw [hmap t ht]
    exact integrable_force_of_domination hd hs0 hsd (hr t ht) (hmax t ht) x
  · intro z t ht
    have hv : TendstoUniformlyOn
        (fun j u => ((Φj j u z).2, rieszField s ((pushDensity (F j) (Φj j) u).map Prod.fst) (Φj j u z).1))
        (fun u => ((Φ u z).2, rieszField s ((pushDensity f Φ u).map Prod.fst) (Φ u z).1))
        atTop (Icc 0 t) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, hfieldδ⟩ := hfield' (ε / 2) (by positivity)
      filter_upwards [hD (min δ (ε / 2)) (lt_min hδ (by positivity)), hfieldδ] with j hj hgj u hu
      have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
      rw [dist_eq_norm, Prod.mk_sub_mk]
      apply (norm_prod_le_iff.2 ⟨?_,?_⟩).trans_lt (half_lt_self hε)
      · rw [norm_sub_rev]
        exact ((norm_snd_le (Φj j u z - Φ u z)).trans (hj u huT z)).trans (min_le_right _ _)
      · rw [hmap u huT]
        exact hgj u huT _ _ ((norm_fst_le (Φ u z - Φj j u z)).trans (by
          rw [norm_sub_rev]; exact (hj u huT z).trans (min_le_left _ _)))
    exact (interval_limit_of_uniform ht.1 (hsol.mono fun _ hj => hj.field_integrable z t ht) hv).1
  · intro z t ht
    have hv := hU.tendsto_at (show (t,z) ∈ Icc 0 T ×ˢ univ from ⟨ht, mem_univ _⟩)
    have hv' : TendstoUniformlyOn
        (fun j u => ((Φj j u z).2, rieszField s ((pushDensity (F j) (Φj j) u).map Prod.fst) (Φj j u z).1))
        (fun u => ((Φ u z).2, rieszField s ((pushDensity f Φ u).map Prod.fst) (Φ u z).1))
        atTop (Icc 0 t) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, hfieldδ⟩ := hfield' (ε / 2) (by positivity)
      filter_upwards [hD (min δ (ε / 2)) (lt_min hδ (by positivity)), hfieldδ] with j hj hgj u hu
      have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
      rw [dist_eq_norm, Prod.mk_sub_mk]
      apply (norm_prod_le_iff.2 ⟨?_,?_⟩).trans_lt (half_lt_self hε)
      · rw [norm_sub_rev]
        exact ((norm_snd_le (Φj j u z - Φ u z)).trans (hj u huT z)).trans (min_le_right _ _)
      · rw [hmap u huT]
        exact hgj u huT _ _ ((norm_fst_le (Φ u z - Φj j u z)).trans (by
          rw [norm_sub_rev]; exact (hj u huT z).trans (min_le_left _ _)))
    have hi := (interval_limit_of_uniform ht.1 (hsol.mono fun _ hj => hj.field_integrable z t ht) hv').2
    exact tendsto_nhds_unique hv ((tendsto_const_nhds.add hi).congr' (hsol.mono fun j hj => (hj.flow_eq z t ht).symm))
  · intro hgt
    obtain ⟨L,hL⟩ := hLip hgt
    refine ⟨L, fun t ht => LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    have hfLim (y : Pos d) : Tendsto (fun j => rieszField s ((pushDensity (F j) (Φj j) t).map Prod.fst) y)
        atTop (𝓝 (rieszField s ((pushDensity f Φ t).map Prod.fst) y)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδev⟩ := hfield' (ε / 2) (by positivity)
      exact eventually_atTop.1 (hδev.mono fun j hj => by
        rw [dist_comm, dist_eq_norm, hmap t ht]
        exact (hj t ht y y (by simpa using hδ.le)).trans_lt (half_lt_self hε))
    exact le_of_tendsto ((hfLim x).dist (hfLim x')) (hL.mono fun j hj => (hj t ht).dist_le_mul x x')

end KineticRiesz.Impl.LaneF.ContinuumUltra
