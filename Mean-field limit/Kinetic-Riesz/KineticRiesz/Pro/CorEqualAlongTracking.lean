module
public import KineticRiesz.Pro.CorEqualAlongRisk
public import KineticRiesz.Pro.ThMainTailEnergy
public import KineticRiesz.Pro.ThMainUpgrade
public import KineticRiesz.Pro.ThMainPositive
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Pro.ThMain KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {d q k : ℕ} {hq : 2*q ≤ d} {s T : ℝ} {f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d} {I : ℕ → ℕ}

variable {r L R ε : ℝ}
variable {P : (n : ℕ) → Measure (Config d (I n))} [∀ n, IsProbabilityMeasure (P n)]
theorem eta_props_along (hI : Tendsto I atTop atTop) (hi : InitAlong I f P) :
    Tendsto (fun N => eta f (P N)) atTop (𝓝 0) ∧
    ∀ᶠ N in atTop, ∃ hN : 4 ≤ I N,
      klDiv (margLE 2 (le_trans (by decide) hN) (P N)) (prodLaw f 2) ≤ ENNReal.ofReal (eta f (P N)) ∧
      klDiv (margLE 4 hN (P N)) (prodLaw f 4) ≤ ENNReal.ofReal (eta f (P N)) := by
  have h := (kl_along_limit hi (k:=2) (by decide)).add (kl_along_limit hi (k:=4) (by decide))
  rw [zero_add] at h
  refine ⟨by simpa [eta,Function.comp_def] using
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h), ?_⟩
  filter_upwards [hI.eventually (eventually_ge_atTop 4), h.eventually_lt_const ENNReal.zero_lt_top] with N hn ht
  refine ⟨hn, ?_⟩
  rw [eta, ENNReal.ofReal_toReal ht.ne]
  exact ⟨(le_iSup (fun h => klDiv (margLE 2 h (P N)) (prodLaw f 2)) (by omega)).trans
    le_self_add, (le_iSup (fun h => klDiv (margLE 4 h (P N)) (prodLaw f 4)) hn).trans le_add_self⟩

theorem rate_limit_along (hI : Tendsto I atTop atTop) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (M : ℝ) :
    Tendsto (fun N => rate (I N) (η N) M) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => 9 * (2*M+1)^2 / I N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hI)
  simpa [KineticRiesz.Pro.ThMain.rate] using ((((hη.const_mul 2).sqrt.const_mul (6*M^2)).add h).sqrt)

theorem stat_limit_along (hI : Tendsto I atTop atTop) (hf : IsProbDensity f) (hi : InitAlong I f P) (hsym : ∀ n, IsSymmetric (P n))
    {φ : Phase d → ℝ} {g : Phase d × Phase d → ℝ}
    (hφ : Measurable φ) (hg : Measurable g) {A B : ℝ}
    (ha : ∀ z, |φ z| ≤ A) (hb : ∀ p, |g p| ≤ B) :
    Tendsto (fun N => ∫⁻ Z, ENNReal.ofReal |stat φ g Z - expectation f φ g| ∂P N)
      atTop (𝓝 0) := by
  have := restore_densMeas_isProb hf
  obtain ⟨hη,ht⟩ := eta_props_along hI hi
  have hA : Tendsto (fun N : ℕ => A / (2 * I N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp hI).const_mul_atTop (by norm_num))
  have hh := ENNReal.tendsto_ofReal (((rate_limit_along hI hη A).add hA).add (rate_limit_along hI hη B))
  simp only [zero_add,ENNReal.ofReal_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [ht] with N hN
  obtain ⟨hn,h2,h4⟩ := hN
  have h1 := integral_abs_mean_exch_le_of_klDiv hn (hsym N) f hφ ha
    (show 0 ≤ eta f (P N) from ENNReal.toReal_nonneg) h2 h4
  have h2 := integral_abs_pairSum_exch_le_of_klDiv hn (hsym N) f hg hb
    (show 0 ≤ eta f (P N) from ENNReal.toReal_nonneg) h2 h4
  let U := fun Z : Config d (I N) => (2 * (I N:ℝ))⁻¹ * ∑ i, φ (Z i) - (∫ z, φ z ∂(densMeas f))/2
  let V := fun Z : Config d (I N) => ((I N:ℝ)^2)⁻¹ * ∑ p ∈ pairs (I N), g (Z p.1, Z p.2) -
    (∫ p, g p ∂((densMeas f).prod (densMeas f)))/2
  have hU : Integrable U (P N) := ((integrable_finsetSum _ fun i _ =>
    Integrable.of_bound (hφ.comp (measurable_pi_apply i)).aestronglyMeasurable A
      (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact ha _)).const_mul _).sub (integrable_const _)
  have hV : Integrable V (P N) := ((integrable_finsetSum _ fun p _ =>
    Integrable.of_bound (hg.comp ((measurable_pi_apply p.1).prodMk
      (measurable_pi_apply p.2))).aestronglyMeasurable B
      (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact hb _)).const_mul _).sub (integrable_const _)
  have he (Z : Config d (I N)) : stat φ g Z - expectation f φ g = U Z + V Z := by
    simp only [U,V,stat,expectation]; ring
  simp_rw [he]
  erw [← ofReal_integral_eq_lintegral_ofReal (hU.add hV).abs
    (ae_of_all _ fun _ => abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (integral_mono (hU.add hV).abs (hU.abs.add hV.abs) (fun Z => abs_add_le _ _)).trans ?_
  erw [integral_add hU.abs hV.abs]
  exact add_le_add h1 h2

theorem small_measure_along {F : (N : ℕ) → Config d (I N) → ℝ}
    (hm : ∀ N, Measurable (F N))
    (h : Tendsto (fun N => ∫⁻ Z, ENNReal.ofReal |F N Z| ∂P N) atTop (𝓝 0))
    (hε : 0 < ε) :
    Tendsto (fun N => P N {Z | ε ≤ |F N Z|}) atTop (𝓝 0) := by
  have hε' := (ENNReal.ofReal_pos.mpr hε).ne'
  have ht := ENNReal.Tendsto.div_const h (Or.inr hε')
  rw [ENNReal.zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun N => ?_
  refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div (μ := P N)
    ((hm N).abs.ennreal_ofReal).aemeasurable hε' ENNReal.ofReal_ne_top)
  exact fun Z hZ => ENNReal.ofReal_le_ofReal hZ


theorem low_stat_along (hI : Tendsto I atTop atTop) {φ : Phase d → ℝ} {g : Phase d × Phase d → ℝ}
    (hf : IsProbDensity f) (hi : InitAlong I f P) (hsym : ∀ n, IsSymmetric (P n))
    (hφ : Measurable φ) (hg : Measurable g) {A B : ℝ}
    (ha : ∀ z, |φ z| ≤ A) (hb : ∀ p, |g p| ≤ B) {E : ℝ}
    (hE : E < expectation f φ g) :
    Tendsto (fun N => P N {Z | stat φ g Z < E}) atTop (𝓝 0) := by
  have ht := small_measure_along (F := fun _ Z => stat φ g Z - expectation f φ g)
    (fun N => (stat_meas hφ hg).sub_const _) (stat_limit_along hI hf hi hsym hφ hg ha hb)
    (sub_pos.2 hE)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun N => measure_mono fun Z hZ => ?_
  exact (sub_le_sub_left (le_of_lt (show stat φ g Z < E from hZ)) _).trans
    (by rw [← neg_sub]; exact neg_le_abs _)

theorem tr_low_along (hI : Tendsto I atTop atTop) (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hf : IsProbDensity f) (hi : InitAlong I f P) (hsym : ∀ n, IsSymmetric (P n))
    {ψ : Phase d → Phase d} (hψ : Measurable ψ) {u : Phase d → ℝ}
    (hu : IsProbDensity u) (hum : Measurable u) (hmap : (densMeas f).map ψ = densMeas u)
    (hfin : VlasovEnergyFinite s u)
    (hR : ∀ z, R < ‖z‖ → u z = 0) (hRL : 2*R ≤ L) (hL : 0 < L) (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r ≤ L ∧
      Tendsto (fun N => P N {Z | trEnergy s r L (ψ ∘ Z) < vlasovEnergy s u - ε})
        atTop (𝓝 0) := by
  have := restore_densMeas_isProb hf
  have := restore_densMeas_isProb hu
  obtain ⟨r₀,hr₀,hpot⟩ := exists_potTr_close (by omega : 1 ≤ d) u hum hs
    (fun z hz => hR z (hz.trans_le (norm_fst_le z))) hRL hL hfin.2.1.ne hfin.2.2.ne hε
  let r := min r₀ L
  have hr : 0 < r := lt_min hr₀ hL
  have hrL : r ≤ L := min_le_right _ _
  let φ : Phase d → ℝ := fun z => min (‖z.2‖ ^ 2) (R ^ 2)
  let g := potTr (d:=d) s r L
  have hm : Measurable φ := by unfold φ; fun_prop
  have hg : Measurable g := measurable_potTr _ _ _
  have hmean : vlasovEnergy s u - ε < expectation f (φ ∘ ψ) (g ∘ Prod.map ψ ψ) := by
    simp only [expectation, Function.comp_apply]
    rw [← integral_map hψ.aemeasurable hm.aestronglyMeasurable,
      ← integral_map (hψ.prodMap hψ).aemeasurable hg.aestronglyMeasurable,
      ← Measure.map_prod_map _ _ hψ hψ, hmap]
    unfold φ g
    rw [kinetic_cap hu hR hum, vlasovEnergy]
    linarith [(abs_le.1 (hpot r hr (min_le_left _ _))).2]
  have ht := low_stat_along hI hf hi hsym (hm.comp hψ) (hg.comp (hψ.prodMap hψ))
    (A := R^2) (fun z => by
      rw [abs_of_nonneg (show 0 ≤ (φ ∘ ψ) z from le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _)
    (fun p => abs_potTr_le hs hr hrL _) hmean
  refine ⟨r,hr,hrL,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun N => measure_mono fun Z hZ => ?_)⟩
  refine lt_of_le_of_lt ?_ (show trEnergy s r L (ψ ∘ Z) < _ from hZ)
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => min_le_left _ _)
    (by positivity)) le_rfl

def tailSmallAlong (s : ℝ) (Q : (n : ℕ) → Measure (Config d (I n))) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
    (∫⁻ Z, tailCost s r Z ∂Q n) ≤ ε

theorem energy_of_small_along (hI : Tendsto I atTop atTop) (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < (d:ℝ)-1)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hi : InitAlong I f P) (hsym : ∀ N, IsSymmetric (P N))
    (hnc : ∀ N, ∀ᵐ Z ∂P N, NoCollision Z)
    (ht : tailSmallAlong s P) :
    Tendsto (fun N => error s (vlasovEnergy s f) (P N)) atTop (𝓝 0) := by
  have := restore_densMeas_isProb hf
  have hfin := (iid_energy hd hs.le hsd hf hfc hfs).1
  obtain ⟨B,hB⟩ := hfs.isCompact.isBounded.exists_norm_le
  let R := max 1 B
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hb (z) (hz : f z ≠ 0) : ‖z‖ ≤ R :=
    (hB _ (subset_tsupport f hz)).trans (le_max_right _ _)
  have hb' (z) (hz : R < ‖z‖) : f z = 0 := by_contra (fun h => hz.not_ge (hb z h))
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε' := ENNReal.half_pos hε.ne'
  obtain ⟨η,-,hη,hη'⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.half_pos hε'.ne')
  have hη0 := ENNReal.ofReal_pos.mp hη
  obtain ⟨r₀,hr₀,hpot⟩ := exists_potTr_close (by omega : 1 ≤ d) f hfc.measurable hs.le
    (fun z hz => hb' z (hz.trans_le (norm_fst_le z))) (L:=2*R) le_rfl (by positivity) hfin.2.1.ne hfin.2.2.ne hη0
  obtain ⟨r,ht',hr,hr₀',hrL⟩ := ((ht _ hε').and
    ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r < r₀ from nhdsWithin_le_nhds (gt_mem_nhds hr₀)).and
       (nhdsWithin_le_nhds (gt_mem_nhds (show 0 < 2*R by positivity)))))).exists
  have hrL' : r ≤ 2 * R := le_of_lt hrL
  let φ : Phase d → ℝ := fun z => min (‖z.2‖ ^ 2) (R ^ 2)
  let g := potTr (d:=d) s r (2*R)
  have hm : Measurable φ := by unfold φ; fun_prop
  have hg : Measurable g := measurable_potTr _ _ _
  have hmean : |expectation f φ g - vlasovEnergy s f| ≤ η := by
    unfold expectation φ g
    rw [kinetic_cap hf hb' hfc.measurable, vlasovEnergy]
    have h := abs_le.mp (hpot r hr (le_of_lt hr₀'))
    exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  have hlim := stat_limit_along hI hf hi hsym hm hg (A:=R^2)
    (fun z => by
      rw [abs_of_nonneg (show 0 ≤ φ z from le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _)
    (fun p => abs_potTr_le hs.le hr hrL' _)


  filter_upwards [hI.eventually (eventually_gt_atTop 0),ht', ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.half_pos hε'.ne')]
    with N hn htail hstat
  obtain ⟨i,hi'⟩ := first_label_along (u:=fun _ => f) (fun _ => hf) hi.1 N hn
  have hh := add_le_add htail (add_le_add hstat hη'.le)
  rw [ENNReal.add_halves,ENNReal.add_halves] at hh
  refine le_trans ?_ hh
  have hηc : ENNReal.ofReal η = ∫⁻ _Z, ENNReal.ofReal η ∂P N := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [hηc, ← lintegral_add_right _ measurable_const, ← lintegral_add_left (tailCost_meas s r)]
  refine lintegral_mono_ae ?_
  filter_upwards [hnc N,support_all (hsym N) i hi' hfc.measurable] with Z hZ hz
  have hbZ (j) := hb _ (hz j)
  have he : stat φ g Z = trEnergy s r (2*R) Z := by
    have hh' (i) : φ (Z i) = ‖(Z i).2‖^2 :=
      min_eq_left (pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans (hbZ i)) _)
    simp only [stat,hh']; rfl
  refine (ENNReal.ofReal_le_ofReal (abs_sub_le _ (stat φ g Z) _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
  · rw [he]
    exact tail_le hs hr hrL' hn Z hZ hbZ
  exact (ENNReal.ofReal_le_ofReal (abs_sub_le _ (expectation f φ g) _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hmean)))

theorem mesh_along (hs : 0 ≤ s) (hR : 0 < R) (hε : 0 < ε)
    (hK : ∀ t : Icc (0:ℝ) T, ∀ z, f z ≠ 0 → ‖Φ t z‖ ≤ R)
    (hU : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t u : Icc (0:ℝ) T,
        dist t u < δ → ∀ z, f z ≠ 0 → ‖Φ t z - Φ u z‖ ≤ η)
    {E : ℝ} (htr : ∀ t : Icc (0:ℝ) T, ∃ r, 0 < r ∧ r ≤ 2*R ∧
      Tendsto (fun N => P N {Z | trEnergy s r (2*R) (Φ t ∘ Z) < E - ε})
        atTop (𝓝 0))
    (ha : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun N => P N {Z | η ≤ avgPath s T Φ Z})
      atTop (𝓝 0)) :
    ∃ A : (N : ℕ) → Set (Config d (I N)), (∀ N, MeasurableSet (A N)) ∧
      Tendsto (fun N => P N (A N)) atTop (𝓝 0) ∧
      ∀ N, 0 < I N → ∀ Z : Config d (I N), NoCollision Z → (∀ i, f (Z i) ≠ 0) →
        Z ∉ A N → ∀ t : Icc (0:ℝ) T,
          velAt s T Φ Z t ≤ 4 * |particleEnergy s Z - E| + 5 * ε := by
  classical
  choose ρ hρ hρ' ht using htr
  have hsmall (t : Icc (0:ℝ) T) :
      ∃ δ : ℝ, 0 < δ ∧ 4*(2*R + 4*ρ t^(-s-1))*δ + 2*δ^2 ≤ ε := by
    have hc : Continuous (fun δ : ℝ => 4*(2*R + 4*ρ t^(-s-1))*δ + 2*δ^2) := by fun_prop
    have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), 4*(2*R + 4*ρ t^(-s-1))*δ + 2*δ^2 < ε :=
      (hc.continuousWithinAt (s:=Ioi 0) (x:=0)).eventually (gt_mem_nhds (by simpa using hε))
    obtain ⟨δ,hδ,h⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and hh).exists
    exact ⟨δ,hδ,h.le⟩
  choose δ hδ hδ' using hsmall
  choose r hr hr' using fun t => hU (δ t) (hδ t)
  let U := fun t : Icc (0:ℝ) T => Metric.ball t (r t)
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover U (fun _ => Metric.isOpen_ball)
    (fun t _ => mem_iUnion.2 ⟨t,Metric.mem_ball_self (hr t)⟩)
  let B := fun t : Icc (0:ℝ) T => fun N =>
    {Z : Config d (I N) | ENNReal.ofReal (δ t) ≤ avgPath s T Φ Z} ∪
    {Z : Config d (I N) | trEnergy s (ρ t) (2*R) (Φ t ∘ Z) < E - ε}
  have hB (t : Icc (0:ℝ) T) : Tendsto (fun N => P N (B t N)) atTop (𝓝 0) := by
    have hh := (ha _ (ENNReal.ofReal_pos.mpr (hδ t))).add (ht t)
    rw [zero_add] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
      (fun N => measure_union_le _ _)


  let C (N) := ⋃ t ∈ J, B t N
  refine ⟨fun N => toMeasurable (P N) (C N), fun _ => measurableSet_toMeasurable _ _, ?_, ?_⟩
  · have hsum := tendsto_finsetSum J (fun t _ => hB t)
    simp only [Finset.sum_const_zero] at hsum
    simp only [measure_toMeasurable]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      (fun N => measure_biUnion_finset_le J _)
  intro N hN Z hZ hpos hnot u
  obtain ⟨t, htJ, hut⟩ := mem_iUnion₂.mp (hJ (mem_univ u))
  have hh : Z ∉ B t N := fun h => hnot
    (subset_toMeasurable _ _ (mem_iUnion₂.mpr ⟨t, htJ,h⟩))
  have h1 : avgPath s T Φ Z < ENNReal.ofReal (δ t) := lt_of_not_ge (fun h => hh (Or.inl h))
  have h2 : E - ε ≤ trEnergy s (ρ t) (2*R) (Φ t ∘ Z) := le_of_not_gt (fun h => hh (Or.inr h))
  exact vel_good (t:=t) (u:=u) hs hR (hρ t) (hρ' t) hN hZ
    (fun i => hK t _ (hpos i)) (fun i => hr' t u t hut _ (hpos i))
    (hδ' t) h1 h2

theorem tracking_upgrade_along (hI : Tendsto I atTop atTop) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    (hi : InitAlong I f P) (hsym : ∀ N, IsSymmetric (P N))
    (hnc : ∀ N, ∀ᵐ Z ∂P N, NoCollision Z)
    (he : Tendsto (fun N => error s (vlasovEnergy s f) (P N)) atTop (𝓝 0))
    (ha : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun N => P N {Z | η ≤ avgPath s T Φ Z})
      atTop (𝓝 0))
    (hE : ∀ t : Icc (0:ℝ) T, ∃ u, Continuous u ∧ (∀ z, 0 ≤ u z) ∧
      pushDensity f Φ t = densMeas u ∧ vlasovEnergy s f = vlasovEnergy s u) :
    Tracking I (fun _ => odeField s 1) T P (fun t => Φ t) := by
  obtain ⟨R,hR,hR0,hRK,hU⟩ := slab_compact hfs hΦ
  obtain ⟨A,C,hA,hbd⟩ := track_bound hd hs0 hs hf hT hΦ
  let E := vlasovEnergy s f
  let B := A + (1+T^2)*4
  let D := A*(E + 2*R)+C
  have hB : 0 ≤ B := by unfold B; positivity
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hsmall : Tendsto (fun δ : ℝ => ENNReal.ofReal ((1+T^2)*5*δ)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun δ : ℝ => (1+T^2)*5*δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
        (tendsto_id (x:=𝓝 (0:ℝ)))).const_mul ((1+T^2)*5))
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  obtain ⟨δ,hδ,hδ'⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (hsmall.eventually_lt_const hε)).exists
  have htr (t : Icc (0:ℝ) T) : ∃ r, 0 < r ∧ r ≤ 2*R ∧
      Tendsto (fun N => P N {Z | trEnergy s r (2*R) (Φ t ∘ Z) < E - δ})
        atTop (𝓝 0) := by
    obtain ⟨u,hu,hu0,hm,heu⟩ := hE t
    have hψ : Measurable (Φ t) :=
      (hΦ.flow_continuous.comp_continuous (continuous_const.prodMk continuous_id)
        (fun z => ⟨t.property, mem_univ z⟩)).measurable
    obtain ⟨hr,hc,hp⟩ := push_compact hf hfc.measurable hψ hu hu0 hm (hRK t)
    unfold E
    rw [heu]
    exact tr_low_along hI hd hs0 hf hi hsym hψ hp hu.measurable hm (iid_energy hd hs0 hs hp hu hc).1
      hr le_rfl (by positivity) hδ


  obtain ⟨S,hS,hS0,hgood⟩ := mesh_along hs0 hR hδ hRK hU htr ha
  have ht := ((ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal B) he (Or.inr ENNReal.ofReal_ne_top)).add
    (tendsto_const_nhds (x:=ENNReal.ofReal ((1+T^2)*5*δ)))).add
    (ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal D) hS0 (Or.inr ENNReal.ofReal_ne_top))
  simp only [mul_zero,zero_add,add_zero] at ht
  filter_upwards [hI.eventually (eventually_gt_atTop 0), ht.eventually_lt_const hδ'] with n hn hn'
  refine le_trans ?_ hn'.le
  obtain ⟨i,hi'⟩ := first_label_along (u:=fun _ => f) (fun _ => hf) hi.1 n hn
  refine track_ineq hB (hS n) ?_
  filter_upwards [hnc n, support_all (hsym n) i hi' hfc.measurable] with Z hZ hpos
  intro t
  by_cases hbad : Z ∈ S n
  · rw [indicator_of_mem hbad]
    refine (hbd (I n) hn Z hZ t).trans ?_
    have hp := compact_energy hs0 hR (Z:=Z) (fun i => hR0 _ (hpos i)) E
    have hh := mul_le_mul_of_nonneg_left hp hA
    change A * modEnergy s Z + C ≤ B * |particleEnergy s Z - E| + (1+T^2)*5*δ + D
    unfold D B
    linarith only [hh,show 0 ≤ (1+T^2)*5*δ by positivity,
      show 0 ≤ (1+T^2)*4*|particleEnergy s Z-E| by positivity]
  rw [indicator_of_notMem hbad,add_zero]
  refine (position_le hs0 hT hΦ hn Z hZ (hgood n hn Z hZ hpos hbad) t).trans ?_
  change (1+T^2) * (4 * |particleEnergy s Z - E| + 5*δ) ≤
    B * |particleEnergy s Z - E| + (1+T^2)*5*δ
  unfold B
  linarith only [mul_nonneg hA (abs_nonneg (particleEnergy s Z-E))]

end KineticRiesz.Pro.EqualGrid
