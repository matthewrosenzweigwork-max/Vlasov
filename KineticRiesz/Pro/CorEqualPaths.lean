module
public import KineticRiesz.Pro.CorEqualSetup
public import KineticRiesz.Impl.LaneF.ThClass

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain KineticRiesz.Pro.TC
open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassPathMeas
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d q n : ℕ} {s T c β θ κ : ℝ} {hq : 2*q ≤ d} {h f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d}
variable {Ξ : (n : ℕ) → Measure (DataSp d q n (side β n q))}

abbrev size (β : ℝ) (q n : ℕ) := n * ⌈(n:ℝ)^β⌉₊^q

theorem side_size_pos (β : ℝ) (q : ℕ) {n : ℕ} (hn : 0 < n) : 0 < size β q n := by
  have hm : 0 < ⌈(n:ℝ)^β⌉₊ := Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  exact Nat.mul_pos hn (Nat.pow_pos hm)

theorem side_gridWeight (β : ℝ) (q : ℕ) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    gridWeight (size β q n) (side β n q) i = (n:ℝ)⁻¹ := by
  have hm : (0:ℝ) < (⌈(n:ℝ)^β⌉₊:ℕ) := by
    exact_mod_cast (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast hn) β))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hcard : Fintype.card (GridIdx (side β n q i)) = ⌈(n:ℝ)^β⌉₊ ^ q := by
    change Fintype.card (Fin q → Fin ⌈(n:ℝ)^β⌉₊) = ⌈(n:ℝ)^β⌉₊ ^ q
    rw [Fintype.card_pi_const, Fintype.card_fin]
  unfold gridWeight size
  rw [hcard]
  push_cast
  field_simp

theorem rep_small_equal (hb : BumpWith q hq c h f) {ψ : Phase d → ℝ} (hψ : Measurable ψ)
    {B ε : ℝ} (hB : 0 < B) (hbnd : ∀ x, |ψ x| ≤ B) (hε : 0 < ε)
    (hA : AdmData hq θ id (fun n => side β n q) Ξ)
    (hL : LikeCond f κ id (fun n => side β n q) Ξ) (hκ : κ < 1) :
    Tendsto (fun n => (Ξ n).map Prod.fst (repBad hq (size β q n) (side β n q) f ψ ε)) atTop (𝓝 0) := by
  obtain ⟨hf,hfc,_⟩ := bump_props (show BumpForm q hq f from ⟨c,h,hb⟩)
  have := restore_densMeas_isProb hf
  have he : ∀ᵐ x ∂densMeas f, f x ≠ 0 := by
    refine (ae_withDensity_iff hfc.continuous.measurable.ennreal_ofReal).mpr ?_
    exact ae_of_all _ fun x hx eq => hx (by rw [eq,ENNReal.ofReal_zero])
  apply sublaw_outer hA.1 hL
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr := power_small hn (show κ + (-1:ℝ) < 0 by linarith)
    (ENNReal.ofReal_ne_top (r := (1*B)^2/ε^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hgood : ∀ᵐ Z ∂prodLaw f n, ∀ i, f (Z i) ≠ 0 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => densMeas f) i).quasiMeasurePreserving.ae he
  have hw (i : Fin n) : (n:ℝ) * gridWeight (size β q n) (side β n q) i ≤ 1 := by
    rw [side_gridWeight β q hn,mul_inv_cancel₀ hn'.ne']
  have hsum : ∑ i, gridWeight (size β q n) (side β n q) i = 1 := by
    simp_rw [side_gridWeight β q hn]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hn'.ne']
  have hub := grid_deviation (N := size β q n) (sd := side β n q) hb hψ hB hbnd zero_lt_one hε hn' hw hsum
  have hv : prodLaw f n (repBad hq (size β q n) (side β n q) f ψ ε) ≤
      ENNReal.ofReal ((n:ℝ)⁻¹ * ((1*B)^2/ε^2)) := by
    refine (measure_union_le _ _).trans ?_
    rw [ae_iff.mp hgood,zero_add]
    exact hub
  refine (mul_le_mul_right hv _).trans ?_
  have hN0 : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hn',ENNReal.ofReal_natCast,
      ENNReal.rpow_add _ _ hN0 (ENNReal.natCast_ne_top _),ENNReal.rpow_neg,
      ENNReal.rpow_one,mul_assoc]

theorem paths_equal (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < (d:ℝ)-1)
    (hb : BumpWith q hq c h f) (hT : 0 < T) (hmax : ENNReal.ofReal T < rieszTMax s f)
    (hΦ : IsRieszCharSol s f T Φ) (hθ : 0 < θ)
    (hA : AdmData hq θ id (fun n => side β n q) Ξ)
    (hL : LikeCond f κ id (fun n => side β n q) Ξ) (hκ : κ < 1)
    (htrack : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => arrayLaw hq (size β q n) (Ξ n)
      {Z | ε ≤ avgError s T Φ Z}) atTop (𝓝 0)) :
    EqPaths (size β q) (fun _ => odeField s 1) T (fun n => arrayLaw hq (size β q n) (Ξ n))
      (densMeas f) (charPathOf hΦ.flow_continuous) := by
  obtain ⟨L,hL0,hl⟩ := reference_lipschitz hd hs hsd hb hT hmax hΦ
  let g := charPathOf hΦ.flow_continuous
  have hγ (z w) : dist (g z) (g w) ≤ L * dist z w := by
    apply (ContinuousMap.dist_le (by positivity : 0 ≤ L * dist z w)).mpr
    intro t
    rw [dist_eq_norm,dist_eq_norm]
    exact hl _ t.2 z w
  have hgc : Continuous g := (LipschitzWith.of_dist_le_mul (K := ⟨L,hL0⟩) hγ).continuous
  intro φ ε hε
  obtain ⟨D,hD,hctrl⟩ := test_control hgc (bump_hasCompactSupport hb) φ
    (show 0 < ε/4 by positivity)
  let r := ε/(8*D)
  have hr : 0 < r := by unfold r; positivity
  have he := htrack _ (ENNReal.ofReal_pos.mpr hr)
  have hbnd (x) : |φ (g x)| ≤ ‖φ‖+1 := (φ.norm_coe_le_norm _).trans
    (le_add_of_nonneg_right zero_le_one)
  have hrep := rep_small_equal hb (φ.continuous.measurable.comp hgc.measurable)
    (by positivity) hbnd (half_pos hε) hA hL hκ
  have he' := he.add (hA.2.2.1.add hrep)
  rw [zero_add,zero_add] at he'
  have hne : Tendsto (fun n : ℕ => -((n:ℝ)^θ)) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [((tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually
      (eventually_ge_atTop (-b))] with N hN
    exact neg_le.mp hN
  have hl₀ := (Real.tendsto_exp_atBot.comp hne).const_mul L
  rw [mul_zero] at hl₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he'
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hl₀.eventually_lt_const hr,eventually_gt_atTop 0]
    with n heN hn
  let N := size β q n
  have hN : 0 < N := side_size_pos β q hn
  have hgrN : ∀ i j, 0 < side β n q i j := side_pos hn
  let E := repBad hq N (side β n q) f (fun z => φ (g z)) (ε/2)
  let B := {Z : Config d N | ε < |(N:ℝ)⁻¹ * ∑ i, φ (pathOf (odeField s 1) T Z i) -
      ∫ x, φ (g x) ∂densMeas f|}
  let A := {Z : Config d N | ENNReal.ofReal r ≤ avgError s T Φ Z}
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (((measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      φ.continuous.measurable.comp (trace_meas hs T i))).sub measurable_const).abs)
  have hA' : MeasurableSet A := measurableSet_le measurable_const (measurable_avgError hs hΦ)
  refine (measure_mono (show B ⊆ A ∪ (B \ A) from fun z hz =>
    or_iff_not_imp_left.mpr (fun ha => ⟨hz,ha⟩))).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl ?_))
  refine (arrayLaw_le hq (Ξ n) (hB.diff hA')
    ({ξ | ¬ NoiseOK θ ξ.2.1 ξ.2.2} ∪ Prod.fst ⁻¹' E) ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl
      (Measure.le_map_apply measurable_fst.aemeasurable _)))
  intro e ξ hx
  by_cases hnoise : NoiseOK θ ξ.2.1 ξ.2.2
  · exact Or.inr (by_contra fun hξ => (not_le_of_gt hx.1) (path_bound hΦ hb φ hL0 hγ
      D hD hε hctrl hN hgrN heN.le ξ hnoise hξ e (lt_of_not_ge hx.2)))
  exact Or.inl hnoise


end KineticRiesz.Pro.EqualGrid
