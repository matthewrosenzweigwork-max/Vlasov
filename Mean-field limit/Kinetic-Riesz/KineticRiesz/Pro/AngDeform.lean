module

public import KineticRiesz.Impl.LaneE.N6TopOne
public import KineticRiesz.Impl.LaneE.C4Boot8

/-!
# Inverse deformation from an integral along one trajectory

Adapt the backward variational inequality in N6TopOne to coefficients
evaluated on a single characteristic. Identify the given inverse with
the smooth inverse in the construction of N6TopFlow.n6_setup.
-/
set_option autoImplicit false
@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4
open Set MeasureTheory
open KineticRiesz.Impl.LaneD.JointCont
open N6Top
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem path_variation {H Z : ℝ → B → B} (hZ : JC Z) {t : ℝ} (ht : 0 ≤ t)
    (hvar : ∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z))
    (z : B) {κ : ℝ → ℝ} (hκ : Continuous κ) (hκb : ∀ r ∈ Icc (0 : ℝ) t, ‖fderiv ℝ (H r) (Z r z)‖ ≤ κ r)
    : ‖fderiv ℝ (Z 0) z‖ ≤ Real.exp (∫ r in (0 : ℝ)..t, κ r) := by
  have hZ1 : Continuous (fun u => fderiv ℝ (Z u) z) :=
    (JC.fderiv hZ).continuous.comp (continuous_id.prodMk continuous_const)
  have hφ : Continuous (fun u => ‖fderiv ℝ (Z u) z‖) := continuous_norm.comp hZ1
  refine gronwall_back_var hφ hκ ht (fun u hu => (norm_nonneg _).trans (hκb u hu)) fun u hu => ?_
  rw [hvar u z]
  have hint : IntervalIntegrable (fun r => κ r * ‖fderiv ℝ (Z r) z‖) volume u t :=
    (hκ.mul hφ).intervalIntegrable _ _
  have h1 : ‖(1 : B →L[ℝ] B)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)‖ ≤
      ∫ r in u..t, κ r * ‖fderiv ℝ (Z r) z‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hu.2 (ae_of_all _ fun r hr => ?_) hint
    have hr' : r ∈ Icc (0 : ℝ) t := ⟨hu.1.trans hr.1.le, hr.2⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hκb r hr') (norm_nonneg _))
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

variable {d : ℕ}

theorem ang_cont {s b : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (z : Phase d) :
    ContinuousOn (fun u => ‖fderiv ℝ (rieszFieldSmooth s (f u)) (Φ u z).1‖) (Icc (0 : ℝ) b) := by
  rcases lt_or_ge 0 b with hb | hb
  · have hF : JC (LaneD.LocalKappa.extField s hb.le f) :=
      (LaneD.LocalKappa.extField_reg (κ := 1) hs hb hf).1
    have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
    have hc : ContinuousOn (fun t => Φ t z) (Icc 0 b) :=
      fun t ht => (hΦ'.2 z t ht).continuousWithinAt
    refine ((JC.fderiv hF).continuous.comp_continuousOn
      (continuousOn_id.prodMk hc.fst)).norm.congr ?_
    intro u hu
    simp only [Function.comp_apply, id_eq, LaneD.LocalKappa.extField_of_mem s hb.le f hu]
  · have hsub : (Icc (0 : ℝ) b).Subsingleton := by
      intro x hx y hy
      exact le_antisymm (hx.2.trans (hb.trans hy.1)) (hy.2.trans (hb.trans hx.1))
    exact hsub.continuousOn _

theorem ang_int {s b : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (z : Phase d) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) b) :
    IntervalIntegrable (fun u => ‖fderiv ℝ (rieszFieldSmooth s (f u)) (Φ u z).1‖) volume 0 a := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ha.1]
  exact (ang_cont hs hf hΦ z).mono (Icc_subset_Icc le_rfl ha.2)

theorem ang_deform {s b : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {Yi : ℝ → Phase d → Phase d}
    (hYi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) b)
    (w : Phase d) {K : ℝ}
    (hK : ∫ u in (0 : ℝ)..a, ‖fderiv ℝ (rieszFieldSmooth s (f u)) (Φ u (Yi a w)).1‖ ≤ K) :
    ‖fderiv ℝ (Yi a) w‖ ≤ Real.exp (2 * a + K) := by
  rcases ha.1.eq_or_lt with h0 | ha0
  · subst a
    have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
    have hi : Yi 0 = id := funext fun z => (hΦ'.1 (Yi 0 z)).symm.trans (hYi 0 ha z)
    rw [hi, fderiv_id]
    rw [intervalIntegral.integral_same] at hK
    exact ContinuousLinearMap.norm_id_le.trans (Real.one_le_exp (by linarith))
  have hb := ha0.trans_le ha.2
  obtain ⟨hJC, hbd⟩ := LaneD.LocalKappa.extField_reg (κ := 1) hs hb hf
  let F := LaneD.LocalKappa.extField s hb.le f
  have hF : JC F := hJC
  have hHk : LaneD.LocalKappa.kinF 1 F = FlowFin.kinV F := by
    funext t p; simp [LaneD.LocalKappa.kinF, FlowFin.kinV]
  have hH := LaneD.LocalKappa.kinF_bdd hJC hbd 1
  rw [hHk] at hH
  obtain ⟨Y, I, hYeq, -, hinv, hYs, hYc, -, hDY, -⟩ := LaneA.LocalFlow.flow_smooth hH
  have hHJ : JC (FlowFin.kinV F) := ⟨hH.1, hH.2.1⟩
  have hYJ : JC Y := ⟨fun t => (hYs t).1, hYc⟩
  have hG : LaneA.LocalFlow.IsGFlow (LaneD.LocalKappa.kinF 1 F) Y := by
    rw [hHk]
    exact ⟨fun z => hYJ.continuous.comp (continuous_id.prodMk continuous_const), hYeq⟩
  obtain ⟨L,hL⟩ := LaneD.LocalKappa.kinF_lipschitz hJC hbd 1
  have hΦY := LaneD.LocalKappa.charFlow_unique le_rfl hb.le hJC.continuous
    (fun t ht => LaneD.LocalKappa.extField_of_mem s hb.le f ht) hL hG hΦ
  have he : Yi a = I a := by
    funext z
    apply (hinv a).1.injective
    rw [← hΦY a ha, hYi a ha z, hΦY a ha, (hinv a).2 z]
  let Z := fun r => Y r ∘ I a
  obtain ⟨hZ, hvar, -⟩ := LaneD.L4Flow.l4_flow hHJ hYJ hinv hYs hDY a
  have hZ0 : Z 0 = Yi a := by
    funext z
    simp only [he, Z, Function.comp_apply, hYeq 0, intervalIntegral.integral_same, add_zero]
  let W := fun r => ‖fderiv ℝ (F r) (Z r w).1‖
  have hc : Continuous W := by
    have hz : Continuous (fun r => Z r w) :=
      (JC.continuous hZ).comp (continuous_id.prodMk continuous_const)
    exact ((JC.fderiv hF).continuous.comp (continuous_id.prodMk hz.fst)).norm
  have hint : ∫ u in (0 : ℝ)..a, W u ≤ K := by
    refine le_trans (le_of_eq (intervalIntegral.integral_congr ?_)) hK
    intro u hu
    rw [uIcc_of_le ha.1] at hu
    have hu' : u ∈ Icc (0 : ℝ) b := ⟨hu.1, hu.2.trans ha.2⟩
    have hf' : F u = rieszFieldSmooth s (f u) :=
      LaneD.LocalKappa.extField_of_mem s hb.le f hu'
    simp only [W, Z, Function.comp_apply, hf', he, hΦY u hu']
  rw [← hZ0]
  refine (path_variation hZ ha.1 hvar w (continuous_const.add hc)
    (κ := fun u => 2 + W u) ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro r _
    have hd := LaneE.charField_hasFDerivAt ((hF.1 r).differentiable (by simp)) (Z r w)
    change ‖fderiv ℝ (fun p : Phase d => (p.2, F r p.1)) (Z r w)‖ ≤ 2 + W r
    rw [hd.fderiv]
    refine (LaneE.charField_deriv_norm _ le_rfl).trans (max_le ?_ ?_)
    · exact le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_add_of_nonneg_right (norm_nonneg _))
    · exact le_add_of_nonneg_left (by norm_num)
  · rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable 0 a),
      intervalIntegral.integral_const, smul_eq_mul]
    linarith

#print axioms ang_deform
#print axioms ang_int
end KineticRiesz.Impl.LaneE.C4
