module
public import KineticRiesz.Ext.SF14.Variation
public import KineticRiesz.Impl.LaneC.LemPairRow8
public import KineticRiesz.Frozen.Shared.densMeas

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.SF
open KineticRiesz.Fluct KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneC.PairFlow
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {t : Icc (0:ℝ) T} {L : ℝ≥0} {h r : ℝ}

theorem Window.deriv_pt (W : Window K χ f Z L t h)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hr : 0 < r)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y y', ‖Kr K χ r y' - Kr K χ r y‖ ≤ M * ‖y' - y‖)
    (z : Phase d × Phase d) :
    ‖velPairFDeriv (scoreFreeB K χ Z r h t) z.1 z.2‖ₑ ≤
      ENNReal.ofReal (4*M*h) * occ Z t h (2*r) z := by
  let v := (z.1.2,z.2.2)
  unfold velPairFDeriv
  refine vector_local ?_
  filter_upwards [ball_mem_nhds v (by positivity : 0 < r / 4)] with v' hv'
  rw [mem_ball,dist_eq_norm] at hv'
  let F := fun (v' : Pos d × Pos d) (u : ℝ) => taper t h u •
    scoreFreeIntegrand K χ Z r t u (withVel z v').1 (withVel z v').2
  let D := fun u => ENNReal.ofReal (4*M*h) * ind Z t (2*r) u z
  have hi (v' : Pos d × Pos d) : IntervalIntegrable (F v') volume (start t h) (t:ℝ) :=
    W.timed_ii hK2 hr (show Continuous (taper t h) by unfold taper; fun_prop) _ _
  have hp : 0 < h := W.pos
  change ‖(∫ u in start t h..(t:ℝ), F v' u) - ∫ u in start t h..(t:ℝ), F v u‖ₑ ≤
    ENNReal.ofReal (4*M*h) * occ Z t h (2*r) z * ‖v' - v‖ₑ
  rw [mul_comm _ ‖v' - v‖ₑ,occ,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine vector_integral (D := D) (start_le t W.pos) hi fun u hu => ?_
  have hdisp : ‖rel Z t (withVel z v') u - rel Z t z u‖ ≤ 4 * ((t:ℝ) - u) * ‖v'-v‖ :=
    (pairPath_disp W.path W.force (zero_lip W.cut K) (le_refl 2)
      (start_le t W.pos) (width t h) W.small W.le z v' hu).2.1
  have htu : (t:ℝ) - u ≤ h := (sub_le_sub_left hu.1 _).trans (width t h)
  have hd : ‖rel Z t (withVel z v') u - rel Z t z u‖ ≤ 4*h*‖v'-v‖ :=
    hdisp.trans (by gcongr)
  have he : withVel z v = z := rfl
  simp only [F,he,kernel_eq,D,← smul_sub]
  let x := rel Z t z u
  let x' := rel Z t (withVel z v') u
  by_cases hx : x ∈ closedBall (0:Pos d) (2*(2*r))
  · rw [ind,indicator_of_mem hx,Pi.one_apply,mul_one,
      ← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_smul,Real.norm_eq_abs]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (taper_bound t W.pos u hu)) ?_
    refine le_trans (hM x x') ?_
    refine le_trans (mul_le_mul_of_nonneg_left hd hM0) ?_
    exact le_of_eq (by ring)
  have hx1 : 2*(2*r) < ‖x‖ := by simpa [mem_closedBall] using hx
  have hx2 : 2*r < ‖x'‖ := by
    have hδ : 4*h*‖v'-v‖ ≤ 4*1*‖v'-v‖ := by have := W.le; gcongr
    have hn := norm_sub_norm_le x x'
    rw [norm_sub_rev] at hn
    change ‖x' - x‖ ≤ _ at hd
    linarith
  rw [Kr_eq_zero_of_far W.cut hr x (by linarith),Kr_eq_zero_of_far W.cut hr x' hx2,
    sub_self,smul_zero,enorm_zero]
  exact bot_le

#print axioms Window.deriv_pt
end KineticRiesz.Pro.SF
