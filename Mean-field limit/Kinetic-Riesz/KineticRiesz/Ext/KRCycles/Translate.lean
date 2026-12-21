module
public import KineticRiesz.Ext.KRFinal.Active
public import KineticRiesz.Impl.LaneC.FailIII.I3DkCore
public import KineticRiesz.Impl.LaneC.FailIII.SecCp
public import KineticRiesz.Impl.LaneC.FailIII.ShearVol
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
variable {d : ℕ} {δ : FailData d} {s : ℝ}

@[expose] def cpWt (δ : FailData d) (j : ℕ) (x : Phase d) :=
  ENNReal.ofReal (restrDens δ.rC (radIn j δ.ρC) x.1 * restrDens δ.rP (radIn j δ.ρP) x.2)

theorem cpWt_data (hδ : IsFailData d s δ) (j : ℕ) :
    Measurable (cpWt δ j) ∧ cpLaw δ j = volume.withDensity (cpWt δ j) := by
  have hδ' := hδ
  obtain ⟨_,_,hC,hP,hCpos,hC0,hPpos,hP0,_⟩ := hδ'
  have mC := measurable_restrDens hC.continuous (radIn j δ.ρC)
  have mP := measurable_restrDens hP.continuous (radIn j δ.ρP)
  have c0 : ∀ x : Pos d, 0 ≤ δ.rC ‖x‖ := fun x => by
    rcases lt_or_ge ‖x‖ δ.ρC with a|a
    · exact (hCpos x a).le
    · exact (hC0 x a).ge
  refine ⟨((mC.comp measurable_fst).mul (mP.comp measurable_snd)).ennreal_ofReal,?_⟩
  rw [cpLaw_eq_densLaw hδ j, show (1 - 1 / ((j : ℝ) + 2)) * δ.ρC = radIn j δ.ρC from rfl,
    show (1 - 1 / ((j : ℝ) + 2)) * δ.ρP = radIn j δ.ρP from rfl]
  unfold densLaw
  rw [prod_withDensity mC.ennreal_ofReal mP.ennreal_ofReal, ← Measure.volume_eq_prod]
  congr 1
  funext x
  exact (ENNReal.ofReal_mul (restrDens_nonneg c0 _ _)).symm

@[expose] def shifted (u : Pos d) (t : ℝ) (x : Phase d) : Phase d :=
  (x.1 + t • (x.2 + u), x.2 + u)

theorem mp_shifted (u : Pos d) (t : ℝ) :
    MeasurePreserving (shifted u t) volume volume := by
  apply (measurePreserving_shear1 t).comp (f := fun x : Phase d => (x.1,x.2 + u))
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (measurePreserving_add_right volume u)

@[expose] def fixed (δ : FailData d) (u : Pos d) (y : Phase d) :=
  ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - u‖)

theorem m_fixed (hδ : IsFailData d s δ) :
    Measurable (fun z : Pos d × Phase d => fixed δ z.1 z.2) := by
  obtain ⟨_,_,hC,hP,_⟩ := hδ
  exact ((hC.continuous.comp (continuous_fst.comp continuous_snd)).measurable.mul
    (hP.continuous.comp ((continuous_snd.comp continuous_snd).sub continuous_fst)).measurable).ennreal_ofReal

theorem cpWt_shift (hδ : IsFailData d s δ) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∃ η : ℝ, 0 < η ∧ ∀ u : Pos d, ‖u‖ ≤ B → ∀ t : ℝ, |t| < η →
      ∀ x, cpWt δ j x ≤ ENNReal.ofReal (Real.exp ε) * fixed δ u (shifted u t x) := by
  have hε' : 0 < Real.exp (ε/2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  filter_upwards [eventually_Zinv_le hδ hε'] with j hj
  obtain ⟨r,hr,h⟩ := density_ratio_pair hδ j hε'
  have hD : 0 < |radIn j δ.ρP| + |B| + 1 := by positivity
  refine ⟨r / (|radIn j δ.ρP| + |B| + 1), div_pos hr hD, fun u hu t ht x => ?_⟩
  have e := restr_prod_eq_indicator hδ j 1 (fun _ => x)
  simp only [Fin.prod_univ_one, Set.indicator, mem_ofPred_eq, forall_const, pow_one] at e
  unfold cpWt
  rw [e]
  split
  · rename_i hx
    obtain ⟨hxC,hxP⟩ := hx
    have hb := norm_add_le x.2 u
    have hs : ‖(shifted u t x).1 - x.1‖ < r := by
      simp only [shifted, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left
        (show ‖x.2 + u‖ ≤ |radIn j δ.ρP| + |B| + 1 by
          linarith [le_abs_self (radIn j δ.ρP), le_abs_self B]) (abs_nonneg t)).trans_lt
        ((lt_div_iff₀ hD).mp ht)
    have hv : ‖(shifted u t x).2 - u - x.2‖ < r := by simpa [shifted] using hr
    have hh := h x.1 x.2 _ _ hxC hxP hs hv
    rw [show 1 + (Real.exp (ε/2)-1) = Real.exp (ε/2) by ring] at hh hj
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hj) (ENNReal.ofReal_le_ofReal hh)).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_halves]
    exact le_rfl
  · exact bot_le

theorem shifted_integral (hδ : IsFailData d s δ) (j : ℕ) (u : Pos d) (t : ℝ)
    (ε : ℝ) (hle : ∀ x, cpWt δ j x ≤ ENNReal.ofReal (Real.exp ε) * fixed δ u (shifted u t x))
    {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F (shifted u t x) ∂cpLaw δ j) ≤
      ENNReal.ofReal (Real.exp ε) * ∫⁻ y, fixed δ u y * F y := by
  obtain ⟨hm, he⟩ := cpWt_data hδ j
  have mf : Measurable (fun y => fixed δ u y * F y) :=
    ((m_fixed hδ).comp (measurable_const.prodMk measurable_id)).mul hF
  have mp := mp_shifted u t
  rw [he, lintegral_withDensity_eq_lintegral_mul _ hm
    (show Measurable (fun x => F (shifted u t x)) from hF.comp mp.measurable)]
  have ee := lintegral_map mf mp.measurable (μ := volume)
  rw [mp.map_eq] at ee
  rw [ee, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => by rw [← mul_assoc]; exact mul_le_mul' (hle x) le_rfl

end KRCycles
end
