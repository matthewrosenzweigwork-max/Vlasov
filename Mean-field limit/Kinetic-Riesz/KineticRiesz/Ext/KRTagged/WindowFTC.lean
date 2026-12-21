module
public import KineticRiesz.Pro.MainCWindow
public import KineticRiesz.Ext.KRIBP.Chain

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Interval NNReal
namespace KineticRiesz.Pro.Tagged.Material
open KineticRiesz.Pro.MainC
variable {d : ℕ}

theorem continuous_moving {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : P → ℝ → E} (hg : Continuous (Function.uncurry g))
    {a b : P → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p => ∫ u in a p..b p, g p u) := by
  have hc (p) : Continuous (g p) := hg.comp (continuous_const.prodMk continuous_id)
  have ht (v : P → ℝ) (hv : Continuous v) :
      Continuous (fun p => ∫ u in (0:ℝ)..v p, g p u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) hg hv
  refine ((ht b hb).sub (ht a ha)).congr fun p => ?_
  exact intervalIntegral.integral_interval_sub_left ((hc p).intervalIntegrable _ _)
    ((hc p).intervalIntegrable _ _)

theorem scalar_window {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    HasDerivAt (window g h) (g t - h⁻¹ * ∫ u in max (t-h) 0..t, g u) t := by
  have hr : HasDerivWithinAt (window g h)
      (g t - h⁻¹ * ∫ u in max (t-h) 0..t, g u) (Ici t) t := by
    rcases lt_or_ge t h with ht|ht
    · have hd := weighted_moving hg (hasDerivAt_const t (0:ℝ)) hh (Or.inl rfl)
      rw [max_eq_right (by linarith : t-h ≤ 0)]
      refine (hd.congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [gt_mem_nhds ht] with r hr
      rw [window,max_eq_right (by linarith : r-h ≤ 0)]
    · have hd := weighted_moving hg ((hasDerivAt_id' t).sub_const h) hh (Or.inr rfl)
      rw [max_eq_left (by linarith : 0 ≤ t-h)]
      refine hd.hasDerivWithinAt.congr (fun r hr => ?_) ?_
      · rw [window,max_eq_left (by linarith [mem_Ici.mp hr] : 0 ≤ r-h)]
      · rw [window,max_eq_left (by linarith : 0 ≤ t-h)]
  exact (window_left hg hh t).union hr |>.hasDerivAt (by simp [Iic_union_Ici])

def win (g : ℝ → Pos d) (h t : ℝ) := ∫ u in max (t-h) 0..t, (1-(t-u)/h) • g u

def avg (g : ℝ → Pos d) (h t : ℝ) := (1/h) • ∫ u in max (t-h) 0..t, g u

theorem avg_cont {g : ℝ → Pos d} (hg : Continuous g) (h : ℝ) :
    Continuous (avg g h) :=
  (continuous_const (y := (1:ℝ)/h)).smul (continuous_moving (g := fun _ : ℝ => g) (a := fun t : ℝ => max (t-h) 0)
    (hg.comp continuous_snd) (by fun_prop) continuous_id)

theorem window_increment {g : ℝ → Pos d} (hg : Continuous g) {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    win g h b - win g h a = ∫ u in a..b, g u - avg g h u := by
  ext i
  let L : Pos d →L[ℝ] ℝ := PiLp.proj 2 _ i
  have hgi := L.continuous.comp hg
  have hw (v : ℝ) : L (win g h v) = window (L ∘ g) h v := by
    unfold win window
    rw [← L.intervalIntegral_comp_comm ((show Continuous (fun u => (1-(v-u)/h) • g u)
      by fun_prop).intervalIntegrable _ _)]
    simp
  have ha (v : ℝ) : L (avg g h v) = h⁻¹ * ∫ u in max (v-h) 0..v, (L ∘ g) u := by
    rw [avg,map_smul,← L.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)]
    simp
  have hi : Continuous fun u => g u - avg g h u := hg.sub (avg_cont hg h)
  change L (win g h b - win g h a) = L (∫ u in a..b, g u - avg g h u)
  rw [map_sub,hw,hw,← L.intervalIntegral_comp_comm (hi.intervalIntegrable _ _)]
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => by
    rw [map_sub,ha]; exact scalar_window hgi hh u) ((L.continuous.comp hi).intervalIntegrable _ _)

#print axioms window_increment
end KineticRiesz.Pro.Tagged.Material
