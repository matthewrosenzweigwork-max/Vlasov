module
public import KineticRiesz.Ext.KRFinal.Uniform
public import KineticRiesz.Impl.LaneC.FailIII.CpPi
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}
theorem rad_lt {ρ : ℝ} (h : 0 < ρ) (j : ℕ) : radIn j ρ < ρ := by
  obtain ⟨h1,h2⟩ := restr_factor j
  unfold radIn
  nlinarith

theorem rad_next {ρ : ℝ} (h : 0 < ρ) {j : ℕ} (hj : 1 ≤ j) :
    radIn (j-1) ρ < radIn j ρ := by
  unfold radIn
  apply mul_lt_mul_of_pos_right _ h
  apply sub_lt_sub_left
  apply one_div_lt_one_div_of_lt (by positivity)
  gcongr
  omega

theorem restr_interior {f : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hc : Continuous fun x : Pos d => f ‖x‖)
    (hp : ∀ x : Pos d, ‖x‖ < ρ → 0 < f ‖x‖) (hz : ∀ x : Pos d, ρ ≤ ‖x‖ → f ‖x‖ = 0)
    {j : ℕ} {x : Pos d} (hx : ‖x‖ < radIn j ρ) :
    ContinuousAt (restrDens f (radIn j ρ)) x ∧ 0 < restrDens f (radIn j ρ) x := by
  have h0 := rad_lt hρ j
  have hi := integral_ball_pos (d := d) f (r := radIn j ρ)
    ((norm_nonneg _).trans_lt hx) h0 hc (fun y => by
      rcases lt_or_ge ‖y‖ ρ with h | h
      · exact (hp y h).le
      · exact (hz y h).ge) hp
  have e : ∀ y : Pos d, ‖y‖ < radIn j ρ → restrDens f (radIn j ρ) y =
      f ‖y‖ / ∫ z : Pos d in closedBall 0 (radIn j ρ), f ‖z‖ :=
    fun _ hy => indicator_of_mem (by simpa [mem_closedBall] using hy.le) _
  constructor
  · apply ContinuousAt.congr (hc.continuousAt.div_const _)
    filter_upwards [continuous_norm.continuousAt.tendsto.eventually (gt_mem_nhds hx)]
      with y hy using (e y hy).symm
  rw [e x hx]
  exact div_pos (hp _ (hx.trans h0)) hi
theorem polar_interior {π : ℝ → ℝ} {g : Pos d → ℝ} (hπ : Continuous π) (hg : Continuous g)
    {p : ℝ} {n : Pos d} (hp : 0 < p) (hn : ‖n‖ = 1) (hp' : 0 < π p) (hn' : 0 < g n) :
    ContinuousAt (polarDens π g) (p • n) ∧ 0 < polarDens π g (p • n) := by
  have e : ‖p • n‖ = p := by simp [norm_smul,hn,abs_of_pos hp]
  have h : ‖p • n‖ ≠ 0 := by rw [e]; exact hp.ne'
  have a := continuous_norm.continuousAt (x := p • n)
  unfold polarDens
  constructor
  · exact ((hπ.continuousAt.comp a).mul
      (hg.continuousAt.comp ((a.inv₀ h).smul continuousAt_id))).mul
      (a.rpow_const (Or.inl h))
  rw [e,inv_smul_smul₀ hp.ne']
  exact mul_pos (mul_pos hp' hn') (Real.rpow_pos_of_pos hp _)

theorem finite_mul_at {E : Type*} [TopologicalSpace E] {f g : E → ℝ≥0∞} {x : E}
    (hf : ContinuousAt f x ∧ 0 < f x ∧ f x ≠ ⊤)
    (hg : ContinuousAt g x ∧ 0 < g x ∧ g x ≠ ⊤) :
    ContinuousAt (fun y => f y * g y) x ∧ 0 < f x * g x ∧ f x * g x ≠ ⊤ :=
  ⟨ENNReal.Tendsto.mul hf.1.tendsto (Or.inl hf.2.1.ne') hg.1.tendsto (Or.inl hg.2.1.ne'),
    ENNReal.mul_pos hf.2.1.ne' hg.2.1.ne', ENNReal.mul_ne_top hf.2.2 hg.2.2⟩

theorem factor_at {E A : Type*} [TopologicalSpace E] [TopologicalSpace A] {f : A → ℝ}
    {x : E} {g : E → A} (hg : Continuous g) (h : ContinuousAt f (g x) ∧ 0 < f (g x)) :
    ContinuousAt (fun y => ENNReal.ofReal (f (g y))) x ∧
    0 < ENNReal.ofReal (f (g x)) ∧ ENNReal.ofReal (f (g x)) ≠ ⊤ :=
  ⟨ENNReal.continuous_ofReal.continuousAt.comp (h.1.comp hg.continuousAt),
    ENNReal.ofReal_pos.mpr h.2,ENNReal.ofReal_ne_top⟩
end KineticRiesz.Pro.Round
