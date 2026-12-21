module
public import KineticRiesz.Ext.KRFinal.Core
public import KineticRiesz.Ext.KRFinal.Interior
public import KineticRiesz.Ext.KRObs.Grid
public import KineticRiesz.Ext.KRObs.Smooth
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}
open KineticRiesz.LaneH
def inside (δ : FailData d) (j : ℕ) (o : Bool) (x : KRObs.Active d) : Prop :=
  ‖x.1‖ < radIn j δ.ρC ∧ ‖x.2.1‖ < radIn j δ.ρP ∧
    0 < ‖x.2.2.1‖ ∧ 0 < δ.π ‖x.2.2.1‖ ∧ 0 < δ.g (‖x.2.2.1‖⁻¹ • x.2.2.1) ∧
    |side o - x.2.2.2| < 1/4

theorem in_window {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) {j : ℕ} (hj : 1 ≤ j)
    {o : Bool} {x : KRObs.Active d} (hx : x ∈ window δ j o) : inside δ j o x := by
  obtain ⟨q,⟨⟨hc,hp⟩,⟨hr,hπ,hm,hmg,hu,hug,_⟩,ht⟩,rfl⟩ := hx
  have h := (show (0:ℝ) < 1/(j+2:ℝ) by positivity)
  have h1 := h.trans_le hπ
  have h2 := h.trans_le hmg
  have h3 := h.trans_le hug
  have h4 := hc.trans_lt (rad_next hδ.1 hj)
  have h5 := hp.trans_lt (rad_next hδ.2.1 hj)
  have h6 : |q.2.2| < 1/4 := lt_of_le_of_lt ht (sub_lt_self _ (by positivity))
  cases o <;> simp [inside, coord, turned, pick, norm_smul,Real.norm_eq_abs, abs_of_pos hr, hm,hu,
    h1,h2,h3,h4,h5,h6,hr,inv_smul_smul₀ hr.ne'] <;> simpa using h6

theorem inside_mem {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    {j : ℕ} {o : Bool} {x : KRObs.Active d} (h : inside δ j o x) :
    {y | inside δ j o y} ∈ 𝓝 x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hpair,_⟩ := hδ
  obtain ⟨hπ,_,_,_,_,_,_,_,_,ε,hcap⟩ := hpair hd
  have a := hπ.continuous
  have c := hcap.2.2.2.1.continuous
  obtain ⟨ha,hb,hc,he,hf,hi⟩ := h
  have w : Continuous (fun y : KRObs.Active d => y.2.2.1) := by fun_prop
  have ww := w.norm.continuousAt (x := x)
  have z := c.continuousAt.comp ((ww.inv₀ hc.ne').smul (w.continuousAt (x := x)))
  have t : Continuous (fun y : KRObs.Active d => |side o - y.2.2.2|) := by fun_prop
  have v : Continuous (fun y : KRObs.Active d => ‖y.2.1‖) := by fun_prop
  have u : Continuous (fun y : KRObs.Active d => ‖y.1‖) := by fun_prop
  filter_upwards [u.continuousAt.tendsto.eventually (gt_mem_nhds ha),
    v.continuousAt.tendsto.eventually (gt_mem_nhds hb),ww.tendsto.eventually (lt_mem_nhds hc),
    (a.continuousAt.comp ww).tendsto.eventually (lt_mem_nhds he),
    z.tendsto.eventually (lt_mem_nhds hf), t.continuousAt.tendsto.eventually (gt_mem_nhds hi)]
    with y a b c e f i using ⟨a,b,c,e,f,i⟩

theorem window_weight {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    {j : ℕ} {o : Bool} {x : KRObs.Active d} (h : inside δ j o x) :
    ContinuousAt (activeWeight δ j o) x ∧ 0 < activeWeight δ j o x := by
  obtain ⟨ha,hb,hc,he,hf,hi⟩ := h
  obtain ⟨r,t,a,b,m,l,u,v,_,_,hpair,_⟩ := hδ
  obtain ⟨hπ,_,_,_,_,_,_,_,_,ε,hcap⟩ := hpair hd
  have hn : ‖‖x.2.2.1‖⁻¹ • x.2.2.1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
  have hw := polar_interior hπ.continuous hcap.2.2.2.1.continuous hc hn he hf
  rw [smul_inv_smul₀ hc.ne'] at hw
  have f1 := factor_at (x := x) continuous_fst (restr_interior r a.continuous m l ha)
  have f2 := factor_at (x := x) continuous_snd.fst (restr_interior t b.continuous u v hb)
  have f3 := factor_at (x := x) continuous_snd.snd.fst hw
  let T := fun y : KRObs.Active d => (dur o).indicator (fun _ => (2 : ℝ≥0∞)) y.2.2.2
  have e : ∀ᶠ y in 𝓝 x, (2 : ℝ≥0∞) = T y := by
    have z : Continuous (fun y : KRObs.Active d => |side o - y.2.2.2|) := by fun_prop
    filter_upwards [z.continuousAt.tendsto.eventually (gt_mem_nhds hi)] with y hy
    obtain ⟨h1,h2⟩ := abs_lt.mp hy
    exact (indicator_of_mem (show y.2.2.2 ∈ dur o from ⟨by linarith, by linarith⟩)
      (fun _ => (2 : ℝ≥0∞))).symm
  have f4 : ContinuousAt T x ∧ 0 < T x ∧ T x ≠ ⊤ :=
    ⟨continuousAt_const.congr e,by rw [← e.self_of_nhds]; norm_num,by rw [← e.self_of_nhds]; norm_num⟩
  have ff := finite_mul_at f1 (finite_mul_at f2 (finite_mul_at f3 f4))
  exact ⟨ff.1,ff.2.1⟩
end KineticRiesz.Pro.Round
