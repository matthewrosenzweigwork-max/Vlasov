module
public import KineticRiesz.Pro.CorEqualQuadrature
public import KineticRiesz.Impl.LaneA.LemEstCloseEv
public import KineticRiesz.Impl.LaneA.LemEstC2Field

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA
open KineticRiesz.Impl.LaneA.LemEstSelf
open scoped ENNReal NNReal

variable {d q : ℕ} {hq : 2*q ≤ d} {s β : ℝ}

theorem exact_self_force_rate (hq0 : 0 < q) (hs0 : 0 ≤ s) (hβ : 0 < β)
    (hrate : β*max (s-q) 0 < 1) {K : Set (Pos d)} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ n, 0 ≤ e n) ∧
      ∀ᶠ n : ℕ in atTop, ∀ i : Fin n, ∀ x ∈ K, (∀ l, δ ≤ planeRadius q hq l x) →
        ‖iteratedFDeriv ℝ k (selfForce s q hq (count β q n) (side β n q i)) x‖ ≤ e n := by
  let a : ℝ := s + max ((q:ℝ)-s) 0
  have ha0 : 0 ≤ a := add_nonneg hs0 (le_max_right _ _)
  have haq : β*(a-q) < 1 := by
    have ha : a-q = max (s-(q:ℝ)) 0 := by
      dsimp [a]
      rcases le_total s q with h|h
      · rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring
    rwa [ha]
  obtain ⟨C,hC,hkey⟩ := ThClass.selfForce_iteratedFDeriv_le q hq hq0 s hs0 K hK δ hδ k
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr := (((tendsto_selfRate q haq).comp hcast).const_mul C).abs
  refine ⟨fun n => |C*selfRate β a q n|,by simpa only [Function.comp_apply,mul_zero,abs_zero] using hr,fun _ => abs_nonneg _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  intro i x hxK hxδ
  let m := ⌈(n:ℝ)^β⌉₊
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hmpos : 0 < m := side_pos (β:=β) hn i ⟨0,hq0⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast hmpos
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hmpos
  obtain ⟨hmlo,hmhi⟩ := ceil_window hβ.le hn
  have hmb : (m:ℝ) ≤ 5*(n:ℝ)^β := hmhi.trans (by
    have := Real.rpow_nonneg hn0.le β
    linarith)
  have hb := hkey (count β q n) (side β n q i) m (side_pos hn i) (fun _ => le_rfl) x hxK hxδ
  have hD : 0 < ((n:ℝ)/2)*((n:ℝ)^β/2)^q := by positivity
  have hN : ((n:ℝ)/2)*((n:ℝ)^β/2)^q ≤ (count β q n:ℝ) := by
    unfold count
    push_cast
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hmlo q)
      (by positivity) hn0.le
  have hNinv := inv_anti₀ hD hN
  have hlog : 1+Real.log m ≤ 1+Real.log (5*(n:ℝ)^β) :=
    add_le_add_right (Real.log_le_log hm0 hmb) _
  have hlog0 : 0 ≤ 1+Real.log m := by linarith [Real.log_nonneg hm1]
  have hpow := Real.rpow_le_rpow hm0.le hmb ha0
  have hbase : 0 ≤ C * (((n:ℝ)/2)*((n:ℝ)^β/2)^q)⁻¹ :=
    mul_nonneg hC (inv_nonneg.2 hD.le)
  refine hb.trans ((?_ : C * (count β q n:ℝ)⁻¹ * (1+Real.log m) * (m:ℝ)^a ≤
      C * selfRate β a q n).trans (le_abs_self _))
  unfold selfRate
  calc
    _ ≤ C * (((n:ℝ)/2)*((n:ℝ)^β/2)^q)⁻¹ * (1+Real.log (5*(n:ℝ)^β)) *
        (5*(n:ℝ)^β)^a :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hNinv hC) hlog hlog0 hbase)
        hpow (Real.rpow_nonneg hm0.le _) (mul_nonneg hbase (hlog0.trans hlog))
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem cutoff_self_equal (hq0 : 0 < q) (hs0 : 0 ≤ s) (hβ : 0 < β)
    (hrate : β*max (s-q) 0 < 1) {f₀ : Phase d → ℝ} {Tst : ℝ} {ζ : Pos d → ℝ}
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ n, 0 ≤ e n) ∧
      ∀ᶠ n : ℕ in atTop, ∀ i : Fin n, ∀ x,
        ‖ζ x • selfForce s q hq (count β q n) (side β n q i) x‖ ≤ e n := by
  obtain ⟨hcd,_,hcs,⟨δ,hδ,hζ0⟩,_⟩ := hζ
  have hrad : ∀ x ∈ tsupport ζ, ∀ l, δ ≤ planeRadius q hq l x := by
    intro x hx l
    by_contra hlt
    push Not at hlt
    have ho : IsOpen {y : Pos d | planeRadius q hq l y < δ} :=
      isOpen_lt (continuous_planeRadius q hq l) continuous_const
    have he : ζ =ᶠ[𝓝 x] 0 := by
      filter_upwards [ho.mem_nhds hlt] with y hy
      exact hζ0 y ⟨l,hy⟩
    exact (notMem_tsupport_iff_eventuallyEq.2 he) hx
  obtain ⟨e,he,he0,hEv⟩ := exact_self_force_rate hq0 hs0 hβ hrate hcs hδ 0
  obtain ⟨M,hM⟩ := hcs.exists_bound_of_continuous hcd.continuous
  refine ⟨fun n => |M| * e n,by simpa only [mul_zero] using he.const_mul (|M|),
    fun n => mul_nonneg (abs_nonneg _) (he0 n),?_⟩
  filter_upwards [hEv] with n hN
  intro i x
  by_cases hx : x ∈ tsupport ζ
  · have hS := hN i x hx (hrad x hx)
    rw [norm_iteratedFDeriv_zero] at hS
    rw [norm_smul]
    exact mul_le_mul ((hM x).trans (le_abs_self _)) hS (norm_nonneg _) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,norm_zero]
    exact mul_nonneg (abs_nonneg _) (he0 n)

end KineticRiesz.Pro.EqualGrid
