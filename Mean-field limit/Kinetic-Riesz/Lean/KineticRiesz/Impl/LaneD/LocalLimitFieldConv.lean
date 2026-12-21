module

public import KineticRiesz.Impl.LaneD.LocalLimitField
public import KineticRiesz.Impl.LaneH.MollKernelField
public import KineticRiesz.Impl.LaneH.MollKernelShift
public import Mathlib.Topology.Instances.ENat

/-!
# lem:local, node L5 (ε → 0), part F: convergence of the regularized fields (lane F)

Source: proof of lem:local, l.9787-9795 (the fields `-∇(g_s ⋆ χ_ε) ⋆ ρ^ε` converge to the field
of the limit).

* `continuous_enat_family`: a sequence converging uniformly on balls, with its limit placed at
  `⊤ : ℕ∞`, is jointly continuous on `ℕ∞ × Y`;
* `norm_integral_smul_sub_le`: an average under a probability density `χ` stays within `ε` of `v`
  when the integrand does on the support of `χ`;
* `tendsto_field`: if `ψ_n → ψ` with all derivatives, uniformly on balls and with uniform decay,
  and the mollifiers `χ_n` have shrinking supports, then
  `D^j F[χ_n ⋆ ψ_n] x → D^j F[ψ] x`.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set Filter Topology MeasureTheory Metric
open KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.FieldPackage
  KineticRiesz.Impl.LaneH.MollKernel
open scoped ContDiff

/-- A locally uniformly convergent sequence, with its limit at `⊤`, is jointly continuous. -/
theorem continuous_enat_family {Y E : Type} [NormedAddCommGroup Y] [NormedAddCommGroup E]
    {G : ℕ → Y → E} {G' : Y → E} (hG : ∀ n, Continuous (G n)) (hG' : Continuous G')
    (hU : ∀ R : ℝ, TendstoUniformlyOn G G' atTop (closedBall 0 R)) :
    Continuous (fun p : ℕ∞ × Y => if p.1 = ⊤ then G' p.2 else G p.1.toNat p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨i, y⟩ := p
  induction i using ENat.recTopCoe with
  | top =>
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 (hU (‖y‖ + 1)) (ε / 2) hε2)
    have hy : ∀ᶠ x in 𝓝 y, dist (G' x) (G' y) < ε / 2 ∧ x ∈ closedBall (0 : Y) (‖y‖ + 1) := by
      refine (Metric.tendsto_nhds.1 (hG'.tendsto y) _ hε2).and ?_
      filter_upwards [Metric.ball_mem_nhds y one_pos] with x hx
      rw [mem_closedBall_zero_iff]
      rw [mem_ball, dist_eq_norm] at hx
      have := norm_le_norm_add_norm_sub' x y
      linarith [norm_sub_rev x y]
    have hi : ∀ᶠ i in 𝓝 (⊤ : ℕ∞), (N : ℕ∞) < i := Ioi_mem_nhds (ENat.natCast_lt_top N)
    filter_upwards [hi.prod_nhds hy] with q hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    simp only [ite_true]
    by_cases htop : q.1 = ⊤
    · simp only [htop, ite_true]
      linarith
    · simp only [htop, ite_false]
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hm, ENat.toNat_natCast]
      rw [← hm, Nat.cast_lt] at hq1
      have h1 := hN m hq1.le q.2 hq3
      calc dist (G m q.2) (G' y) ≤ dist (G m q.2) (G' q.2) + dist (G' q.2) (G' y) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by rw [dist_comm] at h1; exact add_lt_add h1 hq2
        _ = ε := add_halves ε
  | coe n =>
    have ho : ({(n : ℕ∞)} : Set ℕ∞) ×ˢ (univ : Set Y) ∈ 𝓝 ((n : ℕ∞), y) :=
      prod_mem_nhds ((ENat.isOpen_singleton (ENat.natCast_ne_top n)).mem_nhds rfl) univ_mem
    refine ((hG n).comp continuous_snd).continuousAt.congr ?_
    filter_upwards [ho] with q hq
    obtain ⟨hq, -⟩ := hq
    rw [mem_singleton_iff] at hq
    simp only [Function.comp_apply, hq, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]

/-- An average under a probability density close to `v` on its support. -/
theorem norm_integral_smul_sub_le {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {χ : Pos d → ℝ} {u : Pos d → E} {v : E} {ε : ℝ} (hχc : Continuous χ)
    (hu : Continuous u) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∫ y, χ y = 1)
    (hε : ∀ y, χ y ≠ 0 → ‖u y - v‖ ≤ ε) : ‖(∫ y, χ y • u y) - v‖ ≤ ε := by
  have hχi : Integrable χ := MeasureTheory.integrable_of_integral_eq_one hχ1
  have hb : ∀ y, ‖χ y • (u y - v)‖ ≤ ε * χ y := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (hχ0 y)]
    rcases eq_or_ne (χ y) 0 with h | h
    · simp [h]
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hε y h) (hχ0 y)
  have hi1 : Integrable (fun y => χ y • (u y - v)) :=
    (hχi.const_mul ε).mono' (hχc.smul (hu.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ hb)
  have hi2 : Integrable (fun y => χ y • v) := hχi.smul_const v
  have e : (∫ y, χ y • u y) - v = ∫ y, χ y • (u y - v) := by
    have h : (fun y => χ y • u y) = fun y => χ y • (u y - v) + χ y • v :=
      funext fun y => by rw [← smul_add, sub_add_cancel]
    rw [h, integral_add hi1 hi2, integral_smul_const, hχ1, one_smul, add_sub_cancel_right]
  rw [e]
  calc ‖∫ y, χ y • (u y - v)‖ ≤ ∫ y, ε * χ y :=
        norm_integral_le_of_norm_le (hχi.const_mul ε) (ae_of_all _ hb)
    _ = ε := by rw [integral_const_mul, hχ1, mul_one]

variable {d : ℕ}

/-- Convergence of the derivatives of the regularized fields. -/
theorem tendsto_field {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {χ : ℕ → Pos d → ℝ}
    (hχ : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n)) (hχc : ∀ n, HasCompactSupport (χ n))
    (hχ0 : ∀ n x, 0 ≤ χ n x) (hχ1 : ∀ n, ∫ x, χ n x = 1) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hχs : ∀ n, tsupport (χ n) ⊆ closedBall 0 (r n))
    {ψ : ℕ → Phase d → ℝ} {ψ' : Phase d → ℝ}
    (hψ : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ n))
    (hψ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ')
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ n z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (ψ n) z‖ ≤ C)
    (hdec' : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k ψ' z‖ ≤ C)
    (hU : ∀ (m : ℕ) (R : ℝ), TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (ψ n))
      (iteratedFDeriv ℝ m ψ') atTop (closedBall 0 R))
    (j : ℕ) (x : Pos d) :
    Tendsto (fun n => iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase (χ n) (ψ n))) x) atTop
      (𝓝 (iteratedFDeriv ℝ j (rieszFieldSmooth s ψ') x)) := by
  -- the family over `ℕ∞`
  set Ψ : ℕ∞ → Phase d → ℝ := fun i => if i = ⊤ then ψ' else ψ i.toNat with hΨdef
  have hΨt : Ψ ⊤ = ψ' := by simp [hΨdef]
  have hΨn : ∀ n : ℕ, Ψ n = ψ n := fun n => by simp [hΨdef]
  have hΨ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ i) := fun i => by
    simp only [hΨdef]; split_ifs
    exacts [hψ', hψ _]
  have hΨd : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (Ψ i) z‖ ≤ C := by
    intro k L
    obtain ⟨C₁, hC₁⟩ := hdec k L
    obtain ⟨C₂, hC₂⟩ := hdec' k L
    refine ⟨max C₁ C₂, fun i z => ?_⟩
    simp only [hΨdef]; split_ifs
    exacts [(hC₂ z).trans (le_max_right _ _), (hC₁ _ z).trans (le_max_left _ _)]
  have hΨc : ∀ m : ℕ, Continuous (fun p : ℕ∞ × Phase d => iteratedFDeriv ℝ m (Ψ p.1) p.2) := by
    intro m
    have e : (fun p : ℕ∞ × Phase d => iteratedFDeriv ℝ m (Ψ p.1) p.2) = fun p =>
        if p.1 = ⊤ then iteratedFDeriv ℝ m ψ' p.2 else iteratedFDeriv ℝ m (ψ p.1.toNat) p.2 := by
      funext p; simp only [hΨdef]; split_ifs <;> rfl
    rw [e]
    exact continuous_enat_family
      (fun n => (hψ n).continuous_iteratedFDeriv (by exact_mod_cast le_top_nat m))
      (hψ'.continuous_iteratedFDeriv (by exact_mod_cast le_top_nat m)) (hU m)
  have hcont := continuous_iteratedFDeriv_rieszFieldSmooth_family hs hΨ hΨd hΨc j
  -- the regularized field as an average
  have hFs : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rieszFieldSmooth s (ψ n)) :=
    contDiff_rieszFieldSmooth hs hψ hdec
  have hFb : ∀ k : ℕ, ∃ C : ℝ, ∀ n y, ‖iteratedFDeriv ℝ k (rieszFieldSmooth s (ψ n)) y‖ ≤ C :=
    bdd_iteratedFDeriv_rieszFieldSmooth hs hψ hdec
  have havg : ∀ n, iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase (χ n) (ψ n))) x =
      ∫ y, χ n y • iteratedFDeriv ℝ j (rieszFieldSmooth s (ψ n)) (x - y) := by
    intro n
    have hdn : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (ψ n) z‖ ≤ C :=
      fun k L => by obtain ⟨C, hC⟩ := hdec k L; exact ⟨C, hC n⟩
    have hχi : Integrable (χ n) := MeasureTheory.integrable_of_integral_eq_one (hχ1 n)
    have hcs : conv (χ n) (rieszFieldSmooth s (ψ n)) =
        sint (χ n) (ContinuousLinearMap.id ℝ (Pos d)) (rieszFieldSmooth s (ψ n)) := rfl
    rw [rieszFieldSmooth_mollPhase hs (hχ n) (hχc n) (hψ n) hdn, hcs,
      iteratedFDeriv_sint hχi _ j (hFs n) (fun k => by
        obtain ⟨C, hC⟩ := hFb k; exact ⟨C, hC n⟩)]
    rfl
  -- continuity at `(⊤, x)`
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have hS : {p : ℕ∞ × Pos d | dist (iteratedFDeriv ℝ j (rieszFieldSmooth s (Ψ p.1)) p.2)
      (iteratedFDeriv ℝ j (rieszFieldSmooth s ψ') x) < ε / 2} ∈ 𝓝 ((⊤ : ℕ∞), x) := by
    have := Metric.tendsto_nhds.1 (hcont.tendsto ((⊤ : ℕ∞), x)) _ hε2
    rw [hΨt] at this
    exact this
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hS
  obtain ⟨δ, hδ, hδv⟩ := Metric.mem_nhds_iff.1 hv
  have h1 : ∀ᶠ n : ℕ in atTop, (n : ℕ∞) ∈ u := ENat.tendsto_natCast_nhds_top hu
  have h2 : ∀ᶠ n : ℕ in atTop, r n < δ := hr (Iio_mem_nhds hδ)
  filter_upwards [h1, h2] with n hn1 hn2
  rw [havg n, dist_eq_norm]
  refine lt_of_le_of_lt (norm_integral_smul_sub_le (hχ n).continuous
    ((hFs n).continuous_iteratedFDeriv (by exact_mod_cast le_top_nat j) |>.comp
      (continuous_const.sub continuous_id)) (hχ0 n) (hχ1 n) (ε := ε / 2) fun y hy => ?_)
    (half_lt_self hε)
  have hy' : ‖y‖ ≤ r n := by
    have := hχs n (subset_tsupport _ hy)
    rwa [mem_closedBall_zero_iff] at this
  have hxy : x - y ∈ v := hδv (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    linarith)
  have := huv (mk_mem_prod hn1 hxy)
  simp only [mem_ofPred_eq, hΨn, dist_eq_norm] at this
  exact this.le

end KineticRiesz.Impl.LaneD.LocalLimit
