module

public import KineticRiesz.Impl.LaneH.RemStab.PhaseField
public import KineticRiesz.Impl.LaneH.RemStab.TransportSol
public import KineticRiesz.Impl.LaneH.RemStab.FieldDiff
public import KineticRiesz.Impl.LaneH.G4b.FirstExit
public import KineticRiesz.Impl.LaneH.G4b.ContStatic
public import KineticRiesz.Impl.LaneH.G4b.FrameExtField
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Lane H checked helper: rem:stability node RS8 (clause 3 of `rem_stability_cutoff` v5 from clause-2 `C^1` convergence)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C. Source l.9875-9885 ("the characteristics converge by Gronwall";
"this excludes exit by either the norms or the support").
`rem_stability_clause3_of_clause2` is an UNCONDITIONAL implication: given the data of `rem_stability_cutoff` (v5,
14a5cecd) and sub-interval perturbed solutions `F j` on `[aj j, bj j] ∋ 0` with flows `Ψ j`, the clause-2 conclusion for
these `F j` (`C^k` convergence to `f`, used at `k = 1`) implies the clause-3 conclusion (`Ψ j → Φ` uniformly on
`[aj j, bj j] × tsupport f₀`). The final `rem_stability_cutoff` proof feeds it the proved clause 2 (RS5). V3: it works directly
on the sub-intervals; no uniqueness or restriction of perturbed solutions is used.
Route: support bootstrap by first exit (G4b `first_exit`, staged): while `‖Ψ j - Φ‖ ≤ δ₀ ≤ 1` on `tsupport f₀`, every point of
the support of `F j t` is `Ψ j t w` (RS3b `exists_sol`/`sol_unique` + RS3a) and hence lies in the fixed ball `B̄(0, B₀+1)`;
then `C^1` closeness bounds `∇ρ^j - ∇ρ` (G4b `ContStatic`), RS2 bounds the force difference, `χ` is bounded, and RS1 Gronwall
gives `‖Ψ j - Φ‖ < δ₀` on the window.
Provenance (all staged): RS1 `traj_dist_le`, RS2 `rieszField_sub_le`, RS3a `curve_perturbed_eq`, RS3b `exists_sol`, `sol_unique`,
`perturbed_phaseField`, `perturbed_of_smooth`, `cutoff_smul_lipschitz`, `flow_bdd`; G4b `first_exit`,
`norm_iteratedFDeriv_spatialDensity_le_of_supp`, `differentiable_spatialDensity_of_decay` (all lane H); lane G
`integrableOn_ball_rieszPotential`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open MeasureTheory Set Filter Topology Metric KineticRiesz
open scoped NNReal

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A flow of a uniformly `K`-Lipschitz field is Lipschitz in the initial point, uniformly on `[a,b] ∋ 0`. -/
theorem flow_lipschitz {V : ℝ → E → E} {K : ℝ≥0} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hV : ∀ t ∈ Icc a b, LipschitzWith K (V t)) {Φ : ℝ → E → E}
    (hΦ : ∀ z, ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => Φ u z) (V t (Φ t z)) (Icc a b) t)
    (h0 : ∀ z, Φ 0 z = z) :
    ∀ t ∈ Icc a b, LipschitzWith (Real.toNNReal (1 + K * (b - a) * Real.exp (K * (b - a)))) (Φ t) := by
  intro t ht
  have hba : 0 ≤ b - a := by linarith
  have hc0 : 0 ≤ 1 + K * (b - a) * Real.exp (K * (b - a)) := by positivity
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [Real.coe_toNNReal _ hc0, dist_eq_norm, dist_eq_norm]
  set c : E := z - z' with hc
  have key := traj_dist_le (V := V) (W := fun u y => V u (y - c)) (K := K) (δ := K * ‖c‖)
    (φ := fun u => Φ u z) (ψ := fun u => Φ u z' + c) ha hb hV (hΦ z)
    (fun u hu => by simpa using (hΦ z' u hu).add_const c)
    (fun u hu => by
      simp only [add_sub_cancel_right]
      have := (hV u hu).dist_le_mul (Φ u z') (Φ u z' + c)
      rw [dist_eq_norm, dist_eq_norm, sub_add_cancel_left, norm_neg] at this
      exact this)
    (by simp [h0, hc]) t ht
  have hta : |t| ≤ b - a := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg := gronwallBound_zero_le K.2 (mul_nonneg K.2 (norm_nonneg c)) (abs_nonneg t)
  have hg2 : (K : ℝ) * ‖c‖ * |t| * Real.exp (K * |t|) ≤ K * ‖c‖ * (b - a) * Real.exp (K * (b - a)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hta (mul_nonneg K.2 (norm_nonneg c)))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hta K.2)) (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg K.2 (norm_nonneg c)) hba)
  have htri : ‖Φ t z - Φ t z'‖ ≤ ‖(Φ t z' + c) - Φ t z‖ + ‖c‖ := by
    have e : Φ t z - Φ t z' = c - ((Φ t z' + c) - Φ t z) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (le_of_eq (add_comm _ _))
  calc ‖Φ t z - Φ t z'‖ ≤ ‖(Φ t z' + c) - Φ t z‖ + ‖c‖ := htri
    _ ≤ K * ‖c‖ * (b - a) * Real.exp (K * (b - a)) + ‖c‖ := by
        gcongr; exact (key.trans hg).trans hg2
    _ = (1 + K * (b - a) * Real.exp (K * (b - a))) * ‖c‖ := by ring

/-- Joint continuity of a flow, extended constantly outside `[a,b]` through `projIcc`. -/
theorem flow_proj_continuous {V : ℝ → E → E} {K : ℝ≥0} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hV : ∀ t ∈ Icc a b, LipschitzWith K (V t)) {Φ : ℝ → E → E}
    (hΦ : ∀ z, ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => Φ u z) (V t (Φ t z)) (Icc a b) t)
    (h0 : ∀ z, Φ 0 z = z) :
    Continuous (fun q : ℝ × E => Φ (projIcc a b (ha.trans hb) q.1 : ℝ) q.2) := by
  refine continuous_prod_of_continuous_lipschitzWith' _
    (Real.toNNReal (1 + K * (b - a) * Real.exp (K * (b - a))))
    (fun u => flow_lipschitz ha hb hV hΦ h0 _ (projIcc a b (ha.trans hb) u).2) fun w => ?_
  have hc : ContinuousOn (fun t => Φ t w) (Icc a b) := fun t ht => (hΦ w t ht).continuousWithinAt
  exact hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun u => (projIcc a b (ha.trans hb) u).2

end Flow

variable {d : ℕ}

/-- Every point of the support of a perturbed solution at time `t` is reached from `tsupport f₀` by its flow. -/
theorem perturbed_support_reach {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {H : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {α β : ℝ} (h0 : (0 : ℝ) ∈ Icc α β)
    {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ H f₀ α β F) {KH : ℝ≥0}
    (hHL : ∀ t ∈ Icc α β, LipschitzWith KH (H t)) (hHc : ∀ x, ContinuousOn (H · x) (Icc α β))
    {Ψ : ℝ → Phase d → Phase d} (hΨ : IsSmoothCharFlowExt s κ H F α β Ψ) :
    ∀ t ∈ Icc α β, ∀ z, F t z ≠ 0 → ∃ w ∈ tsupport f₀, Ψ t w = z := by
  intro t ht z hz
  obtain ⟨K, hKL, hKc⟩ := perturbed_phaseField hs hF hHL hHc
  obtain ⟨γ, hγt, hγ⟩ := exists_sol hKL hKc ht z
  refine ⟨γ 0, subset_tsupport _ ?_, ?_⟩
  · have := curve_perturbed_eq hF hγ t ht 0 h0
    rw [Function.mem_support, ← hF.initial, ← this, hγt]
    exact hz
  · have := sol_unique hKL (fun u hu => hΨ.2 (γ 0) u hu) hγ h0 (hΨ.1 _) ht
    exact this.trans hγt

theorem norm_gradient_eq' (g : Pos d → ℝ) (x : Pos d) : ‖gradient g x‖ = ‖fderiv ℝ g x‖ := by
  simp only [gradient, LinearIsometryEquiv.norm_map]

theorem contDiff_top_le {φ : Phase d → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (i : ℕ) :
    ContDiff ℝ i φ :=
  hφ.of_le (WithTop.coe_le_coe.2 (le_top : ((i : ℕ) : ℕ∞) ≤ ⊤))

theorem decay_sub {φ ψ : Phase d → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hφd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C)
    (hψd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k ψ z‖ ≤ C) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ - ψ) z‖ ≤ C := by
  intro k L
  obtain ⟨C1, h1⟩ := hφd k L
  obtain ⟨C2, h2⟩ := hψd k L
  refine ⟨C1 + C2, fun z => ?_⟩
  rw [iteratedFDeriv_sub_apply (contDiff_top_le hφ k).contDiffAt (contDiff_top_le hψ k).contDiffAt]
  calc ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z - iteratedFDeriv ℝ k ψ z‖
      ≤ ‖z‖ ^ L * (‖iteratedFDeriv ℝ k φ z‖ + ‖iteratedFDeriv ℝ k ψ z‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ = ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ + ‖z‖ ^ L * ‖iteratedFDeriv ℝ k ψ z‖ := by ring
    _ ≤ C1 + C2 := add_le_add (h1 z) (h2 z)

/-- Support and size of `∇ρ_φ - ∇ρ_ψ` from supports in `B̄(0,R)` and `‖Dφ - Dψ‖ ≤ ε`. -/
theorem gradDiff_bound {φ ψ : Phase d → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hφd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C)
    (hψd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k ψ z‖ ≤ C)
    (hφi : ∀ x, Integrable (fun v => φ (x, v))) (hψi : ∀ x, Integrable (fun v => ψ (x, v)))
    {R ε : ℝ} (hR : 0 ≤ R) (hφs : ∀ z, φ z ≠ 0 → ‖z‖ ≤ R) (hψs : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R)
    (hε : ∀ z, ‖fderiv ℝ φ z - fderiv ℝ ψ z‖ ≤ ε) :
    (∀ y, gradient (spatialDensity φ) y - gradient (spatialDensity ψ) y ≠ 0 → ‖y‖ ≤ R) ∧
    ∀ y, ‖gradient (spatialDensity φ) y - gradient (spatialDensity ψ) y‖ ≤
      ε * volume.real (closedBall (0 : Pos d) R) * (1 + R) ^ ((d : ℝ) + 2) := by
  have h1 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hρ : spatialDensity (φ - ψ) = spatialDensity φ - spatialDensity ψ := by
    funext y
    simp only [spatialDensity, Pi.sub_apply]
    exact integral_sub (hφi y) (hψi y)
  have hdφ := KineticRiesz.Impl.LaneH.G4b.differentiable_spatialDensity_of_decay hφ hφd
  have hdψ := KineticRiesz.Impl.LaneH.G4b.differentiable_spatialDensity_of_decay hψ hψd
  have hg : ∀ y, gradient (spatialDensity φ) y - gradient (spatialDensity ψ) y =
      gradient (spatialDensity (φ - ψ)) y := by
    intro y
    rw [hρ]
    simp only [gradient]
    have e : fderiv ℝ (spatialDensity φ - spatialDensity ψ) y =
        fderiv ℝ (spatialDensity φ) y - fderiv ℝ (spatialDensity ψ) y :=
      ((hdφ y).hasFDerivAt.sub (hdψ y).hasFDerivAt).fderiv
    rw [e, map_sub]
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ - ψ) := hφ.sub hψ
  have hts : tsupport (φ - ψ) ⊆ closedBall 0 R := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_zero_right]
    by_contra hzR
    have hφ0 : φ z = 0 := by by_contra h; exact hzR (hφs z h)
    have hψ0 : ψ z = 0 := by by_contra h; exact hzR (hψs z h)
    exact hz (by simp [hφ0, hψ0])
  have hM : ∀ z, ‖iteratedFDeriv ℝ 1 (φ - ψ) z‖ ≤ ε := by
    intro z
    rw [norm_iteratedFDeriv_one]
    have e : fderiv ℝ (φ - ψ) z = fderiv ℝ φ z - fderiv ℝ ψ z :=
      (((hφ.differentiable h1) z).hasFDerivAt.sub ((hψ.differentiable h1) z).hasFDerivAt).fderiv
    rw [e]
    exact hε z
  refine ⟨fun y hy => ?_, fun y => ?_⟩
  · by_contra hyR
    push Not at hyR
    apply hy
    rw [hg]
    have hev : spatialDensity (φ - ψ) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hyR] with y' hy'
      have hz : (fun v => (φ - ψ) (y', v)) = fun _ => 0 := by
        funext v
        have hn : R < ‖((y', v) : Phase d)‖ := lt_of_lt_of_le hy' (norm_fst_le ((y', v) : Phase d))
        have hφ0 : φ (y', v) = 0 := by by_contra h; exact absurd (hφs _ h) (not_le.2 hn)
        have hψ0 : ψ (y', v) = 0 := by by_contra h; exact absurd (hψs _ h) (not_le.2 hn)
        simp [hφ0, hψ0]
      simp only [spatialDensity]
      rw [hz, integral_zero]
    simp only [gradient, hev.fderiv_eq]
    simp
  · rw [hg, norm_gradient_eq', ← norm_iteratedFDeriv_one]
    have hb := KineticRiesz.Impl.LaneH.G4b.norm_iteratedFDeriv_spatialDensity_le_of_supp hsm
      (decay_sub hφ hψ hφd hψd) hR hts 1 hM y
    have hy1 : (1 + ‖y‖) ^ (-((d : ℝ) + 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
    have hc : 0 ≤ ε * volume.real (closedBall (0 : Pos d) R) * (1 + R) ^ ((d : ℝ) + 2) := by positivity
    calc _ ≤ ε * volume.real (closedBall (0 : Pos d) R) * (1 + R) ^ ((d : ℝ) + 2) *
          (1 + ‖y‖) ^ (-((d : ℝ) + 2)) := hb
      _ ≤ ε * volume.real (closedBall (0 : Pos d) R) * (1 + R) ^ ((d : ℝ) + 2) * 1 :=
          mul_le_mul_of_nonneg_left hy1 hc
      _ = _ := mul_one _

/-- The force difference at a point `x` with `‖x‖ ≤ R`, from supports in `B̄(0,R)` and `‖Dφ - Dψ‖ ≤ ε`. -/
theorem force_diff_le_of_C1 {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {φ ψ : Phase d → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hφd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C)
    (hψd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k ψ z‖ ≤ C)
    (hφi : ∀ x, Integrable (fun v => φ (x, v))) (hψi : ∀ x, Integrable (fun v => ψ (x, v)))
    {x : Pos d} (hφf : Integrable fun y => rieszPotential s y • gradient (spatialDensity φ) (x - y))
    (hψf : Integrable fun y => rieszPotential s y • gradient (spatialDensity ψ) (x - y))
    {R ε : ℝ} (hR : 0 ≤ R) (hφs : ∀ z, φ z ≠ 0 → ‖z‖ ≤ R) (hψs : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R)
    (hε : ∀ z, ‖fderiv ℝ φ z - fderiv ℝ ψ z‖ ≤ ε) (hx : ‖x‖ ≤ R) :
    ‖rieszFieldSmooth s φ x - rieszFieldSmooth s ψ x‖ ≤
      ε * volume.real (closedBall (0 : Pos d) R) * (1 + R) ^ ((d : ℝ) + 2) *
        ∫ y in ball (0 : Pos d) (2 * R + 1), |rieszPotential s y| := by
  obtain ⟨hsupp, hbd⟩ := gradDiff_bound hφ hψ hφd hψd hφi hψi hR hφs hψs hε
  have h1 := rieszField_sub_le hs hφf hψf hsupp hbd
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
  have hc : 0 ≤ ε * volume.real (closedBall (0 : Pos d) R) * (1 + R) ^ ((d : ℝ) + 2) := by positivity
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine setIntegral_mono_set ?_ (ae_of_all _ fun y => abs_nonneg _) ?_
  · have := (KineticRiesz.Impl.LaneG.Failure.integrableOn_ball_rieszPotential hs (2 * R + 1)).norm
    simp only [Real.norm_eq_abs] at this
    exact this
  · exact Eventually.of_forall (ball_subset_ball (by linarith))

theorem perturbed_decay_at {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ}
    {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ G f₀ a b F) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (F t) z‖ ≤ C := fun k L => by
  obtain ⟨C, hC⟩ := hF.decay k L
  exact ⟨C, fun z => hC t ht z k le_rfl⟩

theorem norm_fderiv_sub_le_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g h : E → ℝ}
    (z : E) : ‖fderiv ℝ g z - fderiv ℝ h z‖ ≤ ‖iteratedFDeriv ℝ 1 g z - iteratedFDeriv ℝ 1 h z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have e : (fderiv ℝ g z - fderiv ℝ h z) v =
      (iteratedFDeriv ℝ 1 g z - iteratedFDeriv ℝ 1 h z) (fun _ => v) := by
    simp [iteratedFDeriv_one_apply]
  rw [e]
  have := (iteratedFDeriv ℝ 1 g z - iteratedFDeriv ℝ 1 h z).le_opNorm (fun _ => v)
  simpa using this

/-- RS8 window step: on a window `[S₁,S₂] ∋ 0` inside `[α,β]` where `‖Ψ - Φ‖ ≤ δ₀ ≤ 1` on `tsupport f₀`, the supports
are in `B̄(0, B₀+1)`, the force difference is `≤ ε₂ I`, and Gronwall gives `‖Ψ - Φ‖ < δ₀`. -/
theorem window_bound {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s κ f a b Φ)
    {K : ℝ≥0} (hK : ∀ t ∈ Icc a b, LipschitzWith K
      (fun z : Phase d => (z.2, κ • rieszFieldSmooth s (f t) z.1 + (fun _ _ => (0 : Pos d)) t z.1)))
    {B0 : ℝ} (hB00 : 0 ≤ B0) (hB0 : ∀ t ∈ Icc a b, ∀ w ∈ tsupport f₀, ‖Φ t w‖ ≤ B0)
    {α β : ℝ} (hα : a ≤ α) (hα0 : α ≤ 0) (hβ0 : 0 ≤ β) (hβ : β ≤ b)
    {H : ℝ → Pos d → Pos d} {KH : ℝ≥0} (hHL : ∀ t ∈ Icc α β, LipschitzWith KH (H t))
    (hHc : ∀ x, ContinuousOn (H · x) (Icc α β)) {η : ℝ} (hη : ∀ t ∈ Icc α β, ∀ x, ‖H t x‖ ≤ η)
    {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ H f₀ α β F)
    {Ψ : ℝ → Phase d → Phase d} (hΨ : IsSmoothCharFlowExt s κ H F α β Ψ)
    {ε₁ : ℝ} (hε₁ : ∀ t ∈ Icc α β, ∀ z, ‖fderiv ℝ (F t) z - fderiv ℝ (f t) z‖ ≤ ε₁)
    {δ₀ : ℝ} (hδ₀1 : δ₀ ≤ 1)
    (hsmall : (‖κ‖ * (ε₁ * volume.real (closedBall (0 : Pos d) (B0 + 1)) * (1 + (B0 + 1)) ^ ((d : ℝ) + 2) *
        ∫ y in ball (0 : Pos d) (2 * (B0 + 1) + 1), |rieszPotential s y|) + η) *
        (b - a) * Real.exp (K * (b - a)) < δ₀)
    {S₁ S₂ : ℝ} (hS₁ : α ≤ S₁) (hS₁0 : S₁ ≤ 0) (hS₂0 : 0 ≤ S₂) (hS₂ : S₂ ≤ β)
    (hin : ∀ u ∈ Icc S₁ S₂, ∀ w ∈ tsupport f₀, ‖Ψ u w - Φ u w‖ ≤ δ₀) :
    ∀ u ∈ Icc S₁ S₂, ∀ w ∈ tsupport f₀, ‖Ψ u w - Φ u w‖ < δ₀ := by
  have h0 : (0 : ℝ) ∈ Icc α β := ⟨hα0, hβ0⟩
  have hsub : Icc α β ⊆ Icc a b := Icc_subset_Icc hα hβ
  have hwin : Icc S₁ S₂ ⊆ Icc α β := Icc_subset_Icc hS₁ hS₂
  have hR0 : 0 ≤ B0 + 1 := by linarith
  have hP0 := perturbed_of_smooth hf
  have hΦ' : IsSmoothCharFlowExt s κ (fun _ _ => (0 : Pos d)) f a b Φ := hΦ
  have hfs : ∀ t ∈ Icc a b, ∀ z, f t z ≠ 0 → ‖z‖ ≤ B0 + 1 := by
    intro t ht z hz
    obtain ⟨w, hw, rfl⟩ := perturbed_support_reach hs ⟨ha, hb⟩ hP0 (KH := 0)
      (fun _ _ => LipschitzWith.const 0) (fun _ => continuousOn_const) hΦ' t ht z hz
    linarith [hB0 t ht w hw]
  have hΨbd : ∀ t ∈ Icc S₁ S₂, ∀ w ∈ tsupport f₀, ‖Ψ t w‖ ≤ B0 + 1 := by
    intro t ht w hw
    have h1 := hin t ht w hw
    have h2 := hB0 t (hsub (hwin ht)) w hw
    calc ‖Ψ t w‖ = ‖Φ t w + (Ψ t w - Φ t w)‖ := by congr 1; abel
      _ ≤ ‖Φ t w‖ + ‖Ψ t w - Φ t w‖ := norm_add_le _ _
      _ ≤ B0 + 1 := by linarith
  have hFs : ∀ t ∈ Icc S₁ S₂, ∀ z, F t z ≠ 0 → ‖z‖ ≤ B0 + 1 := by
    intro t ht z hz
    obtain ⟨w, hw, rfl⟩ := perturbed_support_reach hs h0 hF hHL hHc hΨ t (hwin ht) z hz
    exact hΨbd t ht w hw
  have hfield : ∀ t ∈ Icc S₁ S₂, ∀ x : Pos d, ‖x‖ ≤ B0 + 1 →
      ‖rieszFieldSmooth s (F t) x - rieszFieldSmooth s (f t) x‖ ≤
        ε₁ * volume.real (closedBall (0 : Pos d) (B0 + 1)) * (1 + (B0 + 1)) ^ ((d : ℝ) + 2) *
          ∫ y in ball (0 : Pos d) (2 * (B0 + 1) + 1), |rieszPotential s y| := by
    intro t ht x hx
    have htα := hwin ht
    have htab := hsub htα
    exact force_diff_le_of_C1 hs (hF.smooth_space t htα) (hP0.smooth_space t htab)
      (perturbed_decay_at hF htα) (perturbed_decay_at hP0 htab) (hF.density_integrable t htα)
      (hP0.density_integrable t htab) (hF.force_integrable t htα x) (hP0.force_integrable t htab x)
      hR0 (hFs t ht) (hfs t htab) (hε₁ t htα) hx
  have hε₁0 : 0 ≤ ε₁ := (norm_nonneg _).trans (hε₁ 0 h0 0)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 h0 0)
  have hI0 : 0 ≤ ∫ y in ball (0 : Pos d) (2 * (B0 + 1) + 1), |rieszPotential s y| :=
    setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _
  have hc0 : 0 ≤ ε₁ * volume.real (closedBall (0 : Pos d) (B0 + 1)) * (1 + (B0 + 1)) ^ ((d : ℝ) + 2) *
      ∫ y in ball (0 : Pos d) (2 * (B0 + 1) + 1), |rieszPotential s y| :=
    mul_nonneg (mul_nonneg (mul_nonneg hε₁0 measureReal_nonneg) (by positivity)) hI0
  have hδ0 : 0 ≤ ‖κ‖ * (ε₁ * volume.real (closedBall (0 : Pos d) (B0 + 1)) *
      (1 + (B0 + 1)) ^ ((d : ℝ) + 2) * ∫ y in ball (0 : Pos d) (2 * (B0 + 1) + 1), |rieszPotential s y|) + η :=
    add_nonneg (mul_nonneg (norm_nonneg _) hc0) hη0
  intro u hu w hw
  have hg : ‖Ψ u w - Φ u w‖ ≤ gronwallBound 0 K (‖κ‖ * (ε₁ * volume.real (closedBall (0 : Pos d) (B0 + 1)) *
      (1 + (B0 + 1)) ^ ((d : ℝ) + 2) * ∫ y in ball (0 : Pos d) (2 * (B0 + 1) + 1), |rieszPotential s y|) + η) |u| :=
    traj_dist_le
      (V := fun t z => (z.2, κ • rieszFieldSmooth s (f t) z.1 + (fun _ _ => (0 : Pos d)) t z.1))
      (W := fun t z => (z.2, κ • rieszFieldSmooth s (F t) z.1 + H t z.1)) (K := K)
      (φ := fun t => Φ t w) (ψ := fun t => Ψ t w) hS₁0 hS₂0
      (fun t ht => hK t (hsub (hwin ht)))
      (fun t ht => (hΦ'.2 w t (hsub (hwin ht))).mono (hwin.trans hsub))
      (fun t ht => (hΨ.2 w t (hwin ht)).mono hwin)
      (fun t ht => by
        have hx : ‖(Ψ t w).1‖ ≤ B0 + 1 := (norm_fst_le _).trans (hΨbd t ht w hw)
        have hpair : ((Ψ t w).2, κ • rieszFieldSmooth s (F t) (Ψ t w).1 + H t (Ψ t w).1) -
            ((Ψ t w).2, κ • rieszFieldSmooth s (f t) (Ψ t w).1 + (fun _ _ => (0 : Pos d)) t (Ψ t w).1) =
            ((0 : Pos d), κ • (rieszFieldSmooth s (F t) (Ψ t w).1 - rieszFieldSmooth s (f t) (Ψ t w).1) +
              H t (Ψ t w).1) := by
          ext1
          · simp
          · simp only [Prod.snd_sub, smul_sub, add_zero]
            abel
        show ‖((Ψ t w).2, κ • rieszFieldSmooth s (F t) (Ψ t w).1 + H t (Ψ t w).1) -
            ((Ψ t w).2, κ • rieszFieldSmooth s (f t) (Ψ t w).1 + (fun _ _ => (0 : Pos d)) t (Ψ t w).1)‖ ≤ _
        rw [hpair, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hη t (hwin ht) _))
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hfield t ht _ hx) (norm_nonneg _))
      (by simp [hΨ.1, hΦ'.1]) u hu
  have hua : |u| ≤ b - a := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hba : 0 ≤ b - a := by linarith
  have hgb := gronwallBound_zero_le K.2 hδ0 (abs_nonneg u)
  refine lt_of_le_of_lt (hg.trans (hgb.trans ?_)) hsmall
  exact mul_le_mul (mul_le_mul_of_nonneg_left hua hδ0)
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hua K.2)) (Real.exp_pos _).le
    (mul_nonneg hδ0 hba)

/-- RS8 core, one index: first exit (G4b `first_exit`) + `window_bound`. -/
theorem flow_close_core {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} (hcpt : HasCompactSupport f₀) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s κ f a b Φ)
    {K : ℝ≥0} (hK : ∀ t ∈ Icc a b, LipschitzWith K
      (fun z : Phase d => (z.2, κ • rieszFieldSmooth s (f t) z.1 + (fun _ _ => (0 : Pos d)) t z.1)))
    {B0 : ℝ} (hB00 : 0 ≤ B0) (hB0 : ∀ t ∈ Icc a b, ∀ w ∈ tsupport f₀, ‖Φ t w‖ ≤ B0)
    {α β : ℝ} (hα : a ≤ α) (hα0 : α ≤ 0) (hβ0 : 0 ≤ β) (hβ : β ≤ b)
    {H : ℝ → Pos d → Pos d} {KH : ℝ≥0} (hHL : ∀ t ∈ Icc α β, LipschitzWith KH (H t))
    (hHc : ∀ x, ContinuousOn (H · x) (Icc α β)) {η : ℝ} (hη : ∀ t ∈ Icc α β, ∀ x, ‖H t x‖ ≤ η)
    {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ H f₀ α β F)
    {Ψ : ℝ → Phase d → Phase d} (hΨ : IsSmoothCharFlowExt s κ H F α β Ψ)
    {ε₁ : ℝ} (hε₁ : ∀ t ∈ Icc α β, ∀ z, ‖fderiv ℝ (F t) z - fderiv ℝ (f t) z‖ ≤ ε₁)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hsmall : (‖κ‖ * (ε₁ * volume.real (closedBall (0 : Pos d) (B0 + 1)) * (1 + (B0 + 1)) ^ ((d : ℝ) + 2) *
        ∫ y in ball (0 : Pos d) (2 * (B0 + 1) + 1), |rieszPotential s y|) + η) *
        (b - a) * Real.exp (K * (b - a)) < δ₀) :
    ∀ t ∈ Icc α β, ∀ w ∈ tsupport f₀, ‖Ψ t w - Φ t w‖ < δ₀ := by
  have h0 : (0 : ℝ) ∈ Icc α β := ⟨hα0, hβ0⟩
  have hαβ : α ≤ β := hα0.trans hβ0
  have hsub : Icc α β ⊆ Icc a b := Icc_subset_Icc hα hβ
  have hΦ' : IsSmoothCharFlowExt s κ (fun _ _ => (0 : Pos d)) f a b Φ := hΦ
  obtain ⟨Kj, hKjL, -⟩ := perturbed_phaseField hs hF hHL hHc
  have hcΨ := flow_proj_continuous
    (V := fun t z => (z.2, κ • rieszFieldSmooth s (F t) z.1 + H t z.1)) hα0 hβ0 hKjL
    (fun z t ht => hΨ.2 z t ht) hΨ.1
  have hcΦ := flow_proj_continuous
    (V := fun t z => (z.2, κ • rieszFieldSmooth s (f t) z.1 + (fun _ _ => (0 : Pos d)) t z.1))
    hα0 hβ0 (fun t ht => hK t (hsub ht)) (fun z t ht => (hΦ'.2 z t (hsub ht)).mono hsub) hΦ'.1
  have hπ : ∀ u ∈ Icc α β, (projIcc α β hαβ u : ℝ) = u := fun u hu => by
    rw [projIcc_of_mem hαβ hu]
  have key := KineticRiesz.Impl.LaneH.G4b.first_exit (L := 1) (K := ({0} : Set (Phase d))) (δ₀ := δ₀)
    (fun _ u w => Ψ (projIcc α β (hα0.trans hβ0) u : ℝ) w - Φ (projIcc α β (hα0.trans hβ0) u : ℝ) w)
    (fun _ => hcΨ.sub hcΦ) (fun _ => tsupport f₀) (fun _ => hcpt) hα0 hβ0
    (fun _ w _ => by
      rw [thickening_singleton, mem_ball, dist_zero_right, hπ 0 h0, hΨ.1, hΦ'.1, sub_self, norm_zero]
      exact hδ₀)
    (fun S₁ S₂ hS₁ hS₁0 hS₂0 hS₂ hin i u hu w hw => by
      have hwin : Icc S₁ S₂ ⊆ Icc α β := Icc_subset_Icc hS₁ hS₂
      have hin' : ∀ u ∈ Icc S₁ S₂, ∀ w ∈ tsupport f₀, ‖Ψ u w - Φ u w‖ ≤ δ₀ := by
        intro u hu w hw
        have := hin 0 u hu w hw
        rw [cthickening_singleton _ hδ₀.le, mem_closedBall, dist_zero_right, hπ u (hwin hu)] at this
        exact this
      rw [thickening_singleton, mem_ball, dist_zero_right, hπ u (hwin hu)]
      exact window_bound hs ha hb hf hΦ hK hB00 hB0 hα hα0 hβ0 hβ hHL hHc hη hF hΨ hε₁ hδ₀1 hsmall
        hS₁ hS₁0 hS₂0 hS₂ hin' u hu w hw)
  intro t ht w hw
  have := key 0 t ht w hw
  rw [thickening_singleton, mem_ball, dist_zero_right, hπ t ht] at this
  exact this

theorem div_four_mul_le {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) : δ / (4 * (x + 1)) * x ≤ δ / 4 := by
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem exists_small_params {κn V P I C T1 T2 δ : ℝ} (h1 : 0 ≤ κn) (h2 : 0 ≤ V) (h3 : 0 ≤ P)
    (h4 : 0 ≤ I) (h5 : 0 ≤ C) (h6 : 0 ≤ T1) (h7 : 0 ≤ T2) (hδ : 0 < δ) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ η : ℝ, 0 < η ∧ (κn * (ε₁ * V * P * I) + C * η) * T1 * T2 < δ := by
  have hc : 0 ≤ κn * (V * P * I) * (T1 * T2) :=
    mul_nonneg (mul_nonneg h1 (mul_nonneg (mul_nonneg h2 h3) h4)) (mul_nonneg h6 h7)
  have hC : 0 ≤ C * (T1 * T2) := mul_nonneg h5 (mul_nonneg h6 h7)
  refine ⟨δ / (4 * (κn * (V * P * I) * (T1 * T2) + 1)), div_pos hδ (by linarith),
    δ / (4 * (C * (T1 * T2) + 1)), div_pos hδ (by linarith), ?_⟩
  have e : (κn * (δ / (4 * (κn * (V * P * I) * (T1 * T2) + 1)) * V * P * I) +
      C * (δ / (4 * (C * (T1 * T2) + 1)))) * T1 * T2 =
      δ / (4 * (κn * (V * P * I) * (T1 * T2) + 1)) * (κn * (V * P * I) * (T1 * T2)) +
        δ / (4 * (C * (T1 * T2) + 1)) * (C * (T1 * T2)) := by ring
  rw [e]
  linarith [div_four_mul_le hc hδ, div_four_mul_le hC hδ]

/-- RS8: the clause-3 conclusion of `rem_stability_cutoff` (v5) for sub-interval perturbed solutions `F j` with flows
`Ψ j`, from the clause-2 conclusion for the same `F j` (used at `k = 1`). Unconditional implication; the final
`rem_stability_cutoff` proof supplies `h2` from the proved clause 2. -/
theorem rem_stability_clause3_of_clause2 {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (κ : ℝ) (f₀ : Phase d → ℝ) (hcpt : HasCompactSupport f₀)
    (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (f : ℝ → Phase d → ℝ) (hf : IsSmoothRieszSol s κ f₀ a b f)
    (Φ : ℝ → Phase d → Phase d) (hΦ : IsSmoothCharFlow s κ f a b Φ)
    (U : Set (Pos d)) (hU : IsOpen U)
    (χ : Pos d → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχU : tsupport χ ⊆ U)
    (hχc : HasCompactSupport χ)
    (G : ℕ → ℝ → Pos d → Pos d)
    (hGx : ∀ j t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G j t) U)
    (hGt : ∀ j, ∀ x ∈ U, Continuous (fun t => G j t x))
    (hGbd : ∀ j k : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G j t) x‖ ≤ C)
    (hG : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ k (G j t) x‖ < ε)
    (aj bj : ℕ → ℝ) (hab : ∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b)
    (F : ℕ → ℝ → Phase d → ℝ) (Ψ : ℕ → ℝ → Phase d → Phase d)
    (hF : ∀ᶠ j in atTop, IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j))
    (hΨ : ∀ᶠ j in atTop, IsSmoothCharFlowExt s κ (fun t x => χ x • G j t x) (F j) (aj j) (bj j) (Ψ j))
    (h2 : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ z, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (F j t) z - iteratedFDeriv ℝ i (f t) z‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ z ∈ tsupport f₀,
        ‖Ψ j t z - Φ t z‖ < ε := by
  have hP0 := perturbed_of_smooth hf
  have hΦ' : IsSmoothCharFlowExt s κ (fun _ _ => (0 : Pos d)) f a b Φ := hΦ
  obtain ⟨K, hKL, -⟩ := perturbed_phaseField (H := fun _ _ => (0 : Pos d)) (KH := 0) hs hP0
    (fun _ _ => LipschitzWith.const 0) (fun _ => continuousOn_const)
  obtain ⟨B1, hB1⟩ := flow_bdd ha hb hKL (fun z t ht => hΦ'.2 z t ht) hΦ'.1 hcpt.isCompact.isBounded
  have hB0 : ∀ t ∈ Icc a b, ∀ w ∈ tsupport f₀, ‖Φ t w‖ ≤ max B1 0 :=
    fun t ht w hw => (hB1 t ht w hw).trans (le_max_left _ _)
  obtain ⟨Cχ, hCχ⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨A, B, hA, hB, hcut⟩ := cutoff_smul_lipschitz hU hχ hχc hχU
  have hHj : ∀ j, ∃ KH : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith KH (fun x => χ x • G j t x) := by
    intro j
    obtain ⟨C0, hC0⟩ := hGbd j 0
    obtain ⟨C1, hC1⟩ := hGbd j 1
    refine ⟨_, fun t ht => hcut (G j t) (max C0 0) (max C1 0) (le_max_right _ _) (le_max_right _ _)
      (hGx j t) (fun x hx => ?_) (fun x hx => ?_)⟩
    · have := hC0 t ht x hx
      rw [norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    · have := hC1 t ht x hx
      rw [norm_iteratedFDeriv_one] at this
      exact this.trans (le_max_left _ _)
  have hHc : ∀ j x, ContinuousOn (fun t => χ x • G j t x) (Icc a b) := by
    intro j x
    by_cases hx : x ∈ U
    · exact ((continuous_const (y := χ x)).smul (hGt j x hx)).continuousOn
    · have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hχU h)
      simp only [this, zero_smul]
      exact continuousOn_const
  intro ε hε
  obtain ⟨ε₁, hε₁, η', hη', hsmall⟩ := exists_small_params (κn := ‖κ‖)
    (V := volume.real (closedBall (0 : Pos d) (max B1 0 + 1)))
    (P := (1 + (max B1 0 + 1)) ^ ((d : ℝ) + 2))
    (I := ∫ y in ball (0 : Pos d) (2 * (max B1 0 + 1) + 1), |rieszPotential s y|)
    (C := max Cχ 0) (T1 := b - a) (T2 := Real.exp (K * (b - a))) (norm_nonneg _) measureReal_nonneg
    (by positivity) (setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _) (le_max_right _ _)
    (by linarith) (Real.exp_pos _).le (lt_min hε one_pos)
  filter_upwards [h2 1 ε₁ hε₁, hG 0 η' hη', hF, hΨ] with j hj2 hjG hjF hjΨ
  obtain ⟨haj, haj0, hbj0, hbj⟩ := hab j
  have hsubj : Icc (aj j) (bj j) ⊆ Icc a b := Icc_subset_Icc haj hbj
  obtain ⟨KH, hKH⟩ := hHj j
  intro t ht z hz
  have key := flow_close_core (H := fun t x => χ x • G j t x) (η := max Cχ 0 * η') (ε₁ := ε₁)
    hs hcpt ha hb hf hΦ hKL (le_max_right B1 0) hB0 haj haj0 hbj0 hbj
    (fun t ht => hKH t (hsubj ht)) (fun x => (hHc j x).mono hsubj)
    (fun t ht x => by
      show ‖χ x • G j t x‖ ≤ max Cχ 0 * η'
      by_cases hx : x ∈ U
      · rw [norm_smul]
        have h1 : ‖χ x‖ ≤ max Cχ 0 := (hCχ x).trans (le_max_left _ _)
        have h2 : ‖G j t x‖ ≤ η' := by
          have := hjG t (hsubj ht) x hx
          rw [norm_iteratedFDeriv_zero] at this
          exact this.le
        exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
      · have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hχU h)
        simp only [this, zero_smul, norm_zero]
        exact mul_nonneg (le_max_right _ _) hη'.le)
    hjF hjΨ (fun t ht z => (norm_fderiv_sub_le_iter z).trans (hj2 t ht z 1 le_rfl).le)
    (lt_min hε one_pos) (min_le_right _ _) hsmall t ht z hz
  exact key.trans_le (min_le_left _ _)

end KineticRiesz.Impl.LaneH.RemStab
