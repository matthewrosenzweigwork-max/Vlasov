module

public import KineticRiesz.Impl.LaneV.FlowSepMotion
public import KineticRiesz.Impl.LaneG.FailFiv5VarFlow
public import KineticRiesz.Impl.LaneG.FailFiv5VarMotion
public import KineticRiesz.LaneG.PerturbPairsLog

/-!
# [FLOW-CD] node V2: the enlarged chart set, the exact motion on it, and `C²` of the output map there (lane V)

`fiv5SE … K' R` is the enlarged parameter set of source l.6545-6547: boosts `≤ R`, centre separation `> 6B`, all pair
parameters in `K'` (a compact subset of the pair domain, in practice a neighbourhood of `K`), `b > 0`, `w ≠ 0`,
`n_σ + e ≠ 0`. On it the exact motion through the chart exists and is collision-free on `[-h,h]` with eq:motion
(`chart_motion_E`, from V1 `motion_sep6` and P3 `pairs_log_pkg`), and `fiv5Out`, `fiv5F` are `C²` at its points
(`contDiffAt_fiv5F_of_cf`: local smooth flow `exists_localFlow_ode` composed with the `C²` chart `contDiffAt_chartZ`).
Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG
open KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- The enlarged chart set (structured coordinates). -/
@[expose] def fiv5SE {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (K' : Set (PairParam d)) (R : ℝ) : Set (Fiv5In d k) :=
  {z | (∀ j, ‖chartP ρ z j‖ ≤ R) ∧
    (∀ i j : Fin n, i ≠ j → 6 * sepB 3 (2 * n) < ‖chartC l ρ z i - chartC l ρ z j‖) ∧
    (∀ j : Fin n, j.val ≠ 0 → (ρ j).2.2 ∈ K') ∧ 0 < pr.1 ∧ z.2.1 ≠ 0 ∧
    ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0 ∧ chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1 ∈ K'}

theorem orbits_of_fiv5SE {lam : ℝ} (hlam : 0 < lam) {n k : ℕ} (hn : 0 < n) {l : Fin n} {σ : ℝ}
    {ρ : Fin n → Pos d × Pos d × PairParam d} {pr : ℝ × ℝ × Pos d} {K' : Set (PairParam d)}
    (hKdom : ∀ κ ∈ K', IsPairParamDomain 0 κ) {R : ℝ} {z : Fiv5In d k} (hz : z ∈ fiv5SE l σ ρ pr K' R)
    (i : Fin n) : ∃ κ ∈ K', IsPairOrbit 0 lam (2 * n) κ (chartW lam σ ρ pr z i) := by
  have hN : 0 < 2 * n := by omega
  by_cases hi : i.val = 0
  · have hκ := hz.2.2.2.2.2.2
    refine ⟨_, hκ, ?_⟩
    have he : chartW lam σ ρ pr z i = I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) := by
      funext t'; exact ite_eq_left_of_eq_true _ _ (eq_true hi)
    rw [he]
    exact (I1C2.Psi_spec hlam hN (hKdom _ hκ)).1
  · have hκ := hz.2.2.1 i hi
    refine ⟨_, hκ, ?_⟩
    have he : chartW lam σ ρ pr z i = I1C2.Psi lam (2 * n) (ρ i).2.2 := by
      funext t'; exact ite_eq_right_of_eq_false _ _ (eq_false hi)
    rw [he]
    exact (I1C2.Psi_spec hlam hN (hKdom _ hκ)).1

/-- **eq:motion on the enlarged chart set.** -/
theorem chart_motion_E (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) {K' : Set (PairParam d)} (hK' : IsCompact K')
    (hKdom : ∀ κ ∈ K', IsPairParamDomain 0 κ) (R : ℝ) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 2 * n → 0 < n → ∀ (k : ℕ) (l : Fin n) (σ : ℝ)
      (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k),
      z ∈ fiv5SE l σ ρ pr K' R →
      ∃ x : ℝ → Config d (2 * n),
        IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) (chartZ lam l σ ρ pr z) x ∧
        (∀ x', IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))
            (chartZ lam l σ ρ pr z) x' → ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), x' t = x t) ∧
        ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), ∀ j,
          ‖(x t j).1 - (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t j).1‖ ≤
            Cst * t ^ 2 * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) ∧
          ‖(x t j).2 - (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t j).2‖ ≤
            Cst * |t| * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) := by
  obtain ⟨Kb, hKb, hP⟩ := Perturb.pairs_log_pkg (ρP := R) (D := 3) hlam rfl hK' hKdom
  obtain ⟨Cst, hCst, N₀, hM⟩ := motion_sep6 hd hlam (ρP := R) (fun N w => ∃ κ ∈ K', IsPairOrbit 0 lam N κ w)
    ⟨Kb, hKb, fun A₀ hA₀ => let ⟨N₁, hN₁⟩ := hP A₀ hA₀; ⟨N₁, fun n hn w hw => hN₁ (2 * n) hn w hw⟩⟩
  refine ⟨Cst, hCst, N₀, fun n hn hn0 k l σ ρ pr z hz => ?_⟩
  exact hM n hn (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) hz.1 hz.2.1
    (orbits_of_fiv5SE hlam hn0 hKdom hz)

/-- `chartEnd` agrees near `z` with a smooth local flow composed with the chart, so it is `C²` at `z`. -/
theorem contDiffAt_chartEnd_of_cf {lam : ℝ} (hlam : 0 < lam) {n k : ℕ} (hn : 0 < n) (l : Fin n) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) {z : Fiv5In d k}
    (hb : 0 < pr.1) (hw : z.2.1 ≠ 0) (hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0) {x : ℝ → Config d (2 * n)}
    (hx : IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) (chartZ lam l σ ρ pr z) x) :
    ContDiffAt ℝ 2 (chartEnd lam 1000 l σ ρ pr) z := by
  have hN : 0 < 2 * n := by omega
  set h := stepH 1000 (2 * n) with hhdef
  have hh : 0 < h := Perturb.stepH_pos hN
  set Z₀ := chartZ lam l σ ρ pr z with hZ₀def
  have h0I : (0 : ℝ) ∈ Icc (-h) h := ⟨by linarith, hh.le⟩
  have hZ0 : NoCollision Z₀ := by
    have := hx.2.1 0 h0I; rwa [hx.1] at this
  obtain ⟨G, V, hV, -, hGF, hG, Y, -, hYs, -, -, -, O, hO, hOprop⟩ :=
    exists_localFlow_ode (d := d) (N := 2 * n) (s := 0) le_rfl hlam hh hZ0
  have hσI : σ * h ∈ Icc (-h) h := by
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hdZ : ContDiffAt ℝ 2 (chartZ lam l σ ρ pr) z := contDiffAt_chartZ lam l σ ρ pr hb hw hne
  have hdiff : DifferentiableAt ℝ (chartZ lam l σ ρ pr) z := hdZ.differentiableAt (by norm_num)
  have hev : ∀ᶠ z' in 𝓝 z, chartZ lam l σ ρ pr z' ∈ O := hdiff.continuousAt.preimage_mem_nhds hO
  have hEnd : (fun z' => Y (σ * h) (chartZ lam l σ ρ pr z')) =ᶠ[𝓝 z] chartEnd lam 1000 l σ ρ pr :=
    hev.mono fun z' hz' => ((hOprop _ hz').2 h hh.le le_rfl (σ * h) hσI).symm
  have hY : ContDiffAt ℝ 2 (Y (σ * h)) Z₀ := ((hYs (σ * h)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  exact (hY.comp z hdZ).congr_of_eventuallyEq hEnd.symm

/-- `fiv5Out` is `C²` wherever `chartEnd` is. -/
theorem contDiffAt_fiv5Out_of_end {lam : ℝ} {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2)
    {z : Fiv5In d k} (hE : ContDiffAt ℝ 2 (chartEnd lam 1000 l σ ρ pr) z) :
    ContDiffAt ℝ 2 (fiv5Out lam 1000 hkn hk l σ ρ pr pat) z := by
  have hj : ∀ j : Fin (2 * n), ContDiffAt ℝ 2 (fun z' => chartEnd lam 1000 l σ ρ pr z' j) z :=
    fun j => contDiffAt_pi.1 hE j
  have h1 : ∀ j : Fin (2 * n), ContDiffAt ℝ 2 (fun z' => (chartEnd lam 1000 l σ ρ pr z' j).1) z :=
    fun j => (hj j).fst
  have h2 : ∀ j : Fin (2 * n), ContDiffAt ℝ 2 (fun z' => (chartEnd lam 1000 l σ ρ pr z' j).2) z :=
    fun j => (hj j).snd
  unfold fiv5Out
  refine ContDiffAt.prodMk (ContDiffAt.prodMk ?_ ?_) (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_))
  · exact ((h1 _).add (h1 _)).const_smul _
  · exact ((h2 _).add (h2 _)).const_smul _
  · exact contDiffAt_pi.2 fun j => hj _
  · exact ((h2 _).sub (h2 _)).const_smul _
  · exact ((h1 _).sub (h1 _)).const_smul _

/-- `fiv5F` is `C²` at `x` when the exact motion through `fiv5InE x` is collision-free on `[-h,h]`. -/
theorem contDiffAt_fiv5F_of_cf {lam : ℝ} (hlam : 0 < lam) {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d)
    (pat : Fin (k - 2) → Fin 2) {x₀ : Fin (2 * d * k) → ℝ} (hb : 0 < pr.1) (hw : (fiv5InE d k hk x₀).2.1 ≠ 0)
    (hne : ‖(fiv5InE d k hk x₀).2.1‖⁻¹ • (fiv5InE d k hk x₀).2.1 + capRef d σ ≠ 0) {x : ℝ → Config d (2 * n)}
    (hx : IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))
      (chartZ lam l σ ρ pr (fiv5InE d k hk x₀)) x) :
    ContDiffAt ℝ 2 (fiv5F lam 1000 hkn hk l σ ρ pr pat) x₀ := by
  have hn : 0 < n := by omega
  have hO := contDiffAt_fiv5Out_of_end hkn hk l σ ρ pr pat
    (contDiffAt_chartEnd_of_cf hlam hn l hσ ρ pr hb hw hne hx)
  exact (fiv5OutE d k hk).symm.contDiff.contDiffAt.comp x₀
    (hO.comp x₀ (fiv5InE d k hk).contDiff.contDiffAt)

end KineticRiesz.Impl.LaneV
