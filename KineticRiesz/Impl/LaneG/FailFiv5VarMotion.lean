module

public import KineticRiesz.Impl.LaneG.FailFiv5Chart
public import KineticRiesz.Impl.LaneG.LemPerturb
public import KineticRiesz.LaneG.PerturbAssemble
public import KineticRiesz.LaneG.PerturbPairsLog

/-!
# th:failure (iv), Fiv5 5d, [CHART-VAR] part (1)-(2): exact motion through the chart and the motion bound (lane F)

On the restricted set `fiv5SIn` the centres and boosts are allowed in the sense of `IsAllowedCenters` with the
four-ball constant `c = 0` (the `s = 0` conjunct is then trivial), and every pair carries an I1-C2 orbit with parameter
in `K`. The staged common assembly of lem:perturb (`Perturb.assemble`, with P3 from `pairs_log_pkg`) gives the
collision-free exact motion and `|x - x̂| ≤ C N²⁰ t²` (source l.6211-6236, eq:motion).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- The isolated pair orbits of the chart: the I1-C2 witness with the chart parameter on pair `0`. -/
def chartW (lam : ℝ) {n k : ℕ} (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d)
    (z : Fiv5In d k) : Fin n → ℝ → Config d 2 :=
  fun (i : Fin n) (t' : ℝ) =>
    if i.val = 0 then I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t'
    else I1C2.Psi lam (2 * n) (ρ i).2.2 t'

theorem chartZ_eq_grpConfig (lam : ℝ) {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k) :
    chartZ lam l σ ρ pr z = grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) 0 := rfl

theorem allowed_of_fiv5SIn {n k : ℕ} {hk : 2 ≤ k} {l : Fin n} {σ : ℝ}
    {ρ : Fin n → Pos d × Pos d × PairParam d} {pr : ℝ × ℝ × Pos d} {K : Set (PairParam d)} {R δa : ℝ}
    {z : Fiv5In d k} (hz : z ∈ fiv5SIn hk l σ ρ pr K R δa) (C₀ R₀ r ρ₄ : ℝ) :
    IsAllowedCenters d 0 3 (max R 1) (max R 1) C₀ R₀ r ρ₄ 0 2 n (chartC l ρ z) (chartP ρ z) := by
  obtain ⟨hb, hsep, -⟩ := hz
  refine ⟨fun i => ⟨(hb i).1.trans (le_max_left _ _), (hb i).2.trans (le_max_left _ _)⟩, hsep,
    fun h => absurd h (lt_irrefl 0), fun _ _ _ _ _ => ?_⟩
  simp only [zero_mul]
  exact Nat.cast_nonneg _

theorem orbits_of_fiv5SIn {lam : ℝ} (hlam : 0 < lam) {n k : ℕ} (hn : 0 < n) {hk : 2 ≤ k} {l : Fin n} {σ : ℝ}
    {ρ : Fin n → Pos d × Pos d × PairParam d} {pr : ℝ × ℝ × Pos d} {K : Set (PairParam d)}
    (hKdom : ∀ κ ∈ K, IsPairParamDomain 0 κ) {R δa : ℝ}
    {z : Fiv5In d k} (hz : z ∈ fiv5SIn hk l σ ρ pr K R δa) (i : Fin n) :
    ∃ κ ∈ K, IsPairOrbit 0 lam (2 * n) κ (chartW lam σ ρ pr z i) := by
  have hN : 0 < 2 * n := by omega
  by_cases hi : i.val = 0
  · have hκ := hz.2.2.2.2.2.2.1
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

/-- **[CHART-VAR] (1)-(2).** Exact collision-free motion through the chart, its uniqueness, and the motion bound,
uniformly on the restricted set. -/
theorem chart_motion (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)} (hK : IsCompact K)
    (hKdom : ∀ κ ∈ K, IsPairParamDomain 0 κ) (R : ℝ) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 2 * n → 0 < n → ∀ (k : ℕ) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
      (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (δa : ℝ) (z : Fiv5In d k),
      z ∈ fiv5SIn hk l σ ρ pr K R δa →
      ∃ x : ℝ → Config d (2 * n),
        IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) (chartZ lam l σ ρ pr z) x ∧
        (∀ x', IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))
            (chartZ lam l σ ρ pr z) x' → ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), x' t = x t) ∧
        ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), ∀ j,
          ‖(x t j).1 - (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t j).1‖ ≤
            Cst * t ^ 2 * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) ∧
          ‖(x t j).2 - (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t j).2‖ ≤
            Cst * |t| * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) := by
  obtain ⟨Kb, hKb, hP⟩ := Perturb.pairs_log_pkg (ρP := max R 1) (D := 3) hlam rfl hK hKdom
  obtain ⟨Cst, hCst, N₀, hA⟩ := Perturb.assemble (d := d) (m := 2) 0 (Or.inr ⟨rfl, hd⟩) (by norm_num) hlam
    (D := 3) (H := 1000) ⟨fun h => absurd h (lt_irrefl 0), fun _ => rfl⟩ (ρC := max R 1) (ρP := max R 1)
    (C₀ := 1) (R₀ := 2 * max R 1 + 1) (r := 0) (ρ₄ := 0) (c := 0)
    (lt_of_lt_of_le one_pos (le_max_right _ _)) one_pos (by linarith)
    (fun N w => ∃ κ ∈ K, IsPairOrbit 0 lam N κ w)
    ⟨Kb, hKb, fun A₀ hA₀ => let ⟨N₁, hN₁⟩ := hP A₀ hA₀; ⟨N₁, fun n hn w hw => hN₁ (2 * n) hn w hw⟩⟩
    tendsto_lipL_zero tendsto_accelA_zero
  refine ⟨Cst, hCst, N₀, fun n hn hn0 k hk l σ ρ pr δa z hz => ?_⟩
  obtain ⟨x, hx, hu, hb⟩ := (hA n hn).1 (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z)
    (allowed_of_fiv5SIn hz _ _ _ _) (orbits_of_fiv5SIn hlam hn0 hKdom hz)
  refine ⟨x, hx, hu, fun t ht j => ?_⟩
  obtain ⟨h1, h2⟩ := hb t ht j
  simp only [accelA, ↓reduceIte] at h1 h2
  exact ⟨h1, h2⟩

end KineticRiesz.Impl.LaneG.FailEnt
