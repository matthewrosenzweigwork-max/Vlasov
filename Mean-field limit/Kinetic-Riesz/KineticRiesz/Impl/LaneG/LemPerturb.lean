module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.LaneG.IsAllowedCenters
public import KineticRiesz.Frozen.LaneG.IsCFSolutionIcc
public import KineticRiesz.Frozen.LaneG.IsMeanZero
public import KineticRiesz.Frozen.LaneG.IsPairOrbit
public import KineticRiesz.Frozen.LaneG.IsPairParamDomain
public import KineticRiesz.Frozen.LaneG.IsTripleOrbit
public import KineticRiesz.Frozen.LaneG.PairParam
public import KineticRiesz.Frozen.LaneG.AccelA
public import KineticRiesz.Frozen.LaneG.GrpConfig
public import KineticRiesz.Frozen.LaneG.LipL
public import KineticRiesz.Frozen.LaneG.StepH
public import KineticRiesz.Frozen.LaneG.TripleRef
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.LaneG.PerturbPairsLog
public import KineticRiesz.LaneG.PerturbTriples
public import KineticRiesz.LaneG.PerturbP0

/-!
# Provider for `KineticRiesz.LaneG.lem_perturb` (lem:perturb, source l.6226-6236)

Exports `KineticRiesz.Impl.LaneG.lem_perturb` at the frozen type (laneg.lem_perturb_v1). Pairs (`d ≥ 2`):
P0 nonvacuity, P3b (`s > 0`) or P3c (`s = 0`), assembled by P6c. Triples (`d = 1`): H's staged
`triple_asymptotics` gives the neighbourhood `U` (depending only on `s`), then P0, P3d and P6c.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG

open MeasureTheory Filter Topology Set KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb

theorem tendsto_lipL_pos {d : ℕ} {s D H : ℝ} (hs : 0 < s) (hsd : s < d) (hD : 0 < D) (hDH : D < H)
    (hDs : D * s < 1) :
    Tendsto (fun N : ℕ => lipL d s D N * stepH H N ^ 2) atTop (𝓝 0) := by
  refine (tendsto_accelA_mul_stepH_sq_div hs hsd hD hDH hDs).congr fun N => ?_
  simp only [lipL, hs.ne', ite_false]
  ring

theorem rpow_stepH_sq {N : ℕ} (hN : (0 : ℝ) < N) :
    (N : ℝ) ^ (20 : ℝ) * stepH 1000 N ^ 2 = (N : ℝ) ^ (-1980 : ℝ) := by
  unfold stepH
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
  norm_num

theorem tendsto_lipL_zero {d : ℕ} :
    Tendsto (fun N : ℕ => lipL d 0 3 N * stepH 1000 N ^ 2) atTop (𝓝 0) := by
  refine (tendsto_nat_rpow_neg (by norm_num : (-1980 : ℝ) < 0)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [lipL, ite_true]
  rw [rpow_stepH_sq hNr]

theorem tendsto_accelA_zero {d : ℕ} :
    Tendsto (fun N : ℕ => accelA d 0 3 N * stepH 1000 N ^ 2 / sepB 3 N) atTop (𝓝 0) := by
  refine (tendsto_nat_rpow_neg (by norm_num : (-1977 : ℝ) < 0)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [accelA, ite_true]
  rw [rpow_stepH_sq hNr, sepB, ← Real.rpow_sub hNr]
  norm_num

/-- lem:perturb (l.6226-6236), at the exact frozen type of `KineticRiesz.LaneG.lem_perturb`. -/

theorem lem_perturb (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    -- pairs (d ≥ 2)
    (2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ D H : ℝ,
      ((0 < s → 1 / (d : ℝ) < D ∧ D < H ∧ H < 1 / s) ∧ (s = 0 → D = 3 ∧ H = 1000)) →
      ∀ ρC ρP C₀ R₀ r ρ₄ c : ℝ, 0 < ρC → 0 < ρP → 0 < C₀ → 2 * ρC < R₀ →
      (s = 0 → 0 < ρ₄ ∧ 0 < r ∧ r + ρ₄ < ρC ∧ 0 < c) →
      ∀ K : Set (PairParam d), IsCompact K → (∀ k ∈ K, IsPairParamDomain s k) →
      (∀ N : ℕ, 0 < N → ∀ k ∈ K, ∃ w, IsPairOrbit s lam N k w) ∧
      ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 2 * n →
        (∀ (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d 2),
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 2 n C P →
          (∀ i, ∃ k ∈ K, IsPairOrbit s lam (2 * n) k (w i)) →
          ∃ x : ℝ → Config d (2 * n),
            IsCFSolutionIcc (odeField s lam) (-stepH H (2 * n)) (stepH H (2 * n)) (grpConfig C P w 0) x ∧
            (∀ x', IsCFSolutionIcc (odeField s lam) (-stepH H (2 * n)) (stepH H (2 * n))
                (grpConfig C P w 0) x' → ∀ t ∈ Icc (-stepH H (2 * n)) (stepH H (2 * n)), x' t = x t) ∧
            ∀ t ∈ Icc (-stepH H (2 * n)) (stepH H (2 * n)), ∀ j,
              ‖(x t j).1 - (grpConfig C P w t j).1‖ ≤ Cst * t ^ 2 * accelA d s D (2 * n) ∧
              ‖(x t j).2 - (grpConfig C P w t j).2‖ ≤ Cst * |t| * accelA d s D (2 * n)) ∧
        ∀ (C P C' P' : Fin n → Pos d) (w : Fin n → ℝ → Config d 2),
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 2 n C P →
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 2 n C' P' →
          (∀ i, ∃ k ∈ K, IsPairOrbit s lam (2 * n) k (w i)) →
          ∀ x x' : ℝ → Config d (2 * n),
            IsCFSolutionIcc (odeField s lam) (-stepH H (2 * n)) (stepH H (2 * n)) (grpConfig C P w 0) x →
            IsCFSolutionIcc (odeField s lam) (-stepH H (2 * n)) (stepH H (2 * n)) (grpConfig C' P' w 0) x' →
            ∀ t ∈ Icc (-stepH H (2 * n)) (stepH H (2 * n)), ∀ j,
              max (‖((x t j).1 - (grpConfig C P w t j).1) - ((x' t j).1 - (grpConfig C' P' w t j).1)‖ /
                    stepH H (2 * n))
                  ‖((x t j).2 - (grpConfig C P w t j).2) - ((x' t j).2 - (grpConfig C' P' w t j).2)‖ ≤
                Cst * stepH H (2 * n) ^ 2 * lipL d s D (2 * n) *
                  ⨆ i, max (‖C i - C' i‖ / stepH H (2 * n)) ‖P i - P' i‖) ∧
    -- triples (d = 1, 0 < s < 1)
    -- (P-1) the neighbourhood depends only on s (sec:triple); λ, D, H and the allowed-set
    -- parameters are chosen after it
    (∀ hd : d = 1, ∃ U ∈ 𝓝 (tripleRef (⟨0, by omega⟩ : Fin d)),
      ∀ lam : ℝ, 0 < lam → ∀ D H : ℝ,
      ((0 < s → 1 / (d : ℝ) < D ∧ D < H ∧ H < 1 / s) ∧ (s = 0 → D = 3 ∧ H = 1000)) →
      ∀ ρC ρP C₀ R₀ r ρ₄ c : ℝ, 0 < ρC → 0 < ρP → 0 < C₀ → 2 * ρC < R₀ →
      (s = 0 → 0 < ρ₄ ∧ 0 < r ∧ r + ρ₄ < ρC ∧ 0 < c) →
      ∀ K : Set (Config d 3), IsCompact K → K ⊆ U → (∀ X ∈ K, IsMeanZero X) →
      (∀ N : ℕ, 0 < N → ∀ X ∈ K, ∃ w, IsTripleOrbit s lam N X w) ∧
      ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 3 * n →
        (∀ (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d 3),
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 3 n C P →
          (∀ i, ∃ X ∈ K, IsTripleOrbit s lam (3 * n) X (w i)) →
          ∃ x : ℝ → Config d (3 * n),
            IsCFSolutionIcc (odeField s lam) (-stepH H (3 * n)) (stepH H (3 * n)) (grpConfig C P w 0) x ∧
            (∀ x', IsCFSolutionIcc (odeField s lam) (-stepH H (3 * n)) (stepH H (3 * n))
                (grpConfig C P w 0) x' → ∀ t ∈ Icc (-stepH H (3 * n)) (stepH H (3 * n)), x' t = x t) ∧
            ∀ t ∈ Icc (-stepH H (3 * n)) (stepH H (3 * n)), ∀ j,
              ‖(x t j).1 - (grpConfig C P w t j).1‖ ≤ Cst * t ^ 2 * accelA d s D (3 * n) ∧
              ‖(x t j).2 - (grpConfig C P w t j).2‖ ≤ Cst * |t| * accelA d s D (3 * n)) ∧
        ∀ (C P C' P' : Fin n → Pos d) (w : Fin n → ℝ → Config d 3),
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 3 n C P →
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 3 n C' P' →
          (∀ i, ∃ X ∈ K, IsTripleOrbit s lam (3 * n) X (w i)) →
          ∀ x x' : ℝ → Config d (3 * n),
            IsCFSolutionIcc (odeField s lam) (-stepH H (3 * n)) (stepH H (3 * n)) (grpConfig C P w 0) x →
            IsCFSolutionIcc (odeField s lam) (-stepH H (3 * n)) (stepH H (3 * n)) (grpConfig C' P' w 0) x' →
            ∀ t ∈ Icc (-stepH H (3 * n)) (stepH H (3 * n)), ∀ j,
              max (‖((x t j).1 - (grpConfig C P w t j).1) - ((x' t j).1 - (grpConfig C' P' w t j).1)‖ /
                    stepH H (3 * n))
                  ‖((x t j).2 - (grpConfig C P w t j).2) - ((x' t j).2 - (grpConfig C' P' w t j).2)‖ ≤
                Cst * stepH H (3 * n) ^ 2 * lipL d s D (3 * n) *
                  ⨆ i, max (‖C i - C' i‖ / stepH H (3 * n)) ‖P i - P' i‖) := by
  have hs0 : 0 ≤ s := by rcases hs with h | h <;> linarith [h.1]
  refine ⟨fun hd2 lam hlam D H hDH ρC ρP C₀ R₀ r ρ₄ c hρC hρP hC₀ hR₀ _ K hK hKdom =>
    ⟨pairs_nonvacuous hs0 hlam K hKdom, ?_⟩, fun hd => ?_⟩
  · have hD : (0 < s → 1 / (d : ℝ) < D) ∧ (s = 0 → D = 3) :=
      ⟨fun h => (hDH.1 h).1, fun h => (hDH.2 h).1⟩
    rcases hs with ⟨hsp, hsd⟩ | ⟨rfl, hd⟩
    · obtain ⟨h1, h2, h3⟩ := hDH.1 hsp
      have hDpos : 0 < D := lt_of_le_of_lt (by positivity) h1
      have hDs : D * s < 1 := by
        have := mul_lt_mul_of_pos_right (h2.trans h3) hsp
        rwa [one_div, inv_mul_cancel₀ hsp.ne'] at this
      obtain ⟨Kb, hKb, hP⟩ := pairs_pos_pkg hsp hsd hlam hDpos h2 h3 (ρP := ρP) hK hKdom
      exact assemble s (Or.inl ⟨hsp, hsd⟩) (by norm_num) hlam hD hρC hC₀ hR₀
        (fun N w => ∃ k ∈ K, IsPairOrbit s lam N k w)
        ⟨Kb, hKb, fun A₀ hA₀ => let ⟨N₁, hN₁⟩ := hP A₀ hA₀; ⟨N₁, fun n hn w hw => hN₁ (2 * n) hn w hw⟩⟩
        (tendsto_lipL_pos hsp hsd hDpos h2 hDs)
        (tendsto_accelA_mul_stepH_sq_div hsp hsd hDpos h2 hDs)
    · obtain ⟨rfl, rfl⟩ := hDH.2 rfl
      obtain ⟨Kb, hKb, hP⟩ := pairs_log_pkg (ρP := ρP) hlam rfl hK hKdom
      exact assemble 0 (Or.inr ⟨rfl, hd⟩) (by norm_num) hlam hD hρC hC₀ hR₀
        (fun N w => ∃ k ∈ K, IsPairOrbit 0 lam N k w)
        ⟨Kb, hKb, fun A₀ hA₀ => let ⟨N₁, hN₁⟩ := hP A₀ hA₀; ⟨N₁, fun n hn w hw => hN₁ (2 * n) hn w hw⟩⟩
        tendsto_lipL_zero tendsto_accelA_zero
  · subst hd
    have hs1 : 0 < s ∧ s < 1 := by
      rcases hs with h | h
      · exact ⟨h.1, by simpa using h.2⟩
      · exact absurd h.2 (by norm_num)
    obtain ⟨U, hUn, cU, Cv, hcU, _, hUcol, hUprop⟩ := triple_asymptotics s hs1
    refine ⟨U, hUn, fun lam hlam D H hDH ρC ρP C₀ R₀ r ρ₄ c hρC hρP hC₀ hR₀ _ K hK hKU hK0 =>
      ⟨triples_nonvacuous hs1.1 hlam hUcol hKU, ?_⟩⟩
    have hD : (0 < s → 1 / ((1 : ℕ) : ℝ) < D) ∧ (s = 0 → D = 3) :=
      ⟨fun h => (hDH.1 h).1, fun h => (hDH.2 h).1⟩
    obtain ⟨h1, h2, h3⟩ := hDH.1 hs1.1
    have hDpos : 0 < D := lt_of_le_of_lt (by positivity) h1
    have hDs : D * s < 1 := by
      have := mul_lt_mul_of_pos_right (h2.trans h3) hs1.1
      rwa [one_div, inv_mul_cancel₀ hs1.1.ne'] at this
    have hsd : s < ((1 : ℕ) : ℝ) := by rw [Nat.cast_one]; exact hs1.2
    obtain ⟨Kb, hKb, hP⟩ := triples_pkg (lam := lam) (ρP := ρP) hs1.1 hs1.2 hlam hDpos h2 h3 hcU
      hUprop hK hKU hK0
    exact assemble s hs (by norm_num) hlam hD hρC hC₀ hR₀
      (fun N w => ∃ X ∈ K, IsTripleOrbit s lam N X w)
      ⟨Kb, hKb, fun A₀ hA₀ => let ⟨N₁, hN₁⟩ := hP A₀ hA₀; ⟨N₁, fun n hn w hw => hN₁ (3 * n) hn w hw⟩⟩
      (tendsto_lipL_pos hs1.1 hsd hDpos h2 hDs)
      (tendsto_accelA_mul_stepH_sq_div hs1.1 hsd hDpos h2 hDs)

end KineticRiesz.Impl.LaneG
