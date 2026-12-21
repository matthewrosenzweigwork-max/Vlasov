module

public import KineticRiesz.Impl.LaneA.ThClassFbStep
public import KineticRiesz.Impl.LaneA.ThClassFbAsym
public import KineticRiesz.Impl.LaneA.ThClassFbGrowth
public import KineticRiesz.Frozen.LaneF.GridDFT
public import KineticRiesz.Frozen.LaneF.FreqL1
public import KineticRiesz.Frozen.LaneF.ShortRep
public import KineticRiesz.Frozen.LaneF.GridAngle
public import KineticRiesz.Frozen.LaneF.SelfForce
public import KineticRiesz.Frozen.LaneF.AngAvgForce
public import KineticRiesz.Frozen.LaneF.GridDist
public import KineticRiesz.Frozen.LaneF.PlaneRadius
public import KineticRiesz.Frozen.LaneF.PowersCond
public import KineticRiesz.Frozen.LaneF.IsGridFamily
public import KineticRiesz.Frozen.LaneF.GridWeight
public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.LaneF.ArrayMap
public import KineticRiesz.Frozen.LaneF.NoiseOK
public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.Shared.planeRotation
public import KineticRiesz.Frozen.Shared.phaseRotation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# th:class TC-18b/c, eq:forcebound (author A; source l.4632-4637, proof l.4641-4821)

`tc18bc_forcebound` is the TC-18b/c text of the accepted interface `shared/TC17_19_interface.lean.txt` (fce11d8c),
fifth `example`, verbatim. Assembly: the splitting of `ẇ_i` (piece 5b), the within-grid bound (piece 4b-2), the pair bounds
(piece 5a), the numerical aggregation (5c-3) and the thresholds from eq:powers and the grid family (5c, 5c-2).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open KineticRiesz KineticRiesz.LaneF

namespace KineticRiesz.Impl.LaneA.ThClassForcebound

/-- Side deviations from the exceptional/special side hypotheses, with `C = max Csp 0`. -/
theorem dev_bounds {ng q : ℕ} (side : Fin ng → Fin q → ℕ) (m : ℕ) (spec exc : Finset (Fin ng))
    (Csp nl : ℝ) (hnl : 0 ≤ nl) (hord : ∀ i, i ∉ exc → ∀ l, side i l = m)
    (hsp : ∀ i ∈ spec, ∀ l, |(side i l : ℝ) - m| ≤ Csp * Real.sqrt m)
    (hex : ∀ i ∈ exc \ spec, ∀ l, |(side i l : ℝ) - m| ≤ Csp * nl) :
    (∀ i l, |(side i l : ℝ) - m| ≤ max Csp 0 * (Real.sqrt m + nl)) ∧
      (∀ i, i ∉ spec → ∀ l, |(side i l : ℝ) - m| ≤ max Csp 0 * nl) := by
  have hC := le_max_left Csp 0
  have hC0 := le_max_right Csp 0
  have hsq := Real.sqrt_nonneg (m : ℝ)
  have hA : ∀ i, i ∉ spec → ∀ l, |(side i l : ℝ) - m| ≤ max Csp 0 * nl := fun i hi l => by
    by_cases he : i ∈ exc
    · exact (hex i (Finset.mem_sdiff.2 ⟨he, hi⟩) l).trans (mul_le_mul_of_nonneg_right hC hnl)
    · rw [hord i he l, sub_self, abs_zero]; exact mul_nonneg hC0 hnl
  refine ⟨fun i l => ?_, hA⟩
  by_cases hs : i ∈ spec
  · refine (hsp i hs l).trans ?_
    calc Csp * Real.sqrt m ≤ max Csp 0 * Real.sqrt m := mul_le_mul_of_nonneg_right hC hsq
      _ ≤ max Csp 0 * (Real.sqrt m + nl) := mul_le_mul_of_nonneg_left (by linarith) hC0
  · exact (hA i hs l).trans (mul_le_mul_of_nonneg_left (by linarith) hC0)

/-- **TC-18b/c, eq:forcebound** (l.4632-4637). Statement: the interface text verbatim. -/
theorem tc18bc_forcebound :
  ∀ (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d), 2 ≤ d → 0 ≤ s → s < (d : ℝ) - 1 → 2 ≤ d - q →
    orbitExcess d q s < 1 / 4 → 0 < q →
  ∀ (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ) (m : ℕ → ℕ),
    PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ → IsGridFamily q β η lam nG m side →
  ∀ K : Set (Pos d), IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ Csp : ℝ,
  ∃ C c : ℝ, ∃ N₀ : ℕ, 0 < C ∧ 0 < c ∧ ∀ N, N₀ ≤ N →
    ∀ (spec exc : Finset (Fin (nG N))), spec ⊆ exc →
    (∀ i, i ∉ exc → ∀ l, side N i l = m N) →
    (∀ i ∈ spec, ∀ l, |(side N i l : ℝ) - m N| ≤ Csp * Real.sqrt (m N)) →
    (∀ i ∈ exc \ spec, ∀ l, |(side N i l : ℝ) - m N| ≤ Csp * (nG N : ℝ) ^ lam) →
    ∀ (X : Fin (nG N) → Pos d) (y : (i : Fin (nG N)) → GridIdx (side N i) → Pos d) (ρ : ℝ),
    0 ≤ ρ → ρ ≤ 1 → (∀ i, X i ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l (X i)) →
    (∀ i j, i ≠ j → (nG N : ℝ) ^ (-A) ≤ gridDist q hq (X i) (X j)) →
    (∀ i j, i ≠ j → (i ∈ exc ∨ j ∈ exc) → (nG N : ℝ) ^ (-A') ≤ gridDist q hq (X i) (X j)) →
    (∀ i j, i ≠ j → (i ∈ spec ∨ j ∈ spec) → (nG N : ℝ) ^ (-A'') ≤ gridDist q hq (X i) (X j)) →
    let n : ℝ := nG N
    let a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s
    let anorm : ℕ → ∀ i : Fin (nG N), (GridIdx (side N i) → Pos d) → ℝ := fun j i v =>
      ∑ k, Real.exp (ρ * freqL1 k) * (1 + (freqL1 k : ℝ)) ^ j * ‖gridDFT v k‖
    let Yj : ℕ → ℝ := fun j => ∑ i, anorm j i (y i)
    let eps2 : ℝ := (1 + Real.log (m N)) * (m N : ℝ) ^ max (s - q) 0 / n
    let Λ : ℝ := 1 + ⨆ i, n⁻¹ * ∑ j ∈ Finset.univ.erase i, gridDist q hq (X i) (X j) ^ (-a - 1)
    let x : (i : Fin (nG N)) → GridIdx (side N i) → Pos d := fun i α =>
      planeRotation q hq (gridAngle α) (X i + y i α)
    let Jr : Fin (nG N) → Fin (nG N) → Pos d → Pos d → Pos d := fun i j u u' =>
      if i ∉ exc ∧ j ∉ exc then
        (Fintype.card (GridIdx (side N j)) : ℝ)⁻¹ •
          ∑ α' : GridIdx (side N j), rieszForce s (u - planeRotation q hq (gridAngle α') u')
      else angAvgForce s q hq u u'
    let wdot : (i : Fin (nG N)) → GridIdx (side N i) → Pos d := fun i α =>
      planeRotation q hq (-gridAngle α)
          ((N : ℝ)⁻¹ • ∑ b ∈ (Finset.univ : Finset (Σ j, GridIdx (side N j))).erase ⟨i, α⟩,
            rieszForce s (x i α - x b.1 b.2)) -
        (selfForce s q hq N (side N i) (X i) +
          ∑ j ∈ Finset.univ.erase i, gridWeight N (side N) j • Jr i j (X i) (X j))
    Yj 1 ≤ n ^ (-A - 2) →
      ∑ i, anorm 0 i (wdot i) ≤ C * Λ * Yj 0 + C * eps2 * Yj 2 + Real.exp (-(c * n ^ (β - A')))
 := by
  intro d q s hq _hd2 hs hsd hdq _he14 hq0 β η lam A A' A'' R θ nG side m hP hG K hK δ hδ Csp
  obtain ⟨hβ, _, _, hlam, hlamβ, hA'A, hA''A', hA''0, _, _, _, _, _, _, _, hAβ, hA'β, hA''β, _, _, _⟩ := hP
  obtain ⟨Cwg, εwg, hCwg, hεwg, hwithin⟩ := ThClassWithinGrid.within_grid_le hq hq0 s hs K hK δ hδ
  obtain ⟨Cb, cb, Cx, hCb, hcb, hCx, hbetween⟩ := ThClassFb.between_pair_le hq hq0 s hs hsd hdq K hK δ hδ
  have hCs : 0 ≤ max Csp 0 := le_max_right _ _
  have hthr := ThClassFbAsym.fb_thresholds (a := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) (Cx := Cx)
    (Cq := 8 ^ q * Cb * (3 * q * 2 ^ q)) hβ hlam hlamβ hAβ hA'β hA''A' hA'A hA''0 hA''β hCs hcb hεwg
  have hcl : ∀ᶠ N in Filter.atTop, (∀ i ℓ, 0 < side N i ℓ) ∧ (∑ i, ∏ ℓ, side N i ℓ) = N := by
    obtain ⟨C, hC⟩ := hG.2
    exact hC.mono fun N h => ⟨h.1, h.2.1⟩
  have hev := ((ThClassFbGrowth.tendsto_nG hG hβ hlam).eventually hthr).and
    ((ThClassFbGrowth.side_bounds_ev hG).and hcl)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (2 * 8 ^ q * Cb) (Cwg * 2 * 8 ^ q * 2 ^ max (s - q) 0), cb / 32, N₀,
    lt_max_of_lt_left (by positivity), by positivity, ?_⟩
  intro N hN spec exc _hse hord hsp hex X y ρ hρ0 hρ1 hX hsepA hsepA' hsepA''
  dsimp only
  intro hY1
  obtain ⟨⟨hn1, hthrN⟩, ⟨hmlo, hmhi⟩, hSpos, hsum⟩ := hN₀ N hN
  have hn0 : (0 : ℝ) < nG N := by linarith
  have hng : 0 < nG N := by exact_mod_cast hn0
  have hbpos : 0 < (nG N : ℝ) ^ β := Real.rpow_pos_of_pos hn0 β
  have hm2r : (2 : ℝ) ≤ m N := (hthrN (m N) ((nG N : ℝ) ^ β / 8) hmlo hmhi le_rfl).1
  have hm2 : 2 ≤ m N := by exact_mod_cast hm2r
  have hm'nat : m N ≤ 2 * (m N / 2) + 1 ∧ 2 * (m N / 2) ≤ m N := by omega
  have hm'1 : (m N : ℝ) ≤ 2 * ((m N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hm'nat.1
  have hm'2 : 2 * ((m N / 2 : ℕ) : ℝ) ≤ m N := by exact_mod_cast hm'nat.2
  have hm'lo : (m N : ℝ) / 4 ≤ ((m N / 2 : ℕ) : ℝ) := by linarith
  have hm'hi : ((m N / 2 : ℕ) : ℝ) ≤ m N / 2 := by linarith
  have hm'β : (nG N : ℝ) ^ β / 8 ≤ ((m N / 2 : ℕ) : ℝ) := by linarith
  obtain ⟨-, hdev4, hu1, hE, hSp, ht, htx, hr0, hfin⟩ := hthrN (m N) ((m N / 2 : ℕ) : ℝ) hmlo hmhi hm'β
  have hnl : 0 ≤ (nG N : ℝ) ^ lam := (Real.rpow_pos_of_pos hn0 lam).le
  obtain ⟨hdev, hdevE⟩ := dev_bounds (side N) (m N) spec exc Csp ((nG N : ℝ) ^ lam) hnl hord hsp hex
  have key := ThClassFb.fb_fixed hq s hCwg hCb hcb hCx hwithin hbetween (side N) hSpos N hsum hng
    (m N) (m N / 2) hm2 hm'lo hm'hi spec exc hord hdev hdevE hdev4 X hX y ρ hρ0 hρ1
    (Real.rpow_pos_of_pos hn0 (-A)) (Real.rpow_pos_of_pos hn0 (-A')) hsepA hsepA' hsepA'' hu1
    (by linarith) (by linarith) hY1 ht htx hr0
  refine le_trans key ?_
  have hΛ0 : 0 ≤ 1 + ⨆ i, ((nG N : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
      gridDist q hq (X i) (X j) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - 1) := by
    have : 0 ≤ ⨆ i, ((nG N : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        gridDist q hq (X i) (X j) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - 1) :=
      Real.iSup_nonneg fun i => mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
        Real.rpow_nonneg (KineticRiesz.Impl.LaneF.gridDist_nonneg q hq _ _) _)
    linarith
  have hY0 : 0 ≤ ∑ i, ThClassSubmult.anorm ρ 0 (y i) :=
    Finset.sum_nonneg fun i _ => ThClassSubmult.anorm_nonneg ρ 0 (y i)
  have hY2 : 0 ≤ ∑ i, ThClassSubmult.anorm ρ 2 (y i) :=
    Finset.sum_nonneg fun i _ => ThClassSubmult.anorm_nonneg ρ 2 (y i)
  have heps : 0 ≤ (1 + Real.log (m N)) * ((m N : ℕ) : ℝ) ^ max (s - q) 0 / (nG N : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ m N by linarith)
    have := Real.rpow_nonneg (Nat.cast_nonneg (m N)) (max (s - q) 0)
    positivity
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hΛ0) hY0
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) heps) hY2
  · refine le_trans (le_of_eq ?_) hfin
    have hpow : ((nG N : ℝ) ^ (-A')) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) =
        (nG N : ℝ) ^ ((((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) * A') := by
      rw [← Real.rpow_mul hn0.le]; congr 1; ring
    rw [hpow, Real.rpow_add hn0, Real.rpow_one]
    ring

end KineticRiesz.Impl.LaneA.ThClassForcebound
