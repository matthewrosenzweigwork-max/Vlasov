module

public import KineticRiesz.LaneG.FailureAssemblyCondC
public import KineticRiesz.Impl.LaneG.FailureAssemblyCondTriple
public import KineticRiesz.Impl.LaneG.FailEntFiv6
public import KineticRiesz.Impl.LaneC.FailIII.I3S
public import KineticRiesz.Impl.LaneC.FailIII.I3DOfDk
public import KineticRiesz.Impl.LaneD.TriFiv2Up
public import KineticRiesz.LaneG.FailureNearFieldMean
public import KineticRiesz.LaneG.FailurePairLog
public import KineticRiesz.LaneG.FailurePairData
public import KineticRiesz.Impl.LaneG.FailurePairSmall
public import KineticRiesz.Impl.LaneG.FailEntFiv3
public import KineticRiesz.Impl.LaneD.FailRegDisp
public import KineticRiesz.Impl.LaneA.LemLocal

/-!
# th:failure: the final case split, CONDITIONAL on the two sub-chain outputs still open (lane G), version 2 (RC-1)

`th_failure_of_Fiii5_Fiv5g_v2` is the statement of the frozen `KineticRiesz.LaneG.th_failure` (text byte-copied from
`Frozen/LaneG/ThFailure.lean` by `Workers/G/tools/mk_provider2.py`, conclusion re-extracted from the output and asserted
byte-identical) with exactly two extra premises, both outputs of sub-chains that are NOT yet closed:

* `hDk` : the I3-Dk v2 conclusion for all `(d, s, δ)` (sub-chain (iii), Fiii5, author C; text byte-copied from
  `Workers/C/shared/I3Dk_v2.lean.txt`),
* `hDens` : `[DENS_A]` of FIV5_IFACES v3 for `d ≥ 2`, `IsFailData d 0 δ` AND `2 * δ.ρ₄ < δ.r` (sub-chain (iv), 5g, author D; the
  `DENS_A` body is byte-copied from v3; the antecedent `2 * δ.ρ₄ < δ.r` is the LANES 76 ruling / review RC-1: the source's "small
  balls", needed for `eq:anglelog` throughout the ball, l.6173-6175 and l.6729-6730).

Differences from `th_failure_of_Fiii5_Fiv5g` (FailureProviderCond, unchanged): the extra antecedent in `hDens`; the `d ≥ 2` witness is
`exists_isFailData_pairs_small` (FailurePairSmall: `ρ₄ = κ/32`, so `2 ρ₄ < r`), which also supplies `hρ4`; `hρ4` is passed to the
`failure_I4K_of_I3Dk_dens` (Fiv6) hypothesis function as `hDens d δ hd2 (hs0 ▸ hδ) hρ4` (the Fiv6 premise `hD` itself is unchanged,
so FailEntFiv6 is not re-issued). The frozen statement is not changed: `IsFailData`, `FailData` are Impl helpers and `th_failure` is
existential in its data.

Everything else is discharged by staged or queued theorems: I3-S (`FailIII.i3s_v2`), I3-D (`i3d_of_i3dk`), I4-K (`failure_I4K_of_I3Dk_dens`:
`s > 0` Fiv4 route, `s = 0` Fiv6 via `failure_I4K_zero_of_I3Dk_onePairA`/`failure_onePairA_of_dens`), I4-J+ (`failure_I4Jplus`),
I5-E (`fv5e_of_I4K`), I5-T (`i5T_failLaw`), I4-J0 (`FailEntFiv3.fiv3`), the data (`exists_isFailData_pairs_small` for `d ≥ 2`,
`exists_isFailData_reg_disp_one` for `d = 1`) and the sealed `lem_local`; the case `d ≥ 2` is `th_failure_pairs_of_subchains`, the case
`d = 1` is `th_failure_triples_of_subchains`. Distinct name; CONDITIONAL; NOT a provider. When Fiii5 and 5g are staged, the real
provider is `KineticRiesz.Impl.LaneG.th_failure d s hs := th_failure_of_Fiii5_Fiv5g_v2 (<C export>) (<D export>) d s hs`.
Author G; reviewer R.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailureSplit

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal NNReal BoundedContinuousFunction SchwartzMap

theorem th_failure_of_Fiii5_Fiv5g_v2
    (hDk : ∀ (d : ℕ) (s : ℝ) (δ : FailData d),
  (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) → IsFailData d s δ →
  (d = 1 → IsFailData1Reg d s δ) →
  (d = 1 → ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config d 3, IsGroupOrbit s 1 u →
    u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
      c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖) →
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ hk : k ≤ grpSize d * n,
      ENNReal.ofReal (1 - ε) •
          ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                Function.Injective fun i : Fin k =>
                  grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
              (failMix δ s j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
        prodLaw (failF δ s) k)
    (hDens : ∀ (d : ℕ) (δ : FailData d), 2 ≤ d → IsFailData d 0 δ → 2 * δ.ρ₄ < δ.r →
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ᶠ j : ℕ in atTop, ∃ C : ℝ, ∃ a : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ hk : k ≤ n, ∀ pat : Fin k → Fin (grpSize d),
        onePairMargA δ j lam n k hk pat ≤ ENNReal.ofReal (C * (n : ℝ) ^ a) • (volume : Measure (Config d k)))
    (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    let m : ℕ := if 2 ≤ d then 2 else 3
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Q : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
      InitCond f₀ (fun N => densLaw (Q N)) ∧ EnergyCond s f₀ (fun N => densLaw (Q N)) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Q N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Q N))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        ∫ x, φ x * spatialDensity (f 1) x = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Q (m * (n + 1) - 1 + 1))) ≤ 1 / 2 + ε) ∧
      (∀ hd : 2 ≤ d, ∀ A : Pos d ≃ₗᵢ[ℝ] Pos d,
        A (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
            EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1 →
          ∀ x v, f₀ (A x, A v) = f₀ (x, v)) ∧
      (0 < s → Tendsto (fun n : ℕ =>
          InformationTheory.klDiv (densLaw (Q (m * n))) (prodLaw f₀ (m * n)) /
            ENNReal.ofReal (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)))
          atTop (𝓝 (ENNReal.ofReal (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1))))) ∧
      (s = 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * ((2 * n : ℕ) : ℝ) ^ 2) ≤
            InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ∧
          InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ≤
            ENNReal.ofReal (C * ((2 * n : ℕ) : ℝ) ^ 2)) := by
  have hsd : s < d := by
    rcases hs with ⟨-, h⟩ | ⟨h0, h2⟩
    · exact h
    · rw [h0]; exact_mod_cast (by omega : 0 < d)
  by_cases hd : 2 ≤ d
  · obtain ⟨δ, hδ, hρ4⟩ := exists_isFailData_pairs_small hd hs
    have hreg : d = 1 → IsFailData1Reg d s δ := fun h => absurd h (by omega)
    have hdisp : d = 1 → ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config d 3, IsGroupOrbit s 1 u →
        u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
          c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖ := fun h => absurd h (by omega)
    have hDk' := hDk d s δ hs hδ hreg hdisp
    have hI4K := FailEnt.failure_I4K_of_I3Dk_dens δ hs hδ hreg hdisp hDk'
      (fun hs0 hd2 => hDens d δ hd2 (hs0 ▸ hδ) hρ4)
    exact th_failure_pairs_of_subchains (@KineticRiesz.Impl.LaneA.lem_local) hd s hs hδ
      (KineticRiesz.Impl.LaneC.FailIII.i3s_v2 d s δ hs hδ hreg hdisp)
      (KineticRiesz.Impl.LaneC.FailIII.i3d_of_i3dk δ s hDk')
      hI4K
      (fun hsp => KineticRiesz.Impl.LaneD.TriEnt.failure_I4Jplus δ hsd hδ hreg hdisp hsp)
      (fv5e_of_I4K d s δ hs hδ hreg hdisp hI4K)
      (i5T_failLaw δ hs hδ)
      (fun hs0 => by subst hs0; exact KineticRiesz.Impl.LaneG.FailEntFiv3.fiv3 d δ hd hδ)
  · have hsp : 0 < s := by
      rcases hs with ⟨h, -⟩ | ⟨-, h2⟩
      · exact h
      · exact absurd h2 hd
    obtain rfl : d = 1 := KineticRiesz.Impl.LaneG.FailEnt.eq_one_of_triple hd hsp hsd
    obtain ⟨δ, hδ, hregδ, hdispδ⟩ := KineticRiesz.Impl.LaneD.FailRegDisp.exists_isFailData_reg_disp_one s hsp
      (by exact_mod_cast hsd)
    have hreg : (1 : ℕ) = 1 → IsFailData1Reg 1 s δ := fun _ => hregδ
    have hdisp : (1 : ℕ) = 1 → ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config 1 3, IsGroupOrbit s 1 u →
        u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
          c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖ := fun _ => hdispδ
    have hDk' := hDk 1 s δ hs hδ hreg hdisp
    have hI4K := FailEnt.failure_I4K_of_I3Dk_dens δ hs hδ hreg hdisp hDk'
      (fun hs0 _ => absurd hs0 hsp.ne')
    exact th_failure_triples_of_subchains (@KineticRiesz.Impl.LaneA.lem_local) hd s hs hδ hregδ
      (KineticRiesz.Impl.LaneC.FailIII.i3s_v2 1 s δ hs hδ hreg hdisp)
      (KineticRiesz.Impl.LaneC.FailIII.i3d_of_i3dk δ s hDk')
      hI4K
      (fun hsp' => KineticRiesz.Impl.LaneD.TriEnt.failure_I4Jplus δ hsd hδ hreg hdisp hsp')
      (fv5e_of_I4K 1 s δ hs hδ hreg hdisp hI4K)
      (i5T_failLaw δ hs hδ)
      (fun hs0 => absurd hs0 hsp.ne')

end KineticRiesz.Impl.LaneG.FailureSplit
