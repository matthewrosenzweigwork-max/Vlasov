module

public import KineticRiesz.Impl.LaneH.GavgOfIdeal
public import KineticRiesz.Impl.LaneH.G4b.IdealComp
public import KineticRiesz.Impl.LaneH.G4b.Meas
public import KineticRiesz.Impl.LaneH.G4b.Continue
public import KineticRiesz.Impl.LaneH.CenterMeas
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlowExt
public import KineticRiesz.Frozen.Shared.IsPerturbedRieszSol
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.smoothLifespanBwd
public import KineticRiesz.Frozen.Shared.smoothLifespanFwd
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! # Lane H CONDITIONAL helper: lem:gavg G4b assembly `idealMajorant_of_local_stab` (G4b interface v2)

Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C. CONDITIONAL on `hloc1`, `hloc5` (frozen lem_local clauses
(1), (5)), `hstab` (RemStability v5 `rem_stability_cutoff`) and `hcont` (RemStability v4 `rem_stability_contdep`):
a distinct name, never a provider, no closure count (LANES 10, 25, 28, 38). Source: eq:ideal, l.7721-7766.
The statement is a byte slice of the accepted G4b interface v2 (Workers/H/shared/G4b_interface_v2.lean.txt, 4a6ea69d…),
inserted by tools/gen_assembly.py. It builds `IdealMajorant … (gavgC₀ d positiveKind c)`, the premise `hI` of
`lem_gavg_v3_of_ideal`, at the same `C₀`.

Route (per fixed `η, A`): `r := restrictRadius positiveKind η` (centres and boosts), `R₀ := 2r + 1`, `C₀ := gavgC₀ … η`.
* rate `ε_L → 0`: `exists_tendsto_zero_of_forall` on G4b-6 `idealComp_of_stab` (fields 3-6 for every solution on `[-h,h]`);
* `L₀`: that, together with G4b-5(b) `contBounds_of_stab` and `L ≥ 1`;
* `sol := g4cSol` (field 2: G4c `measurable_g4cSol` from `hcont`);
* field 1 on the good event (centre event, centres and boosts in the `r`-ball, a.e. by `paramLaw_ae_centerEvent`,
  `paramLaw_ae_centers_mem_ball`, `paramLaw_ae_boosts_mem_ball`): G4b-5(c) `uniqueSol_of_continuation` (hloc1, hloc5 at
  `f₀ = gZero`, bounds from `contBounds_of_stab`) gives a solution on `[-h,h]`; uniqueness is hloc1's;
* `comp ϖ` := the components chosen from `idealComp_of_stab` at `δ = ε L` on the good event, `0` elsewhere.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology Metric
open KineticRiesz.LaneG (densLaw)
open scoped ENNReal NNReal ContDiff SchwartzMap
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ}

/-- `gZero` is smooth with compact support. -/
theorem g4b_gZero_reg {L : ℕ} {G0 : Phase d → ℝ}
    (hG0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G0 ∧ HasCompactSupport G0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ϖ : Fin L → Pos d × Pos d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gZero G0 ℓ ϖ) ∧ HasCompactSupport (gZero G0 ℓ ϖ) := by
  have hψ := G4b.contDiff_packetFun hG0.1 ℓ
  obtain ⟨Rψ, hRψ⟩ := isBounded_iff_forall_norm_le.1
    (G4b.hasCompactSupport_packetFun hG0.2 hℓ).isCompact.isBounded
  have hψR : tsupport (G4b.packetFun G0 ℓ) ⊆ closedBall 0 Rψ := fun z hz =>
    mem_closedBall_zero_iff.2 (hRψ z hz)
  rw [G4b.gZero_eq_sum]
  refine ⟨contDiff_const.mul (ContDiff.sum fun j _ => hψ.comp (contDiff_id.sub contDiff_const)), ?_⟩
  exact (isCompact_closedBall (0 : Phase d) (‖ϖ‖ + Rψ)).of_isClosed_subset (isClosed_tsupport _)
    (G4b.tsupport_avg_subset hψR fun j => (norm_le_pi_norm ϖ j : ‖(ϖ j : Phase d)‖ ≤ ‖ϖ‖))

/-- `0 < restrictRadius` for `0 < η < 1`. -/
theorem g4b_restrictRadius_pos (positiveKind : Bool) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    0 < restrictRadius positiveKind η := by
  unfold restrictRadius
  split_ifs
  · exact inv_pos.2 hη0
  · linarith

/-- G4b assembly, CONDITIONAL on `hloc1`, `hloc5`, `hstab`, `hcont`. Not a provider. -/
theorem idealMajorant_of_local_stab :
  ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d)
    (G : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (Uplus Uminus : Phase d → Pos d)
    (hG0 : ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (hρ : ∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ)))
    (hM : ∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M)
    (hUp : TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)))
    (hUm : TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)))
    (hUpm : AEMeasurable Uplus (densMeas (G 0))) (hUmi : Integrable Uminus (densMeas (G 0)))
    (hlaw : (densMeas (G 0)).map Uminus = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)))
    (hmean : ∫ z, Uminus z ∂(densMeas (G 0)) = 0)
    (positiveKind : Bool) (c p : Pos d → ℝ)
    (hcp : (∀ q ∈ ({c, p} : Set (Pos d → ℝ)), IsProbDens q ∧
        (∀ x y : Pos d, ‖x‖ = ‖y‖ → q x = q y) ∧
        (positiveKind = false → ContDiff ℝ ∞ q ∧ (∀ x, ‖x‖ < 1 → 0 < q x) ∧
            ∀ x, 1 ≤ ‖x‖ → q x = 0) ∧
        (positiveKind = true → ∃ κ : ℝ, ∀ x, q x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)))))
    (D : ℝ) (hD : 1 / (d : ℝ) < D ∧ D < 1 / s)
    -- CONDITIONAL premise: frozen lem_local clause (1), at the ambient `d`
    (hloc1 : ∀ (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
      (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
      (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
        ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀),
      (∀ κ : ℝ, (∃ τ : ℝ, 0 < τ ∧ ∃ f, IsSmoothRieszSol s κ f₀ (-τ) τ f ∧
          ∀ f', IsSmoothRieszSol s κ f₀ (-τ) τ f' → ∀ t ∈ Icc (-τ) τ, f' t = f t) ∧
        ∀ (a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f →
          IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f t = f' t))
    -- CONDITIONAL premise: frozen lem_local clause (5), at the ambient `d`
    (hloc5 : ∀ (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
      (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
      (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
        ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀),
      (HasCompactSupport f₀ → ∀ κ : ℝ,
        (smoothLifespanFwd s κ f₀ < ⊤ →
          ¬ ∃ R B : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < smoothLifespanFwd s κ f₀ →
            ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ 0 b f → ∀ t ∈ Icc 0 (b : ℝ),
              tsupport (f t) ⊆ Metric.closedBall 0 R ∧
              ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) ∧
        (smoothLifespanBwd s κ f₀ < ⊤ →
          ¬ ∃ R B : ℝ, ∀ a : ℝ≥0, (a : ℝ≥0∞) < smoothLifespanBwd s κ f₀ →
            ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ (-(a : ℝ)) 0 f →
              ∀ t ∈ Icc (-(a : ℝ)) 0,
              tsupport (f t) ⊆ Metric.closedBall 0 R ∧
              ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B)))
    -- CONDITIONAL premise: rem_stability_cutoff (RemStability v5), at the ambient `d`
    (hstab : ∀ (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (κ : ℝ)
      (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
      (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hcpt : HasCompactSupport f₀)
      (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (f : ℝ → Phase d → ℝ) (hf : IsSmoothRieszSol s κ f₀ a b f)
      (Φ : ℝ → Phase d → Phase d) (hΦ : IsSmoothCharFlow s κ f a b Φ)
      (U : Set (Pos d)) (hU : IsOpen U)
      (hKU : closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x} ⊆ U)
      (χ : Pos d → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχU : tsupport χ ⊆ U)
      (hχc : HasCompactSupport χ)
      (hχ1 : ∃ V : Set (Pos d), IsOpen V ∧
        closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x} ⊆ V ∧ ∀ x ∈ V, χ x = 1)
      (G : ℕ → ℝ → Pos d → Pos d)
      (hGx : ∀ j t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G j t) U)
      (hGt : ∀ j, ∀ x ∈ U, Continuous (fun t => G j t x))
      (hGbd : ∀ j k : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G j t) x‖ ≤ C)
      (hG : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ U,
        ‖iteratedFDeriv ℝ k (G j t) x‖ < ε),
      (∀ (aj bj : ℕ → ℝ), (∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b) →
        ∀ F : ℕ → ℝ → Phase d → ℝ,
        (∀ᶠ j in atTop, IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j)) →
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ z, ∀ i ≤ k,
          ‖iteratedFDeriv ℝ i (F j t) z - iteratedFDeriv ℝ i (f t) z‖ < ε) ∧
      ∀ (aj bj : ℕ → ℝ), (∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b) →
        ∀ (F : ℕ → ℝ → Phase d → ℝ) (Ψ : ℕ → ℝ → Phase d → Phase d),
        (∀ᶠ j in atTop, IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j)) →
        (∀ᶠ j in atTop, IsSmoothCharFlowExt s κ (fun t x => χ x • G j t x) (F j) (aj j) (bj j) (Ψ j)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ z ∈ tsupport f₀,
          ‖Ψ j t z - Φ t z‖ < ε)
    -- CONDITIONAL premise: rem_stability_contdep (RemStability v4), at the ambient `d`
    (hcont : ∀ (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (κ : ℝ)
      (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
      (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hcpt : HasCompactSupport f₀)
      (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (f : ℝ → Phase d → ℝ) (hf : IsSmoothRieszSol s κ f₀ a b f)
      (Φ : ℝ → Phase d → Phase d) (hΦ : IsSmoothCharFlow s κ f a b Φ)
      (C : Set (Phase d)) (hC : IsCompact C)
      (g₀ : ℕ → Phase d → ℝ) (hg₀ : ∀ n, IsProbDensity (g₀ n))
      (hg₀sm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g₀ n)) (hg₀C : ∀ n, tsupport (g₀ n) ⊆ C)
      (hg₀lim : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (g₀ n) z - iteratedFDeriv ℝ i f₀ z‖ < ε),
      (∀ᶠ n in atTop, ∃ fn Φn, IsSmoothRieszSol s κ (g₀ n) a b fn ∧ IsSmoothCharFlow s κ fn a b Φn) ∧
      (∀ F : ℕ → ℝ → Phase d → ℝ,
        (∀ᶠ n in atTop, IsSmoothRieszSol s κ (g₀ n) a b (F n)) →
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ z, ∀ i ≤ k,
          ‖iteratedFDeriv ℝ i (F n t) z - iteratedFDeriv ℝ i (f t) z‖ < ε)),
    IdealMajorant s G positiveKind c p D (gavgC₀ d positiveKind c) := by
  intro d hd s hs hsd G Φ Uplus Uminus hG0 hG hρ hM hUp hUm hUpm hUmi hlaw hmean positiveKind c p hcp D hD
    hloc1 hloc5 hstab hcont
  refine ⟨fun η hη0 hη1 A hA => ?_⟩
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  have hr0 := g4b_restrictRadius_pos positiveKind hη0 hη1
  have hC₀ : 0 ≤ gavgC₀ d positiveKind c η := (gavgC₀_pos positiveKind c η).le
  have hR₀ : (0 : ℝ) < 2 * restrictRadius positiveKind η + 1 := by linarith
  have hr2 : 2 * restrictRadius positiveKind η ≤ 2 * restrictRadius positiveKind η + 1 := by linarith
  obtain ⟨ε, hε, hεev⟩ := G4b.exists_tendsto_zero_of_forall
    (G4b.idealComp_of_stab hd hs hsd hG0 hG hstab hD.1 hD.2 hC₀ hR₀ hr2
      (P := restrictRadius positiveKind η) hA)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hεev.and ((G4b.contBounds_of_stab hd hs hsd hG0 hG hM hstab hD.1 hD.2 hC₀
    hR₀ hr2 (P := restrictRadius positiveKind η) hA.le).and (eventually_ge_atTop 1)))
  refine ⟨ε, hε, L₀, fun L hL => ?_⟩
  obtain ⟨hQ, hB, hL1⟩ := hL₀ L hL
  dsimp only
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hℓ : 0 < (L : ℝ) ^ (-1 / s) := Real.rpow_pos_of_pos hLpos _
  have hh : 0 ≤ A * (L : ℝ) ^ (-1 / s) := (mul_pos hA hℓ).le
  -- the good event
  have hae : ∀ᵐ ϖ ∂(paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
      (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (gavgC₀ d positiveKind c η)
      (2 * restrictRadius positiveKind η + 1)),
      CenterEvent ((L : ℝ) ^ (-D)) (gavgC₀ d positiveKind c η) (2 * restrictRadius positiveKind η + 1) ϖ ∧
      (∀ j, ‖(ϖ j).1‖ ≤ restrictRadius positiveKind η) ∧ (∀ j, ‖(ϖ j).2‖ ≤ restrictRadius positiveKind η) := by
    filter_upwards [paramLaw_ae_centerEvent _ _ _ _ _,
      paramLaw_ae_centers_mem_ball _ c _ _ _ _, paramLaw_ae_boosts_mem_ball _ _ p _ _ _] with ϖ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- field 1 on the good event
  have hgood : ∀ ϖ : Fin L → Pos d × Pos d,
      CenterEvent ((L : ℝ) ^ (-D)) (gavgC₀ d positiveKind c η) (2 * restrictRadius positiveKind η + 1) ϖ ∧
      (∀ j, ‖(ϖ j).1‖ ≤ restrictRadius positiveKind η) ∧ (∀ j, ‖(ϖ j).2‖ ≤ restrictRadius positiveKind η) →
      IsUniqueSmoothSol s (gZero (G 0) ((L : ℝ) ^ (-1 / s)) ϖ) (-(A * (L : ℝ) ^ (-1 / s)))
        (A * (L : ℝ) ^ (-1 / s)) (G4b.g4cSol s ((L : ℝ) ^ (-1 / s)) (A * (L : ℝ) ^ (-1 / s)) (G 0) ϖ) := by
    intro ϖ hg
    have hf₀ := G4b.isProbDensity_gZero hL1 hG0.2.2 hℓ ϖ
    obtain ⟨hsm, hcpt⟩ := g4b_gZero_reg ⟨hG0.1, hG0.2.1⟩ hℓ ϖ
    obtain ⟨⟨τ, hτ, f, hf, -⟩, huq⟩ := hloc1 s hs' _ hf₀ (Or.inl ⟨hsm, hcpt⟩) 1
    obtain ⟨hcF, hcB⟩ := hloc5 s hs' _ hf₀ (Or.inl ⟨hsm, hcpt⟩) hcpt 1
    obtain ⟨f', hf'⟩ := G4b.uniqueSol_of_continuation hh ⟨τ, hτ, f, hf⟩ huq hcF hcB (hB ϖ hg.1 hg.2.1 hg.2.2)
    have hmem : ϖ ∈ G4b.g4cGood L s ((L : ℝ) ^ (-1 / s)) (A * (L : ℝ) ^ (-1 / s)) (G 0) := ⟨f', hf'.1⟩
    exact ⟨G4b.g4cSol_spec hmem, fun f'' hf'' t ht =>
      huq _ _ (neg_nonpos.2 hh) hh f'' _ hf'' (G4b.g4cSol_spec hmem) t ht⟩
  classical
  refine ⟨G4b.g4cSol s ((L : ℝ) ^ (-1 / s)) (A * (L : ℝ) ^ (-1 / s)) (G 0),
    fun ϖ => if hg : CenterEvent ((L : ℝ) ^ (-D)) (gavgC₀ d positiveKind c η)
        (2 * restrictRadius positiveKind η + 1) ϖ ∧
        (∀ j, ‖(ϖ j).1‖ ≤ restrictRadius positiveKind η) ∧ (∀ j, ‖(ϖ j).2‖ ≤ restrictRadius positiveKind η)
      then Classical.choose (hQ ϖ hg.1 hg.2.1 hg.2.2 _ (hgood ϖ hg).1) else fun _ _ _ => 0,
    ?_, G4b.measurable_g4cSol hL1 hs hsd hG0 hℓ hh hcont, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hae] with ϖ hg
    exact hgood ϖ hg
  · filter_upwards [hae] with ϖ hg
    simp only [dite_eq_left hg]
    exact (Classical.choose_spec (hQ ϖ hg.1 hg.2.1 hg.2.2 _ (hgood ϖ hg).1)).1
  · filter_upwards [hae] with ϖ hg
    simp only [dite_eq_left hg]
    exact (Classical.choose_spec (hQ ϖ hg.1 hg.2.1 hg.2.2 _ (hgood ϖ hg).1)).2.1
  · filter_upwards [hae] with ϖ hg
    simp only [dite_eq_left hg]
    exact (Classical.choose_spec (hQ ϖ hg.1 hg.2.1 hg.2.2 _ (hgood ϖ hg).1)).2.2.1
  · filter_upwards [hae] with ϖ hg
    simp only [dite_eq_left hg]
    exact (Classical.choose_spec (hQ ϖ hg.1 hg.2.1 hg.2.2 _ (hgood ϖ hg).1)).2.2.2

end KineticRiesz.Impl.LaneH
