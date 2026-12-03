import Mathlib
import HRS.Stochastic.SDE
import HRS.Stochastic.QuadraticVariation
import TerminalFieldCoulomb.Hierarchy.AuxGlobal

/-!
# The energy identity wired to solutions, up to the exit of an energy sublevel
(supporting estimate `energy_identity`, manuscript the corresponding source passage; advisory A17(v))

Source (the corresponding source passage). "For either local or full potential `G` put
`H = N⁻¹ ∑ᵢ |Vᵢ|²/2 + N⁻² ∑_{i<j} G(Xᵢ - Xⱼ)`. Up to the first exit from an energy sublevel, Itô's
formula and oddness give `dH = (3ν + N⁻¹ ∑ᵢ Vᵢ · Fᵢ) ds + dM`,
`d⟨M⟩ = 2ν N⁻² ∑ᵢ |Vᵢ|² ds ≤ 4ν H ds / N`, where `Fᵢ = E(s,Xᵢ) + cᵢ` in `eq:aux` and `Fᵢ = 0` in
`eq:system`."

Formal content. `energy_identity_wired`: for an *arbitrary* strong solution `Y` (on `[0, τ)`,
collision-free) of the force-drift SDE `dX = V ds, dV = (N⁻¹ ∑ K_G + F) ds + √(2ν) dW` and the exit
time `ρ` of `Y` from the energy sublevel `{H < M, |x| < R}` (inside the collision-free set), there
is a square-integrable progressive integrand `Ψ` such that, writing `M = ∫ Ψ dW` (the genuine HRS
Itô integral: a continuous `L²` martingale with mean zero and `M² - ∫ ∑ₖ Ψₖ²` a martingale):
* a.s., for `t ∈ [0,T]`, `t < τ`, `t ≤ ρ`:
  `H(Y_t) = H(Y_0) + ∫₀ᵗ (3ν + N⁻¹ ∑ᵢ ⟪Vᵢ, Fᵢ⟫) ds + M_t`;
* `Ψ` vanishes outside `[0,T]` and after a stopping time `σ` with `σ = ρ` on `[0, τ)`
  (`t ≤ σ ↔ t ≤ ρ` for `0 ≤ t < τ`), and `M` is stopped at `σ`;
* the quadratic-variation density: a.s., for `s ∈ [0,T]`, `s < τ`, `s ≤ ρ`,
  `∑ₖ Ψₖ(s)² ≤ 2ν N⁻² ∑ᵢ |Vᵢ(s)|²`, with equality when `Y₀ ∈ {H < M, |x| < R}`; together with
  `qv_le` this is `d⟨M⟩ ≤ 4ν H ds / N`.
The instances `eq:aux` (`G = g_L`) and `eq:system` (`G = g`, `F = 0`) are
`energy_identity_aux` and `energy_identity_system`.

Semantic decision: the sublevel is the energy–position sublevel `{H < M, |x| < R}` of
`AuxGlobal` (open, with compact closure inside the collision-free set). The position cap is part
of the localisation only: on `[0,T]` it does not bind for `R > |X(0)| + T √(2NM)`, and as
`M, R → ∞` the exit times exhaust the lifetime.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {G : Space → ℝ} {KG : Space → Space} {N : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

/-- Two paths continuous on `[0,c]`, equal on `[0,c)` and at `0`, agree at `c`. -/
theorem eq_of_eqOn_Ico {E : Type*} [TopologicalSpace E] [T2Space E] {y z : ℝ → E} {c : ℝ}
    (hc : 0 ≤ c) (hy : ContinuousOn y (Icc 0 c)) (hz : ContinuousOn z (Icc 0 c))
    (h0 : y 0 = z 0) (h : ∀ s, 0 ≤ s → s < c → y s = z s) : y c = z c := by
  rcases eq_or_lt_of_le hc with rfl | hc
  · exact h0
  · have := Set.EqOn.of_subset_closure (s := Ico 0 c) (t := Icc 0 c) (fun s hs => h s hs.1 hs.2)
      hy hz Ico_subset_Icc_self (by rw [closure_Ico hc.ne])
    exact this ⟨hc.le, le_rfl⟩

/-- `t ≤ exitTime` iff the path stays in `O` on `[0,t)`. -/
theorem le_exitTime_iff {E : Type*} [TopologicalSpace E] (Y : ℝ → Ω → E) (O : Set E) (ω : Ω)
    (t : ℝ) : (t : WithTop ℝ) ≤ HRS.exitTime Y O 0 ω ↔ ∀ s, 0 ≤ s → s < t → Y s ω ∈ O := by
  rw [← not_lt, HRS.exitTime, hittingAfter_lt_iff]
  simp only [mem_Ico, mem_compl_iff, not_exists, not_and, not_not]
  exact ⟨fun h s hs hst => h s ⟨hs, hst⟩, fun h s hs => h s hs.1 hs.2⟩

/-- **Energy identity wired to solutions, up to exit** (`eq:energy`, the corresponding source passage). -/
theorem energy_identity_wired (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 ≤ ν) (hG : IsPairPotential G KG)
    (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) (hGinf : Tendsto G (𝓝[≠] 0) atTop)
    {F : ℝ → PS N → Cfg N} (hbL : HRS.IsLocLipschitzDrift (noColl N) (forceDrift KG N F))
    {T : ℝ} (hT : 0 ≤ T) {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀)
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) (M R : ℝ) :
    ∃ (Ψ : ℝ → Ω → Fin N × Fin 3 → ℝ) (σ : Ω → WithTop ℝ),
      HRS.IsProgressiveL2 P ℱ Ψ ∧ IsStoppingTime ℱ σ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω →
        ((t : WithTop ℝ) ≤ σ ω ↔ (t : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO G N M R) 0 ω)) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω →
        (t : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO G N M R) 0 ω →
        IntegrableOn (fun s => 3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪(Y s ω).2 i, F s (Y s ω) i⟫) (Icc 0 t) ∧
        pairEnergy G N (Y t ω) = pairEnergy G N (Y₀ ω) +
          (∫ s in Icc 0 t, (3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪(Y s ω).2 i, F s (Y s ω) i⟫)) +
          HRS.itoIntegral P ℱ W Ψ t ω) ∧
      (∀ s ω, (s ∉ Icc 0 T ∨ σ ω < (s : WithTop ℝ)) → Ψ s ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ (c t : ℝ), σ ω = c → c ≤ t →
        HRS.itoIntegral P ℱ W Ψ t ω = HRS.itoIntegral P ℱ W Ψ c ω) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Icc 0 T, (s : WithTop ℝ) < τ ω → (s : WithTop ℝ) ≤ σ ω →
        ∑ k, Ψ s ω k ^ 2 ≤ 2 * ν * ((N : ℝ) ^ 2)⁻¹ * ∑ i, ‖(Y s ω).2 i‖ ^ 2 ∧
        (Y₀ ω ∈ energySublevelO G N M R →
          ∑ k, Ψ s ω k ^ 2 = 2 * ν * ((N : ℝ) ^ 2)⁻¹ * ∑ i, ‖(Y s ω).2 i‖ ^ 2)) := by
  classical
  obtain ⟨δ, hδ, hδG⟩ := exists_sep_of_tendsto hGinf ((N : ℝ) ^ 2 * M)
  set O := energySublevelO G N M R with hO
  set K := energySublevelK G N M R δ with hKdef
  have hK : IsCompact K := isCompact_energySublevelK hG hδ
  have hKU : K ⊆ noColl N := energySublevelK_subset_noColl hδ
  have hOK : O ⊆ K := energySublevelO_subset_K hG0 hδG
  have hOo : IsOpen O := isOpen_energySublevelO hG M R
  obtain ⟨b', hb', hb'eq⟩ := HRS.exists_trunc_drift (noColl N) (isOpen_noColl N) _ hbL hK hKU
  set Z : ℝ → Ω → PS N := fun t ω => HRS.picardLim b' (noiseVec N ν) (fun s => W s ω) (Y₀ ω) t
    with hZdef
  have hZm : ∀ t, Measurable[ℱ t] (Z t) := fun t =>
    HRS.measurable_picardLim hW b' hb' (noiseVec N ν) hY₀ t
  have hZc : ∀ ω, Continuous fun t => Z t ω := fun ω =>
    HRS.continuous_picardLim b' hb' (noiseVec N ν) (hW.cont ω) (Y₀ ω)
  have hZsol : ∀ ω, HRS.IsPathSolution b' (noiseVec N ν) (fun s => W s ω) (Y₀ ω) ⊤
      (fun t => Z t ω) :=
    fun ω => HRS.isPathSolution_picardLim b' hb' (noiseVec N ν) (hW.cont ω) (hW.zero ω) (Y₀ ω)
  have hZ0 : ∀ ω, Z 0 ω = Y₀ ω := fun ω => (hZsol ω).1
  set ρ : Ω → WithTop ℝ := HRS.exitTime Z O 0 with hρdef
  have hρ : IsStoppingTime ℱ ρ := HRS.isStoppingTime_exitTime ℱ Z hZm hZc hOo 0
  have hρ0 : ∀ ω, (0 : WithTop ℝ) ≤ ρ ω := fun ω => le_hittingAfter (u := Z) (s := Oᶜ) (n := 0) ω
  have hF1 : ∀ ω (t : ℝ), 0 ≤ t → (t : WithTop ℝ) < ρ ω → Z t ω ∈ O :=
    fun ω t ht htρ => HRS.mem_of_lt_exitTime Z O 0 ω t ht htρ
  have hF2 : ∀ ω, Y₀ ω ∈ O → ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) ≤ ρ ω → Z t ω ∈ K := by
    intro ω h0 t ht htρ
    rcases lt_or_eq_of_le htρ with hlt | heq
    · exact hOK (hF1 ω t ht hlt)
    · rcases eq_or_lt_of_le ht with h0t | h0t
      · subst h0t; rw [hZ0]; exact hOK h0
      · have hev : ∀ᶠ s in 𝓝[<] t, Z s ω ∈ K := by
          filter_upwards [Ioo_mem_nhdsLT h0t] with s hs
          exact hOK (hF1 ω s hs.1.le (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hs.2) htρ))
        exact hK.isClosed.mem_of_tendsto
          ((hZc ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hsolρ : HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ ρ Z := by
    refine ⟨hZm, hZ0, fun ω t _ _ => (hZc ω).continuousOn,
      Eventually.of_forall fun ω t ht htρ => ?_⟩
    obtain ⟨_, hint, heq⟩ := (hZsol ω).2 t ht (WithTop.coe_lt_top _)
    have hEq : EqOn (fun s => b' s (Z s ω)) (fun s => forceDrift KG N F s (Z s ω)) (Icc 0 t) := by
      intro s hs
      exact hb'eq s hs.1 _ (hOK (hF1 ω s hs.1 (lt_of_le_of_lt (WithTop.coe_le_coe.2 hs.2) htρ)))
    refine ⟨hint.congr_fun hEq measurableSet_Icc, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Icc hEq]
    simpa [HRS.ofNNRealTime] using heq
  -- pathwise uniqueness: `Y = Z` before `min τ ρ`
  have huniq := HRS.sde_pathwise_unique hW (noColl N) (isOpen_noColl N) _ hbL (noiseVec N ν) Y₀ hY
    hsolρ hYU (Eventually.of_forall fun ω t ht htρ => hKU (hOK (hF1 ω t ht htρ)))
  -- `Y = Z` up to and including `ρ`, before `τ`
  have hYZ : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → (t : WithTop ℝ) ≤ ρ ω →
      Y t ω = Z t ω := by
    filter_upwards [huniq] with ω hω t ht htτ htρ
    refine eq_of_eqOn_Ico (y := fun s => Y s ω) (z := fun s => Z s ω) ht
      (hY.cont ω t ht htτ) (hZc ω).continuousOn (by simp [hY.init, hZ0]) fun s hs hst => ?_
    have hs' : (s : WithTop ℝ) < (t : WithTop ℝ) := WithTop.coe_lt_coe.2 hst
    exact hω s hs (lt_min (hs'.trans htτ) (lt_of_lt_of_le hs' htρ))
  -- the exit times agree before `τ`
  have hρY : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω →
      ((t : WithTop ℝ) ≤ ρ ω ↔ (t : WithTop ℝ) ≤ HRS.exitTime Y O 0 ω) := by
    filter_upwards [hYZ] with ω hω t ht htτ
    rw [le_exitTime_iff Y O ω t]
    constructor
    · intro htρ s hs hst
      have hs' : (s : WithTop ℝ) < (t : WithTop ℝ) := WithTop.coe_lt_coe.2 hst
      rw [hω s hs (hs'.trans htτ) (le_of_lt (lt_of_lt_of_le hs' htρ))]
      exact hF1 ω s hs (lt_of_lt_of_le hs' htρ)
    · intro hYO
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨c, hc⟩ : ∃ c : ℝ, ρ ω = c :=
        ⟨(ρ ω).untop (ne_top_of_lt hlt), by simp⟩
      have hct : c < t := by rw [hc] at hlt; exact_mod_cast hlt
      have hc0 : 0 ≤ c := by have := hρ0 ω; rw [hc] at this; exact_mod_cast this
      have hcτ : (c : WithTop ℝ) < τ ω := lt_trans (WithTop.coe_lt_coe.2 hct) htτ
      have hZc' : Z c ω ∉ O := HRS.notMem_of_exitTime_eq Z O hOo 0 ω (hZc ω) c hc
      rw [← hω c hc0 hcτ hc.ge] at hZc'
      exact hZc' (hYO c hc0 hct)
  -- the truncated global solution as an Itô process
  set bproc : ℝ → Ω → PS N := fun s ω => b' (max s 0) (Z s ω) with hbprocdef
  have hbm : ∀ t, Measurable[ℱ t] (bproc t) := fun t =>
    (hb'.continuous_slice t).measurable.comp (hZm t)
  have hbc : ∀ ω, Continuous fun s => bproc s ω := fun ω =>
    HRS.continuous_bpos_comp b' hb' (hZc ω)
  have hbprog : IsProgressive ℱ bproc :=
    (StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t => (hbm t).stronglyMeasurable) hbc).isProgressive
  have hb : HRS.IsProgressiveLocL1 P ℱ bproc :=
    ⟨hbprog, fun _ => Eventually.of_forall fun ω => (hbc ω).integrableOn_Icc⟩
  have hΦ : HRS.IsProgressiveLocL2E P ℱ (fun (_ : ℝ) (_ : Ω) => noiseVec N ν) := by
    refine ⟨isProgressive_const ℱ _, fun _ => ae_of_all _ fun ω => ?_⟩
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  set X := HRS.itoProcess P ℱ W Y₀ bproc (fun _ _ => noiseVec N ν) with hXdef
  have hXZ : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → X t ω = Z t ω := by
    filter_upwards [HRS.localItoIntegralE_const hW (noiseVec N ν)] with ω hω t ht
    obtain ⟨_, _, heq⟩ := (hZsol ω).2 t ht (WithTop.coe_lt_top _)
    simp only [hXdef, HRS.itoProcess, hω t]
    rw [show Z t ω = (fun t => Z t ω) t from rfl, heq]
    congr 2
    · refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      simp only [hbprocdef, max_eq_left hs.1]
  -- the initial event and the modified stopping time `ρA`
  set A : Set Ω := {ω | Y₀ ω ∈ O} with hAdef
  have hAm : ∀ t, MeasurableSet[ℱ t] A := fun t => hY₀ t hOo.measurableSet
  set ρA : Ω → WithTop ℝ := fun ω => if ω ∈ Aᶜ then (((-1 : ℝ)) : WithTop ℝ) else ρ ω
    with hρAdef
  have hρA : IsStoppingTime ℱ ρA := by
    convert HRS.isStoppingTime_modify hρ (fun t => (hAm t).compl) (-1)
  have hρA_in : ∀ ω ∈ A, ρA ω = ρ ω := fun ω hω => by simp [hρAdef, hω]
  have hρA_out : ∀ ω ∉ A, ρA ω = ((-1 : ℝ) : WithTop ℝ) := fun ω hω => by simp [hρAdef, hω]
  have hρ_out : ∀ ω ∉ A, ρ ω = 0 := by
    intro ω hω
    refine le_antisymm ?_ (hρ0 ω)
    exact hittingAfter_le_of_mem (u := Z) (s := Oᶜ) le_rfl (by rw [hZ0]; exact hω)
  have hXK : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) ≤ ρA ω → X t ω ∈ K := by
    filter_upwards [hXZ] with ω hω t ht hle
    rw [hω t ht.1]
    by_cases hA : ω ∈ A
    · rw [hρA_in ω hA] at hle
      exact hF2 ω hA t ht.1 hle
    · rw [hρA_out ω hA] at hle
      have := WithTop.coe_le_coe.1 hle
      linarith [ht.1]
  have hbX : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) ≤ ρA ω →
      bproc t ω = forceDrift KG N F t (X t ω) := by
    filter_upwards [hXZ, hXK] with ω hω hk t ht hle
    have hZK : Z t ω ∈ K := by rw [← hω t ht.1]; exact hk t ht hle
    rw [hω t ht.1]
    simp only [hbprocdef, max_eq_left ht.1]
    exact hb'eq t ht.1 _ hZK
  have hito := energy_identity hW hT hG hN hν F hK hKU Y₀ hY₀ bproc hb ρA hρA hXK hbX
  dsimp only at hito
  set Ψ0 := HRS.itoIntegrand T K (fun _ y => pairEnergy G N y) X (fun _ _ => noiseVec N ν)
    with hΨ0def
  set Ψ := HRS.stopIntegrand Ψ0 ρA with hΨdef
  have hXprog : IsProgressive ℱ X := HRS.isProgressive_itoProcess Y₀ hY₀ bproc hbprog _
  have hXc : ∀ᵐ ω ∂P, Continuous fun t => X t ω := HRS.continuous_itoProcess Y₀ bproc hb _
  have hΨloc : HRS.IsProgressiveLocL2 P ℱ Ψ0 :=
    HRS.isProgressiveLocL2_itoIntegrand K hK.isClosed (noColl N) hKU _
      (isC12On_pairEnergy hG T) X hXprog hXc _ hΦ
  have hS := HRS.localItoIntegral_stopIntegrand hW hΨloc hρA
  have hψ : HRS.IsProgressiveL2 P ℱ
      (HRS.stopIntegrand (fun s ω k => ‖(fun (_ : ℝ) (_ : Ω) => noiseVec N ν) s ω k‖) ρA) :=
    (HRS.IsProgressiveL2.const P ℱ (fun k => ‖noiseVec N ν k‖)).stopIntegrand hρA
  have hL2 : HRS.IsProgressiveL2 P ℱ Ψ :=
    HRS.isProgressiveL2_stop_itoIntegrand (isC12On_pairEnergy hG T) hK hKU hXprog hΦ.prog hρA hψ
  have hLeq := HRS.localItoIntegral_eq_itoIntegral hW hL2
  refine ⟨Ψ, ρ, hL2, hρ, hρY, ?_, ?_, ?_, ?_⟩
  · -- the identity
    filter_upwards [hito, hXZ, hYZ, hρY, hLeq] with ω h1 h2 h3 h4 h5 t ht htτ htρY
    have htρ : (t : WithTop ℝ) ≤ ρ ω := (h4 t ht.1 htτ).2 htρY
    have hYX : ∀ s ∈ Icc 0 t, Y s ω = X s ω := by
      intro s hs
      have hs' : (s : WithTop ℝ) ≤ (t : WithTop ℝ) := WithTop.coe_le_coe.2 hs.2
      rw [h2 s hs.1, h3 s hs.1 (lt_of_le_of_lt hs' htτ) (hs'.trans htρ)]
    by_cases hA : ω ∈ A
    · obtain ⟨hint, he⟩ := h1 t ht (by rw [hρA_in ω hA]; exact htρ)
      have hEq : EqOn (fun s => 3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪(X s ω).2 i, F s (X s ω) i⟫)
          (fun s => 3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪(Y s ω).2 i, F s (Y s ω) i⟫) (Icc 0 t) := by
        intro s hs; simp only [hYX s hs]
      refine ⟨hint.congr_fun hEq measurableSet_Icc, ?_⟩
      rw [← setIntegral_congr_fun measurableSet_Icc hEq, hYX t ⟨ht.1, le_rfl⟩, ← h5 t]
      exact he
    · -- `Y₀ ∉ O`: then `ρ = 0`, so `t = 0`
      have ht0 : t = 0 := by
        have := htρ; rw [hρ_out ω hA] at this
        exact le_antisymm (by exact_mod_cast this) ht.1
      subst ht0
      refine ⟨by simp [IntegrableOn], ?_⟩
      rw [HRS.itoIntegral_of_nonpos P ℱ W Ψ le_rfl, hY.init]
      simp
  · -- vanishing of `Ψ`
    intro s ω hs
    by_cases hA : ω ∈ A
    · rcases hs with hs | hs
      · have h0 : Ψ0 s ω = 0 := by
          funext k
          simp only [hΨ0def]
          unfold HRS.itoIntegrand
          simp [hs]
        show Set.indicator _ (Ψ0 s) ω = 0
        simp [Set.indicator, h0]
      · have : ¬ ((s : WithTop ℝ) ≤ ρA ω) := by rw [hρA_in ω hA]; exact not_le.2 hs
        simp [hΨdef, HRS.stopIntegrand, this]
    · by_cases hs0 : s ∈ Icc 0 T
      · have : ¬ ((s : WithTop ℝ) ≤ ρA ω) := by
          rw [hρA_out ω hA, WithTop.coe_le_coe]; linarith [hs0.1]
        simp [hΨdef, HRS.stopIntegrand, this]
      · have h0 : Ψ0 s ω = 0 := by
          funext k
          simp only [hΨ0def]
          unfold HRS.itoIntegrand
          simp [hs0]
        show Set.indicator _ (Ψ0 s) ω = 0
        simp [Set.indicator, h0]
  · -- `M` is stopped at `ρ`
    filter_upwards [hS, hLeq] with ω h1 h2 c t hc hct
    rw [← h2 t, ← h2 c, h1 t, h1 c]
    by_cases hA : ω ∈ A
    · rw [HRS.stoppedProcess_apply_coe ((hρA_in ω hA).trans hc),
        HRS.stoppedProcess_apply_coe ((hρA_in ω hA).trans hc), min_self, min_eq_right hct]
    · rw [HRS.stoppedProcess_apply_coe (hρA_out ω hA), HRS.stoppedProcess_apply_coe (hρA_out ω hA),
        HRS.localItoIntegral_of_nonpos P ℱ W _ (by simp),
        HRS.localItoIntegral_of_nonpos P ℱ W _ (by simp)]
  · -- quadratic-variation density
    filter_upwards [hXZ, hYZ, hXK] with ω h2 h3 hk s hs hsτ hsρ
    have hYXs : Y s ω = X s ω := by rw [h2 s hs.1, h3 s hs.1 hsτ hsρ]
    have hnn : 0 ≤ 2 * ν * ((N : ℝ) ^ 2)⁻¹ * ∑ i, ‖(Y s ω).2 i‖ ^ 2 := by positivity
    by_cases hA : ω ∈ A
    · have hsρA : (s : WithTop ℝ) ≤ ρA ω := by rw [hρA_in ω hA]; exact hsρ
      have hXK' : X s ω ∈ K := hk s hs hsρA
      have hval : ∀ k, Ψ s ω k = fderiv ℝ (pairEnergy G N) (X s ω) (noiseVec N ν k) := by
        intro k
        simp [hΨdef, hΨ0def, HRS.stopIntegrand, HRS.itoIntegrand, hs, hsρA, hXK']
      have heq : ∑ k, Ψ s ω k ^ 2 = 2 * ν * ((N : ℝ) ^ 2)⁻¹ * ∑ i, ‖(Y s ω).2 i‖ ^ 2 := by
        simp only [hval, hYXs]
        exact sum_sq_fderiv_pairEnergy_noise hG hν (hKU hXK')
      exact ⟨heq.le, fun _ => heq⟩
    · have hz : ∀ k, Ψ s ω k = 0 := by
        intro k
        have : ¬ ((s : WithTop ℝ) ≤ ρA ω) := by
          rw [hρA_out ω hA, WithTop.coe_le_coe]; linarith [hs.1]
        simp [hΨdef, HRS.stopIntegrand, this]
      simp only [hz]
      refine ⟨by simpa using hnn, fun h => absurd h hA⟩

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

/-- **`eq:energy` for `eq:aux`** (`G = g_L`, `Fᵢ = E(s,Xᵢ) + cᵢ`), wired to any strong
collision-free solution. -/
theorem energy_identity_aux (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E) {ν : ℝ} (hν : 0 ≤ ν)
    {T : ℝ} (hT : 0 ≤ T) {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀)
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) (M R : ℝ) :
    ∃ (Ψ : ℝ → Ω → Fin N × Fin 3 → ℝ) (σ : Ω → WithTop ℝ),
      HRS.IsProgressiveL2 P ℱ Ψ ∧ IsStoppingTime ℱ σ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω →
        ((t : WithTop ℝ) ≤ σ ω ↔ (t : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO (potentialLocal ψ a) N M R) 0 ω)) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω →
        (t : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO (potentialLocal ψ a) N M R) 0 ω →
        IntegrableOn (fun s => 3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪(Y s ω).2 i, (E s ((Y s ω).1 i) + clipTerm ψ ξ a b E N s (Y s ω).1 i)⟫) (Icc 0 t) ∧
        pairEnergy (potentialLocal ψ a) N (Y t ω) = pairEnergy (potentialLocal ψ a) N (Y₀ ω) +
          (∫ s in Icc 0 t, (3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪(Y s ω).2 i, (E s ((Y s ω).1 i) + clipTerm ψ ξ a b E N s (Y s ω).1 i)⟫)) +
          HRS.itoIntegral P ℱ W Ψ t ω) ∧
      (∀ s ω, (s ∉ Icc 0 T ∨ σ ω < (s : WithTop ℝ)) → Ψ s ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ (c t : ℝ), σ ω = c → c ≤ t →
        HRS.itoIntegral P ℱ W Ψ t ω = HRS.itoIntegral P ℱ W Ψ c ω) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Icc 0 T, (s : WithTop ℝ) < τ ω → (s : WithTop ℝ) ≤ σ ω →
        ∑ k, Ψ s ω k ^ 2 ≤ 2 * ν * ((N : ℝ) ^ 2)⁻¹ * ∑ i, ‖(Y s ω).2 i‖ ^ 2 ∧
        (Y₀ ω ∈ energySublevelO (potentialLocal ψ a) N M R →
          ∑ k, Ψ s ω k ^ 2 = 2 * ν * ((N : ℝ) ^ 2)⁻¹ * ∑ i, ‖(Y s ω).2 i‖ ^ 2)) := by
  have hL := isLocLipschitzDrift_auxDrift hψ hξ ha hb hbpos hE N
  rw [auxDrift_eq_forceDrift] at hL hY
  exact energy_identity_wired hW hN hν (isPairPotential_local hψ ha)
    (fun x hx => hψ.potentialLocal_nonneg ha hx) (hψ.tendsto_potentialLocal_atTop ha) hL hT hY₀ hY
    hYU M R

/-- The full potential `g = |x|⁻¹` diverges at the origin. -/
theorem tendsto_coulombPotential_atTop : Tendsto coulombPotential (𝓝[≠] 0) atTop := by
  unfold coulombPotential
  refine tendsto_inv_nhdsGT_zero.comp ?_
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx => norm_pos_iff.2 hx⟩
  simpa using (continuous_norm.tendsto (0 : Space)).mono_left nhdsWithin_le_nhds

/-- **`eq:energy` for `eq:system`** (`G = g`, `Fᵢ = 0`): `dH = 3ν ds + dM`, wired to any strong
collision-free solution. -/
theorem energy_identity_system (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 ≤ ν) {T : ℝ} (hT : 0 ≤ T) {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (drift N) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) (M R : ℝ) :
    ∃ (Ψ : ℝ → Ω → Fin N × Fin 3 → ℝ) (σ : Ω → WithTop ℝ),
      HRS.IsProgressiveL2 P ℱ Ψ ∧ IsStoppingTime ℱ σ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω →
        ((t : WithTop ℝ) ≤ σ ω ↔ (t : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO coulombPotential N M R) 0 ω)) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω →
        (t : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO coulombPotential N M R) 0 ω →
        pairEnergy coulombPotential N (Y t ω) = pairEnergy coulombPotential N (Y₀ ω) +
          3 * ν * t +
          HRS.itoIntegral P ℱ W Ψ t ω) ∧
      (∀ s ω, (s ∉ Icc 0 T ∨ σ ω < (s : WithTop ℝ)) → Ψ s ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ (c t : ℝ), σ ω = c → c ≤ t →
        HRS.itoIntegral P ℱ W Ψ t ω = HRS.itoIntegral P ℱ W Ψ c ω) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Icc 0 T, (s : WithTop ℝ) < τ ω → (s : WithTop ℝ) ≤ σ ω →
        ∑ k, Ψ s ω k ^ 2 ≤ 2 * ν * ((N : ℝ) ^ 2)⁻¹ * ∑ i, ‖(Y s ω).2 i‖ ^ 2 ∧
        (Y₀ ω ∈ energySublevelO coulombPotential N M R →
          ∑ k, Ψ s ω k ^ 2 = 2 * ν * ((N : ℝ) ^ 2)⁻¹ * ∑ i, ‖(Y s ω).2 i‖ ^ 2)) := by
  have hL := isLocLipschitzDrift_drift N
  rw [drift_eq_forceDrift] at hL hY
  obtain ⟨Ψ, σ, h1, h2, h3, h4, h5, h6, h7⟩ := energy_identity_wired hW hN hν
    isPairPotential_full (fun x _ => inv_nonneg.2 (norm_nonneg x)) tendsto_coulombPotential_atTop hL hT
    hY₀ hY hYU M R
  refine ⟨Ψ, σ, h1, h2, h3, ?_, h5, h6, h7⟩
  filter_upwards [h4] with ω hω t ht htτ htρ
  obtain ⟨-, he⟩ := hω t ht htτ htρ
  rw [he]
  simp [Real.volume_real_Icc_of_le ht.1]
  ring

end TerminalFieldCoulomb.Hierarchy
