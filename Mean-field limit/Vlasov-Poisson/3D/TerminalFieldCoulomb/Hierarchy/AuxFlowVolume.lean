import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaAux
import TerminalFieldCoulomb.Glassey.Classical.Liouville

/-!
# Volume preservation of the smooth auxiliary flow after subtracting the noise (supporting estimate
`hier_smooth_regularity`, partial; manuscript the corresponding source passage)

Source (the corresponding source passage). "After subtracting the Brownian velocity increments, the smooth auxiliary flow
preserves phase volume." (the corresponding source passage) "The density given the noise history is the transported
initial density. It and its phase derivatives are bounded and supported in the boxes
`|vᵢ − √(2ν) Wᵢ(s)| ≤ C`, `|xᵢ − √(2ν) ∫₀ˢ Wᵢ| ≤ C` by integration of the bounded regularized
acceleration."

Formal content, for any `N`-particle phase drift of the form `b(t, y) = (y.2, F(t, y.1))` (the
form of `eq:aux`, of its ζ/j-regularization `zetaAuxDrift`, and of `eq:system`) with additive
velocity noise `noiseVec N ν` and a fixed continuous noise path:
* `noiseShiftField F w t u = (u.2 + w t, F(t, u.1))`: the random ODE for `u = y − noise`;
  `isC1Field_noiseShiftField` (for a `C¹` force with jointly continuous derivative, Lipschitz in
  space locally uniformly in time) and `trace_noiseShiftDeriv` (its derivative is trace free);
* `measurePreserving_noiseShift_flow`: its flow preserves Lebesgue measure on `(ℝ³ × ℝ³)^N`
  (Liouville, reviewed `IsC1Field.measurePreserving_flow`);
* `pathSolution_eq_flow_add_noise`: every pathwise solution of the SDE is, before its lifetime,
  the flow of `noiseShiftField` (from the same initial point) plus the noise; hence
  `measurePreserving_pathSolution`: for fixed noise and `t ≥ 0`, the map initial point ↦ global
  path solution at time `t` preserves phase volume (so the density given the noise history is
  the transported initial density);
* `norm_vel_sub_noise_le`: the box bound `|V(t) − V(0) − noise(t)| ≤ C_F t` when `|F| ≤ C_F`.

Not covered here (open in this node): the `C¹` and boundedness verification of the ζ/j-regularized
force `zetaAuxForce` with derivative, second-order variational bounds, polynomial-weight
integrability of densities/fluxes, the forward equation and the time-integrated `L^q` identity.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {N : ℕ}

/-- The noise-shifted phase field `u ↦ (u.2 + w t, F(t, u.1))`. -/
def noiseShiftField (F : ℝ → Cfg N → Cfg N) (w : ℝ → Cfg N) : ℝ → PS N → PS N :=
  fun t u => (u.2 + w t, F t u.1)

/-- Its derivative `(h₁, h₂) ↦ (h₂, DF(t, u.1) h₁)`. -/
noncomputable def noiseShiftDeriv (DF : ℝ → Cfg N → Cfg N →L[ℝ] Cfg N) :
    ℝ → PS N → PS N →L[ℝ] PS N :=
  fun t u => (ContinuousLinearMap.snd ℝ (Cfg N) (Cfg N)).prod
    ((DF t u.1).comp (ContinuousLinearMap.fst ℝ (Cfg N) (Cfg N)))

theorem trace_noiseShiftDeriv (DF : ℝ → Cfg N → Cfg N →L[ℝ] Cfg N) (t : ℝ) (u : PS N) :
    LinearMap.trace ℝ (PS N) (noiseShiftDeriv DF t u : PS N →ₗ[ℝ] PS N) = 0 := by
  set A : Cfg N →ₗ[ℝ] Cfg N := (DF t u.1 : Cfg N →ₗ[ℝ] Cfg N)
  have e : (noiseShiftDeriv DF t u : PS N →ₗ[ℝ] PS N) =
      LinearMap.inl ℝ (Cfg N) (Cfg N) ∘ₗ LinearMap.snd ℝ (Cfg N) (Cfg N) +
        LinearMap.inr ℝ (Cfg N) (Cfg N) ∘ₗ (A ∘ₗ LinearMap.fst ℝ (Cfg N) (Cfg N)) := by
    apply LinearMap.ext; intro h
    simp [noiseShiftDeriv, A]
  rw [e, map_add, LinearMap.trace_comp_comm' (LinearMap.snd ℝ (Cfg N) (Cfg N)),
    LinearMap.trace_comp_comm' (A ∘ₗ LinearMap.fst ℝ (Cfg N) (Cfg N))]
  have h1 : LinearMap.snd ℝ (Cfg N) (Cfg N) ∘ₗ LinearMap.inl ℝ (Cfg N) (Cfg N) = 0 := by
    apply LinearMap.ext; intro h; simp
  have h2 : (A ∘ₗ LinearMap.fst ℝ (Cfg N) (Cfg N)) ∘ₗ LinearMap.inr ℝ (Cfg N) (Cfg N) = 0 := by
    apply LinearMap.ext; intro h; simp
  rw [h1, h2]; simp

variable {F : ℝ → Cfg N → Cfg N} {DF : ℝ → Cfg N → Cfg N →L[ℝ] Cfg N} {w : ℝ → Cfg N}

theorem isC1Field_noiseShiftField (hFc : Continuous (uncurry F))
    (hFlip : ∀ T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzWith K (F t))
    (hFd : ∀ t x, HasFDerivAt (F t) (DF t x) x) (hDFc : Continuous (uncurry DF))
    (hw : Continuous w) : IsC1Field (noiseShiftField F w) (noiseShiftDeriv DF) := by
  refine ⟨⟨?_, fun T => ?_⟩, fun t u => ?_, ?_⟩
  · exact ((continuous_snd.comp continuous_snd).add (hw.comp continuous_fst)).prodMk
      (hFc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  · obtain ⟨K, hK⟩ := hFlip T
    refine ⟨max 1 K, fun t ht => LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_le ?_ ?_
    · show dist (u.2 + w t) (v.2 + w t) ≤ _
      rw [dist_add_right]
      calc dist u.2 v.2 ≤ max (dist u.1 v.1) (dist u.2 v.2) := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_left (le_max_of_le_left dist_nonneg)
            (by exact_mod_cast le_max_left _ _)
    · show dist (F t u.1) (F t v.1) ≤ _
      calc dist (F t u.1) (F t v.1) ≤ K * dist u.1 v.1 := (hK t ht).dist_le_mul _ _
        _ ≤ _ := by
          gcongr
          · exact_mod_cast le_max_right _ _
          · exact le_max_left _ _
  · exact (hasFDerivAt_snd.add_const _).prodMk ((hFd t u.1).comp u hasFDerivAt_fst)
  · exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk
      ((hDFc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).clm_comp
        continuous_const))

/-- **Liouville for the noise-shifted auxiliary flow** (the corresponding source passage). -/
theorem measurePreserving_noiseShift_flow (hC : IsC1Field (noiseShiftField F w) (noiseShiftDeriv DF))
    (t₀ t : ℝ) : MeasurePreserving (fun u => hC.lip.flow t₀ u t) volume volume :=
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure (Cfg N)) (volume : Measure (Cfg N))
  hC.measurePreserving_flow (trace_noiseShiftDeriv DF) (volume : Measure (PS N)) t₀ t

/-- The velocity part of the additive noise `∑ₖ wₖ(t) σₖ`, `σ = noiseVec N ν`. -/
noncomputable def noiseVel (ν : ℝ) (W : ℝ≥0 → Fin N × Fin 3 → ℝ) (t : ℝ) : Cfg N :=
  (HRS.addNoise (noiseVec N ν) W t).2

theorem addNoise_fst (ν : ℝ) (W : ℝ≥0 → Fin N × Fin 3 → ℝ) (t : ℝ) :
    (HRS.addNoise (noiseVec N ν) W t).1 = 0 := by
  simp [HRS.addNoise, noiseVec, Prod.fst_sum]

theorem addNoise_eq (ν : ℝ) (W : ℝ≥0 → Fin N × Fin 3 → ℝ) (t : ℝ) :
    HRS.addNoise (noiseVec N ν) W t = (0, noiseVel ν W t) :=
  Prod.ext (addNoise_fst ν W t) rfl

theorem continuous_noiseVel (ν : ℝ) {W : ℝ≥0 → Fin N × Fin 3 → ℝ} (hW : Continuous W) :
    Continuous (noiseVel ν W) :=
  continuous_snd.comp (HRS.continuous_addNoise _ hW)

/-- **Path solutions are the noise-shifted flow plus the noise**, before their lifetime. -/
theorem pathSolution_eq_flow_add_noise (hFc : Continuous (uncurry F)) {ν : ℝ}
    {W : ℝ≥0 → Fin N × Fin 3 → ℝ} (hW : Continuous W)
    (hC : IsC1Field (noiseShiftField F (noiseVel ν W)) (noiseShiftDeriv DF)) {y₀ : PS N}
    {τ : WithTop ℝ} {y : ℝ → PS N}
    (hy : HRS.IsPathSolution (fun t y => (y.2, F t y.1)) (noiseVec N ν) W y₀ τ y) {t : ℝ}
    (ht : 0 ≤ t) (htτ : (t : WithTop ℝ) < τ) :
    y t = hC.lip.flow 0 y₀ t + HRS.addNoise (noiseVec N ν) W t := by
  obtain ⟨hyc, -, -⟩ := hy.2 t ht htτ
  set n := HRS.addNoise (noiseVec N ν) W with hn
  have hnc : Continuous n := HRS.continuous_addNoise _ hW
  set u : ℝ → PS N := fun s => y s - n s with hu
  set g : ℝ → PS N := fun s => ((y s).2, F s (y s).1) with hg
  have hgc : ContinuousOn g (Icc 0 t) :=
    (continuous_snd.comp_continuousOn hyc).prodMk
      (hFc.comp_continuousOn (continuousOn_id.prodMk (continuous_fst.comp_continuousOn hyc)))
  set G : ℝ → PS N := fun s => g (projIcc 0 t ht s) with hGdef
  have hGc : Continuous G :=
    hgc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s =>
      (projIcc 0 t ht s).2
  have hGg : ∀ s ∈ Icc 0 t, G s = g s := fun s hs => by simp only [hGdef, projIcc_of_mem ht hs]
  -- `u s = y₀ + ∫₀ˢ G`
  have hint : ∀ s ∈ Icc 0 t, u s = y₀ + ∫ r in (0 : ℝ)..s, G r := by
    intro s hs
    have hsτ : (s : WithTop ℝ) < τ := lt_of_le_of_lt (WithTop.coe_le_coe.2 hs.2) htτ
    obtain ⟨-, -, he⟩ := hy.2 s hs.1 hsτ
    rw [hu]; dsimp only
    rw [he, intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Icc (fun r hr => hGg r ⟨hr.1, hr.2.trans hs.2⟩)]
    simp only [hn, HRS.addNoise, add_sub_cancel_right]
    rfl
  -- `g = noiseShiftField ∘ u`
  have hgu : ∀ s, g s = noiseShiftField F (noiseVel ν W) s (u s) := fun s => by
    simp only [hg, noiseShiftField, hu, hn, addNoise_eq, Prod.fst_sub, Prod.snd_sub, sub_zero,
      sub_add_cancel]
  have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (noiseShiftField F (noiseVel ν W) s (u s))
      (Icc 0 t) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun s => y₀ + ∫ r in (0 : ℝ)..s, G r) (G s) (Icc 0 t) s :=
      ((intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 s)
        (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt).const_add y₀).hasDerivWithinAt
    rw [hGg s hs, hgu] at h1
    exact h1.congr (fun r hr => hint r hr) (hint s hs)
  have h0 : u 0 = y₀ := by
    rw [hint 0 ⟨le_rfl, ht⟩, intervalIntegral.integral_same, add_zero]
  have := hC.lip.eq_flow_of_Icc (left_mem_Icc.2 ht) hd h0 t (right_mem_Icc.2 ht)
  rw [← this, hu]; dsimp only; rw [sub_add_cancel]

/-- **Phase-volume preservation of the auxiliary path map** (the corresponding source passage, the corresponding source passage): for fixed noise and
`t ≥ 0`, if `Y(y₀)` is a global path solution for every initial point, then
`y₀ ↦ Y(y₀)(t)` preserves Lebesgue measure on `(ℝ³ × ℝ³)^N`. -/
theorem measurePreserving_pathSolution (hFc : Continuous (uncurry F)) {ν : ℝ}
    {W : ℝ≥0 → Fin N × Fin 3 → ℝ} (hW : Continuous W)
    (hC : IsC1Field (noiseShiftField F (noiseVel ν W)) (noiseShiftDeriv DF))
    {Y : PS N → ℝ → PS N}
    (hY : ∀ y₀, HRS.IsPathSolution (fun t y => (y.2, F t y.1)) (noiseVec N ν) W y₀ ⊤ (Y y₀))
    {t : ℝ} (ht : 0 ≤ t) : MeasurePreserving (fun y₀ => Y y₀ t) volume volume := by
  have e : (fun y₀ => Y y₀ t) =
      (fun u => u + HRS.addNoise (noiseVec N ν) W t) ∘ fun y₀ => hC.lip.flow 0 y₀ t := by
    funext y₀
    exact pathSolution_eq_flow_add_noise hFc hW hC (hY y₀) ht (WithTop.coe_lt_top t)
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure (Cfg N)) (volume : Measure (Cfg N))
  rw [e]
  exact (measurePreserving_add_right volume _).comp (measurePreserving_noiseShift_flow hC 0 t)

/-- **Velocity box** (the corresponding source passage): with `|F| ≤ C_F` on `[0, t]`,
`|V(t) − V(0) − noise_v(t)| ≤ C_F t`. -/
theorem norm_vel_sub_noise_le {ν : ℝ}
    {W : ℝ≥0 → Fin N × Fin 3 → ℝ} {y₀ : PS N} {τ : WithTop ℝ} {y : ℝ → PS N}
    (hy : HRS.IsPathSolution (fun t y => (y.2, F t y.1)) (noiseVec N ν) W y₀ τ y) {t CF : ℝ}
    (ht : 0 ≤ t) (htτ : (t : WithTop ℝ) < τ) (hF : ∀ s ∈ Icc 0 t, ∀ x, ‖F s x‖ ≤ CF) :
    ‖(y t).2 - y₀.2 - noiseVel ν W t‖ ≤ CF * t := by
  obtain ⟨-, hi, he⟩ := hy.2 t ht htτ
  have e : (y t).2 - y₀.2 - noiseVel ν W t = ∫ s in Icc 0 t, F s (y s).1 := by
    have h2 := congrArg Prod.snd he
    rw [show (∑ k, W (Real.toNNReal t) k • noiseVec N ν k) =
      HRS.addNoise (noiseVec N ν) W t from rfl, addNoise_eq] at h2
    simp only [Prod.snd_add] at h2
    have hs : (∫ s in Icc 0 t, ((y s).2, F s (y s).1)).2 = ∫ s in Icc 0 t, F s (y s).1 :=
      ((ContinuousLinearMap.snd ℝ (Cfg N) (Cfg N)).integral_comp_comm hi).symm
    rw [h2, hs]
    abel
  rw [e]
  calc ‖∫ s in Icc 0 t, F s (y s).1‖ ≤ CF * volume.real (Icc 0 t) :=
        norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun s hs => hF s hs (y s).1
    _ = CF * t := by rw [Real.volume_real_Icc_of_le ht, sub_zero]

/-- The ζ/j-regularized auxiliary drift has the form `(y.2, F(t, y.1))` treated above. -/
theorem zetaAuxDrift_eq_force (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (N : ℕ) :
    zetaAuxDrift ψ ξ ζ a b E N =
      fun t y => (y.2, (fun s x i => zetaAuxForce ψ ξ ζ a b E N s x i) t y.1) := rfl

end TerminalFieldCoulomb.Hierarchy
