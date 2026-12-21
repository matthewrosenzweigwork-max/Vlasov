module

public import KineticRiesz.Impl.LaneE.X5cUnifLe

/-!
# th:main approximation chain, X5c.3 below Coulomb: a common inverse modulus

Source l.9386-9393 ("the inverse maps have a common modulus of continuity, by the Osgood argument run
backwards in time"). Here for an integral-form characteristic flow with a bounded field which has the
log-Lipschitz modulus `‖F u x - F u x'‖ ≤ C ω(D)` (`‖x - x'‖ ≤ D ≤ 1/6`, `ω = LaneA.omegaLog`).

* `inv_mod`: for every `ε > 0` there is `a > 0`, depending only on `C, T, ε`, such that
  `‖Φ_t y - Φ_t y'‖ ≤ a` forces `‖y - y'‖ ≤ ε` for every such flow and every `t ∈ [0,T]`.
  Proof: `D(τ) = ‖Φ_{t-τ} y - Φ_{t-τ} y'‖` satisfies the Osgood inequality of `osgood_small_unif`
  with constant `1 + C` on `[0,t]`.
* `field_mod_sol`: the field of a characteristic solution with density bound `R` and mass `≤ M` has
  this modulus with `C = gapConst d s R M` (Lane A's `field_gap`, below Coulomb).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.Impl.LaneE.X5d

variable {d : ℕ}

/-- Pointwise bound of the phase vector field difference by the log-Lipschitz modulus. -/
theorem phase_field_sub_le {C : ℝ} (hC : 0 ≤ C) {G : Pos d → Pos d}
    (hmod : ∀ x x' : Pos d, ∀ D : ℝ, 0 < D → D ≤ 1 / 6 → ‖x - x'‖ ≤ D → ‖G x - G x'‖ ≤ C * LaneA.omegaLog D)
    {p p' : Phase d} (hp : ‖p - p'‖ ≤ 1 / 6) :
    ‖((p.2, G p.1) : Phase d) - (p'.2, G p'.1)‖ ≤ (1 + C) * LaneA.omegaLog ‖p - p'‖ := by
  have h0 : 0 ≤ ‖p - p'‖ := norm_nonneg _
  have h1 : ‖p - p'‖ ≤ 1 := hp.trans (by norm_num)
  have hω := LaneA.omegaLog_nonneg h0 h1
  rcases h0.lt_or_eq with hpos | hzero
  · rw [Prod.mk_sub_mk]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · calc ‖p.2 - p'.2‖ ≤ ‖p - p'‖ := norm_snd_le (p - p')
        _ ≤ LaneA.omegaLog ‖p - p'‖ := LaneA.self_le_omegaLog h0 h1
        _ ≤ (1 + C) * LaneA.omegaLog ‖p - p'‖ := by nlinarith
    · calc ‖G p.1 - G p'.1‖ ≤ C * LaneA.omegaLog ‖p - p'‖ :=
          hmod _ _ _ hpos hp (norm_fst_le (p - p'))
        _ ≤ (1 + C) * LaneA.omegaLog ‖p - p'‖ := by nlinarith
  · have hpp : p = p' := sub_eq_zero.1 (norm_eq_zero.1 hzero.symm)
    have h00 : ((p.2, G p.1) : Phase d) - (p'.2, G p'.1) = 0 := by rw [hpp, sub_self]
    rw [h00, norm_zero]
    exact mul_nonneg (by linarith) hω

/-- X5c.3b common inverse modulus: backward Osgood for a log-Lipschitz bounded field. -/
theorem inv_mod {C T ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ (F : ℝ → Pos d → Pos d) (Φ : ℝ → Phase d → Phase d) (B : ℝ≥0),
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T,
        IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t) →
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1)) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B) →
      (∀ u ∈ Icc (0 : ℝ) T, ∀ x x' : Pos d, ∀ D : ℝ, 0 < D → D ≤ 1 / 6 → ‖x - x'‖ ≤ D →
        ‖F u x - F u x'‖ ≤ C * LaneA.omegaLog D) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ y y' : Phase d, ‖Φ t y - Φ t y'‖ ≤ a → ‖y - y'‖ ≤ ε := by
  have hC1 : 0 ≤ 1 + C := by linarith
  obtain ⟨a₀, ha₀, hosg⟩ := osgood_small_unif (C := 1 + C) (T := T) hC1 hε
  refine ⟨a₀, ha₀, fun F Φ B hint heq hB hmod t ht y y' hyy => ?_⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  set D : ℝ → ℝ := fun τ => ‖Φ (t - τ) y - Φ (t - τ) y'‖ with hDdef
  have hmaps : ∀ τ ∈ Icc (0 : ℝ) t, t - τ ∈ Icc (0 : ℝ) T := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1, ht.2]⟩
  have hDc : ContinuousOn D (Icc 0 t) := by
    have hsub : ContinuousOn (fun τ : ℝ => t - τ) (Icc 0 t) :=
      (continuous_const.sub continuous_id).continuousOn
    have h1 := (KineticRiesz.Impl.IntFlow.continuousOn_flow hint heq hB y).comp hsub hmaps
    have h2 := (KineticRiesz.Impl.IntFlow.continuousOn_flow hint heq hB y').comp hsub hmaps
    exact (h1.sub h2).norm
  have hD0 : D 0 ≤ a₀ := by simp only [hDdef, sub_zero]; exact hyy
  have hineq : ∀ τ ∈ Icc 0 t, (∀ u ∈ Icc 0 τ, D u ≤ 1 / 6) →
      D τ ≤ a₀ + ∫ u in (0 : ℝ)..τ, (1 + C) * LaneA.omegaLog (D u) := by
    intro τ hτ hsmall
    set s' := t - τ with hs'
    have hs'0 : 0 ≤ s' := by linarith [hτ.2]
    have hs't : s' ≤ t := by linarith [hτ.1]
    have e1 := KineticRiesz.Impl.IntFlow.flow_sub hint heq y hs'0 hs't ht.2
    have e2 := KineticRiesz.Impl.IntFlow.flow_sub hint heq y' hs'0 hs't ht.2
    have i1 := KineticRiesz.Impl.IntFlow.int_of hint heq y hs'0 hs't ht.2
    have i2 := KineticRiesz.Impl.IntFlow.int_of hint heq y' hs'0 hs't ht.2
    have e3 : Φ s' y - Φ s' y' = (Φ t y - Φ t y') -
        ∫ u in s'..t, (((Φ u y).2, F u (Φ u y).1) - ((Φ u y').2, F u (Φ u y').1) : Phase d) := by
      rw [intervalIntegral.integral_sub i1 i2, ← e1, ← e2]; abel
    -- the bound function and its integral
    set g : ℝ → ℝ := fun u => (1 + C) * LaneA.omegaLog (D u) with hg
    have hgc : ContinuousOn g (Icc 0 t) :=
      continuousOn_const.mul (LaneA.continuous_omegaLog.comp_continuousOn hDc)
    have hgi : IntervalIntegrable (fun u => g (t - u)) volume s' t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs't]
      exact hgc.comp (continuous_const.sub continuous_id).continuousOn fun u hu =>
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hcv : ∫ u in s'..t, g (t - u) = ∫ u in (0 : ℝ)..τ, g u := by
      rw [intervalIntegral.integral_comp_sub_left (fun u => g u) t, sub_self, hs', sub_sub_cancel]
    have hpt : ∀ᵐ u ∂volume, u ∈ Ioc s' t →
        ‖(((Φ u y).2, F u (Φ u y).1) - ((Φ u y').2, F u (Φ u y').1) : Phase d)‖ ≤ g (t - u) := by
      refine ae_of_all _ fun u hu => ?_
      have huT : u ∈ Icc (0 : ℝ) T := ⟨hs'0.trans hu.1.le, hu.2.trans ht.2⟩
      have hDu : D (t - u) = ‖Φ u y - Φ u y'‖ := by simp only [hDdef, sub_sub_cancel]
      have hsm : ‖Φ u y - Φ u y'‖ ≤ 1 / 6 := by
        rw [← hDu]; exact hsmall _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [hg]; dsimp only; rw [hDu]
      exact phase_field_sub_le hC (hmod u huT) hsm
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le hs't hpt hgi
    calc D τ = ‖Φ s' y - Φ s' y'‖ := rfl
      _ ≤ ‖Φ t y - Φ t y'‖ + ‖∫ u in s'..t,
            (((Φ u y).2, F u (Φ u y).1) - ((Φ u y').2, F u (Φ u y').1) : Phase d)‖ := by
          rw [e3]; exact norm_sub_le _ _
      _ ≤ a₀ + ∫ u in (0 : ℝ)..τ, g u := by rw [← hcv]; linarith
  have hfin := hosg t ht.2 a₀ le_rfl D hDc (fun u _ => norm_nonneg _) hD0 hineq t ⟨ht.1, le_rfl⟩
  simp only [hDdef, sub_self] at hfin
  rwa [KineticRiesz.Impl.IntFlow.flow_zero hint heq y hT,
    KineticRiesz.Impl.IntFlow.flow_zero hint heq y' hT] at hfin

/-- The log-Lipschitz modulus of the field of a characteristic solution, below Coulomb. -/
theorem field_mod_sol (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) {T : ℝ}
    {R M : ℝ≥0} {f : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (h : IsRieszCharSol s f T Φ)
    (hM : (volume.withDensity fun z => ENNReal.ofReal (f z)) univ ≤ M)
    (hρ : ∀ t ∈ Icc (0 : ℝ) T, (pushDensity f Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) :
    ∀ u ∈ Icc (0 : ℝ) T, ∀ x x' : Pos d, ∀ D : ℝ, 0 < D → D ≤ 1 / 6 → ‖x - x'‖ ≤ D →
      ‖rieszField s ((pushDensity f Φ u).map Prod.fst) x -
        rieszField s ((pushDensity f Φ u).map Prod.fst) x'‖ ≤
          LaneA.gapConst d s R M * LaneA.omegaLog D := by
  intro u hu x x' D hD0 hD1 hxx
  have hc := LaneA.rieszCharSol_continuous_slice h hu
  have hMu : pushDensity f Φ u univ ≤ M := by
    unfold pushDensity
    rw [Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ]
    exact hM
  have := LaneA.field_gap hd hs0 hsd hMu measurable_fst measurable_fst (hρ u hu) (hρ u hu)
    (h.force_integrable u hu x) (h.force_integrable u hu x') hD0 hD1 hxx
    (fun w => by rw [sub_self, norm_zero]; exact hD0.le)
  exact this

end KineticRiesz.Impl.LaneE.X5c
