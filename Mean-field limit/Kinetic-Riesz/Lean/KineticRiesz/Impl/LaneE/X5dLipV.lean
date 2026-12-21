module

public import KineticRiesz.Impl.DensityGap

/-!
# th:main approximation chain, X5d.6: eq:lipV (source l.9278-9284)

"Up to `B(t) ≤ M`, the flow and its inverse are `e^{t+M}`-Lipschitz. The argument of eq:densityP gives
`‖∇ρ_{F_t}‖_∞ ≤ C e^{t+M}(1+M)^d ∑_ν Lip_{D_ν} F_0`."

For an integral-form flow `Φ` of a field `F` that is `L`-Lipschitz and `B`-bounded on `[0, T]`, any right
inverse `Ψ` of `Φ t`, and a representative `g` with both slab sums of eq:slabs finite, the spatial density
`ρ x = ∫ g (Ψ (x, v)) dv` satisfies `|ρ x - ρ x'| ≤ lipVConst g L B T · ‖x - x'‖` for `‖x - x'‖ ≤ 1`.
The constant is `e^{max(1,L) T} · ∑_ν Lip_{D_ν} g · |B(0, √(∑_i (BT + e^{max(1,L)T} + 1)²))|`; it depends
only on `g, L, B, T`. The proof is Lane B's `density_gap` argument with the two points `(x, v)`, `(x', v)`
in place of the two flows.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open KineticRiesz.Impl.IntFlow

variable {d : ℕ}

/-- The constant of eq:lipV. -/
noncomputable def lipVConst (g : Phase d → ℝ) (L B : ℝ≥0) (T : ℝ) : ℝ :=
  Real.exp ((max 1 L : ℝ≥0) * T) * ((∑' ν, slabLip g ν).toReal *
    (volume (Metric.closedBall (0 : Pos d)
      (Real.sqrt (∑ _i : Fin d, (B * T + Real.exp ((max 1 L : ℝ≥0) * T) + 1) ^ 2)))).toReal)

theorem lipVConst_nonneg (g : Phase d → ℝ) (L B : ℝ≥0) (T : ℝ) : 0 ≤ lipVConst g L B T := by
  unfold lipVConst; positivity

section Flow

variable {T : ℝ} {F : ℝ → Pos d → Pos d} {Φ : ℝ → Phase d → Phase d} {L B : ℝ≥0}

/-- Velocity slices of `g ∘ Ψ` are integrable (Lane B's `integrable_slice`, restated with the explicit
first slab sum of eq:slabs). -/
theorem integrable_slice_of_sup {g f₀ : Phase d → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hL : ∀ ν, slabLip g ν ≠ ⊤)
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {Ψ : Phase d → Phase d}
    (hΨ : Function.RightInverse Ψ (Φ t)) (x : Pos d) :
    Integrable (fun v => g (Ψ (x, v))) := by
  have hc := continuous_of_slabLip hL
  have hΨc := inv_continuous hLip hB hint heq ht hΨ
  have hm : Continuous (fun v : Pos d => g (Ψ (x, v))) :=
    hc.comp (hΨc.comp (continuous_const.prodMk continuous_id))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  set c : (Fin d → ℤ) → ℝ≥0∞ := fun ν => ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z) with hcdef
  have hp : ∀ v, ‖g (Ψ (x, v))‖ₑ ≤
      ∑' ν, (velBox (B * T + 1) ν).indicator (fun _ => c ν) v := fun v => by
    have hz := mem_slab_round (Ψ (x, v))
    have hv : v ∈ velBox (B * T + 1) (roundIdx (Ψ (x, v))) := by
      refine mem_velBox_round ?_
      have := inv_vel hB hint heq ht hΨ (x, v)
      simp only at this
      linarith
    rw [Real.enorm_eq_ofReal (nonneg_of_continuous hc hf₀ hgf _)]
    calc ENNReal.ofReal (g (Ψ (x, v))) ≤ c (roundIdx (Ψ (x, v))) :=
          le_iSup₂ (f := fun z (_ : z ∈ velocitySlab (roundIdx (Ψ (x, v)))) =>
            ENNReal.ofReal (g z)) _ hz
      _ = (velBox (B * T + 1) (roundIdx (Ψ (x, v)))).indicator
            (fun _ => c (roundIdx (Ψ (x, v)))) v :=
          (indicator_of_mem hv (fun _ => c (roundIdx (Ψ (x, v))))).symm
      _ ≤ _ := ENNReal.le_tsum
            (f := fun ν => (velBox (B * T + 1) ν).indicator (fun _ => c ν) v) _
  exact (lintegral_mono hp).trans_lt ((lintegral_velBox_tsum _ _).trans_lt
    (ENNReal.mul_lt_top hsup measure_closedBall_lt_top))

/-- X5d.6, eq:lipV (l.9278-9284): the spatial density of `g` transported by the flow is Lipschitz at
unit scale, with a constant depending only on `g, L, B, T`. -/
theorem abs_slice_sub_le_lipV {g f₀ : Phase d → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {Ψ : Phase d → Phase d}
    (hΨ : Function.RightInverse Ψ (Φ t)) {x x' : Pos d} (hxx : ‖x - x'‖ ≤ 1) :
    |(∫ v, g (Ψ (x, v))) - ∫ v, g (Ψ (x', v))| ≤ lipVConst g L B T * ‖x - x'‖ := by
  have hΛ : (∑' ν, slabLip g ν) ≠ ⊤ := hlipg.ne
  have hL : ∀ ν, slabLip g ν ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hΛ
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp ((max 1 L : ℝ≥0) * T) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = volume (Metric.closedBall (0 : Pos d)
      (Real.sqrt (∑ _i : Fin d, (B * T + E + 1) ^ 2))) := ⟨_, rfl⟩
  have hconst : lipVConst g L B T = E * ((∑' ν, slabLip g ν).toReal * V.toReal) := by
    rw [lipVConst, hV, hE]
  rw [hconst]
  have ha := integrable_slice_of_sup hf₀ hgf hsup hL hLip hB hint heq ht hΨ x
  have hb := integrable_slice_of_sup hf₀ hgf hsup hL hLip hB hint heq ht hΨ x'
  set D := ‖x - x'‖ with hDdef
  have hD0 : 0 ≤ D := norm_nonneg _
  have hE0 : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  have hEt : Real.exp ((max 1 L : ℝ≥0) * t) ≤ E := by
    rw [hE]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg _))
  have hp : ∀ v, ENNReal.ofReal ‖g (Ψ (x, v)) - g (Ψ (x', v))‖ ≤ ENNReal.ofReal (E * D) *
      ∑' ν, (velBox (B * T + E + 1) ν).indicator (fun _ => slabLip g ν) v := fun v => by
    have hZZ : ‖Ψ (x', v) - Ψ (x, v)‖ ≤ E * D := by
      have h := dist_le_rev hint heq hLip hB (Ψ (x, v)) (Ψ (x', v)) ht
      have h2 : dist (Φ t (Ψ (x, v))) (Φ t (Ψ (x', v))) ≤ D := by
        rw [hΨ (x, v), hΨ (x', v), Prod.dist_eq, dist_self, dist_eq_norm]
        exact max_le le_rfl hD0
      rw [norm_sub_rev, ← dist_eq_norm]
      calc dist (Ψ (x, v)) (Ψ (x', v)) ≤ D * Real.exp ((max 1 L : ℝ≥0) * t) :=
            h.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
        _ ≤ D * E := mul_le_mul_of_nonneg_left hEt hD0
        _ = E * D := mul_comm _ _
    have hZv : ‖(Ψ (x, v)).2 - v‖ ≤ B * T := inv_vel hB hint heq ht hΨ (x, v)
    have hseg := abs_sub_le_segment hL hΛ (E := E) (R := B * T)
      (hZZ.trans (by nlinarith)) hZv
    have hGt : (∑' ν, (velBox (B * T + E + 1) ν).indicator (fun _ => slabLip g ν) v) ≠ ⊤ :=
      ne_top_of_le_ne_top hΛ (ENNReal.tsum_le_tsum fun ν =>
        Set.indicator_le_self' (fun _ _ => zero_le) v)
    rw [Real.norm_eq_abs, abs_sub_comm]
    calc ENNReal.ofReal |g (Ψ (x', v)) - g (Ψ (x, v))|
        ≤ ENNReal.ofReal ((E * D) *
            (∑' ν, (velBox (B * T + E + 1) ν).indicator (fun _ => slabLip g ν) v).toReal) :=
          ENNReal.ofReal_le_ofReal (hseg.trans
            (mul_le_mul_of_nonneg_right hZZ ENNReal.toReal_nonneg))
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hGt]
  have hVt : V ≠ ⊤ := by rw [hV]; exact measure_closedBall_lt_top.ne
  calc |(∫ v, g (Ψ (x, v))) - ∫ v, g (Ψ (x', v))|
      = ‖∫ v, (g (Ψ (x, v)) - g (Ψ (x', v)))‖ := by rw [integral_sub ha hb, Real.norm_eq_abs]
    _ ≤ (∫⁻ v, ENNReal.ofReal ‖g (Ψ (x, v)) - g (Ψ (x', v))‖).toReal :=
        norm_integral_le_lintegral_norm _
    _ ≤ (ENNReal.ofReal (E * D) * ((∑' ν, slabLip g ν) * V)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top hΛ hVt)) ?_
        refine (lintegral_mono hp).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hV]
        exact mul_le_mul_right (lintegral_velBox_tsum _ _) _
    _ = E * ((∑' ν, slabLip g ν).toReal * V.toReal) * D := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; ring

end Flow

end KineticRiesz.Impl.LaneE.X5d
