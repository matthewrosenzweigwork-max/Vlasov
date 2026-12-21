module

public import KineticRiesz.Impl.LaneZ.LemEst.FlowMeas
public import KineticRiesz.Frozen.LaneF.IsCompFlow
public import KineticRiesz.Frozen.LaneF.CompDens
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# lem:est, LE-18m (lane Z): joint measurability of the backward flow

For `Ψ` with `IsCompFlow` the forward maps `Ψ i 0 c` (`c ∈ [0,T*]`) are bijections of the phase space with inverse `Ψ i c 0`
(`flow_comp`, `flow_id`).  The map `Φ(τ,z) = (τ, Ψ i 0 (clamp τ) z)` is jointly measurable (`measurable_flow_uncurry`) and injective, hence a
measurable embedding of the standard Borel space `ℝ × Phase d` (Lusin-Souslin, `Measurable.measurableEmbedding`); its inverse is
`(τ,w) ↦ (τ, Ψ i (clamp τ) 0 w)`, which is therefore measurable.  Consequently `(τ,w) ↦ compDens f₀ Ψ i (clamp τ) w = f₀ (Ψ i (clamp τ) 0 w)` is measurable.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open KineticRiesz KineticRiesz.LaneF

namespace KineticRiesz.Impl.LaneZ.LemEst

/-- Clamping of the time `τ` to `[0, T*]`. -/
@[expose] def clampT (Tst τ : ℝ) : ℝ := max 0 (min τ Tst)

theorem clampT_mem {Tst : ℝ} (h0 : 0 ≤ Tst) (τ : ℝ) : clampT Tst τ ∈ Icc (0 : ℝ) Tst :=
  ⟨le_max_left _ _, max_le h0 (min_le_right _ _)⟩

theorem clampT_of_mem {Tst τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) Tst) : clampT Tst τ = τ := by
  unfold clampT; rw [min_eq_left hτ.2, max_eq_right hτ.1]

theorem continuous_clampT (Tst : ℝ) : Continuous (clampT Tst) := by
  unfold clampT; fun_prop

variable {d n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
  {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

/-- The backward comparison flow `(τ, w) ↦ Ψ_{i,τ,0}(w)` (time clamped to `[0,T*]`) is jointly measurable. -/
theorem measurable_backflow (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n) (h0 : 0 ≤ Tst) :
    Measurable (fun p : ℝ × Phase d => Ψ i (clampT Tst p.1) 0 p.2) := by
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, h0⟩
  have hΦ : Measurable (fun p : ℝ × Phase d => (p.1, Ψ i 0 (clampT Tst p.1) p.2)) := by
    refine measurable_fst.prodMk ?_
    have := measurable_flow_uncurry hΨ i h0mem
    simpa only [clampT, zero_add] using this
  have hL : ∀ c ∈ Icc (0 : ℝ) Tst, ∀ z : Phase d, Ψ i c 0 (Ψ i 0 c z) = z := by
    intro c hc z
    have h1 := hΨ.flow_comp i 0 h0mem c hc 0 h0mem
    have h2 := hΨ.flow_id i 0 h0mem
    have := congrFun h1 z
    simpa [Function.comp, h2] using this
  have hR : ∀ c ∈ Icc (0 : ℝ) Tst, ∀ w : Phase d, Ψ i 0 c (Ψ i c 0 w) = w := by
    intro c hc w
    have h1 := hΨ.flow_comp i c hc 0 h0mem c hc
    have h2 := hΨ.flow_id i c hc
    have := congrFun h1 w
    simpa [Function.comp, h2] using this
  have hinj : Function.Injective (fun p : ℝ × Phase d => (p.1, Ψ i 0 (clampT Tst p.1) p.2)) := by
    rintro ⟨τ, z⟩ ⟨τ', z'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, hz⟩ := h
    have hc := clampT_mem h0 τ
    have : z = z' := by
      rw [← hL _ hc z, hz, hL _ hc z']
    rw [this]
  have hemb := hΦ.measurableEmbedding hinj
  have hg : Measurable (fun p : ℝ × Phase d => (p.1, Ψ i (clampT Tst p.1) 0 p.2)) := by
    intro S hS
    have hset : (fun p : ℝ × Phase d => (p.1, Ψ i (clampT Tst p.1) 0 p.2)) ⁻¹' S =
        (fun p : ℝ × Phase d => (p.1, Ψ i 0 (clampT Tst p.1) p.2)) '' S := by
      ext ⟨τ, w⟩
      have hc := clampT_mem h0 τ
      constructor
      · intro hmem
        refine ⟨(τ, Ψ i (clampT Tst τ) 0 w), hmem, ?_⟩
        simp only [Prod.mk.injEq, true_and]
        exact hR _ hc w
      · rintro ⟨⟨τ', z⟩, hz, hΦz⟩
        simp only [Prod.mk.injEq] at hΦz
        obtain ⟨rfl, rfl⟩ := hΦz
        show (τ', Ψ i (clampT Tst τ') 0 (Ψ i 0 (clampT Tst τ') z)) ∈ S
        rw [hL _ hc z]
        exact hz
    rw [hset]
    exact hemb.measurableSet_image.2 hS
  exact measurable_snd.comp hg

/-- `(τ, w) ↦ compDens f₀ Ψ i (clamp τ) w` is jointly measurable for measurable `f₀`. -/
theorem measurable_compDens_clamp (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n) (h0 : 0 ≤ Tst)
    (hf₀ : Measurable f₀) :
    Measurable (fun p : ℝ × Phase d => compDens f₀ Ψ i (clampT Tst p.1) p.2) :=
  hf₀.comp (measurable_backflow hΨ i h0)

end KineticRiesz.Impl.LaneZ.LemEst
