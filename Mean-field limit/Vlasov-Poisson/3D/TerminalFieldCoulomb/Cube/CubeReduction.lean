import Mathlib
import TerminalFieldCoulomb.Recovery.ThmSimpleInternal

/-!
# `cube_reduction` (the corresponding source passage): `thm:simple` on the indices `L > (log N)^{3/4}`

Source the corresponding source passage: "Write `L = log(N^{2/3} ν_N)`. On indices where `L > (log N)^{3/4}` Theorem
`thm:simple` applies."

`thm:simple` is stated for full sequences (FINDINGS F5).  Extension argument: put
`ν'_N = ν_N` on `S ∪ {0}`, `S = {N | (log N)^{3/4} < log(N^{2/3} ν_N)}`, and `ν'_N = N^{-1/3}`
elsewhere.  Then `ν' > 0`, `ν' → 0`, and `log(N^{2/3} ν'_N)/√(log N)` is eventually larger than
`min((log N)^{1/4}, √(log N)/3) → ∞`, so the window of `thm:simple` holds for every `C_T`.  Off
`S ∪ {0}` the given systems are replaced by global solutions at diffusion `ν'_N` with the same
launch (the well-posedness conjunct, `Hierarchy.wellposed_full`), and the conclusions are
restricted to `S`.

`cube_reduction` (shape for `cube_index_merge`, the corresponding source passage/the corresponding source passage): with the rate constant `C` of
`thm:simple` (depending on `f₀, T`), for every `ν > 0` with `ν → 0` and all systems, the two
limits hold along `atTop ⊓ 𝓟 S` and the path-law and tagged rates hold eventually on `S`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Particle paths depend on the coordinates only (not on the continuity proof). -/
theorem particlePath_congr {T : ℝ} {Ω : Type*} {N : ℕ} {X X' V V' : ℝ≥0 → Ω → Fin N → Space}
    (hX : X = X') (hV : V = V')
    (h : ∀ ω i, Continuous (fun t => X t ω i) ∧ Continuous (fun t => V t ω i))
    (h' : ∀ ω i, Continuous (fun t => X' t ω i) ∧ Continuous (fun t => V' t ω i)) :
    particlePath T X V h = particlePath T X' V' h' := by
  subst hX hV; rfl

/-- The window of `thm:simple` holds for the extended sequence, for every threshold. -/
theorem eventually_window_extended (CT : ℝ) {ν : ℕ → ℝ} {S : Set ℕ}
    (hS : ∀ N ∈ S, 1 ≤ N → Real.log N ^ (3 / 4 : ℝ) < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))
    [DecidablePred (· ∈ S)] :
    ∀ᶠ N : ℕ in atTop, CT + 1 < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) *
      (if N ∈ S then ν N else (N : ℝ) ^ (-(1 / 3) : ℝ))) / Real.sqrt (Real.log N) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ N : ℕ in atTop, CT + 1 < Real.log N ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp hlog).eventually_gt_atTop _
  have h2 : ∀ᶠ N : ℕ in atTop, CT + 1 < Real.sqrt (Real.log N) / 3 :=
    ((Real.tendsto_sqrt_atTop.comp hlog).atTop_div_const (by norm_num)).eventually_gt_atTop _
  filter_upwards [h1, h2, hlog.eventually_gt_atTop 0, eventually_ge_atTop 1] with N h1 h2 hx hN
  set x := Real.log N with hxdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  split_ifs with hNS
  · have hL := hS N hNS hN
    have e : x ^ (3 / 4 : ℝ) / Real.sqrt x = x ^ (1 / 4 : ℝ) := by
      rw [hsq, div_eq_iff (Real.rpow_pos_of_pos hx _).ne', ← Real.rpow_add hx]; norm_num
    calc CT + 1 < x ^ (1 / 4 : ℝ) := h1
      _ = x ^ (3 / 4 : ℝ) / Real.sqrt x := e.symm
      _ < _ := div_lt_div_of_pos_right hL hsx
  · have e : Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (-(1 / 3) : ℝ)) = x / 3 := by
      rw [← Real.rpow_add hNpos, Real.log_rpow hNpos]; norm_num; ring
    rw [e]
    have : x / 3 / Real.sqrt x = Real.sqrt x / 3 := by
      rw [div_div, div_eq_div_iff (by positivity) (by norm_num)]
      nth_rw 1 [← Real.mul_self_sqrt hx.le]; ring
    rw [this]; exact h2

/-- **`cube_reduction`** (the corresponding source passage; FINDINGS F5 extension argument): with the rate constant `C` of
`thm:simple` (depending on `f₀, T`), for every `ν > 0` with `ν → 0` and every family of global
collision-free solutions from standard launches, on `S = {N | (log N)^{3/4} < log(N^{2/3}ν_N)}`
the conclusions of `thm:simple` hold: both limits along `atTop ⊓ 𝓟 S`, and the path-law and
tagged rates `C exp(-Γ_N/100)` eventually on `S`. -/
theorem cube_reduction (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀)
    (f : ℝ → Phase → ℝ) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f)
    (Φ : Phase → ℝ → Phase) (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ C : ℝ, ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      ∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
          [∀ N, IsProbabilityMeasure (P N)]
          (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
          (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
          (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
          ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N (ν N) (X₀ N) (V₀ N) (W N) (X N) (V N),
          Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
              wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                (densityLaw (f t)) ∂P N)
            (atTop ⊓ 𝓟 {N | Real.log N ^ (3 / 4 : ℝ) < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N)})
            (𝓝 0) ∧
          Tendsto (fun N => ∫⁻ ω,
              wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N)
            (atTop ⊓ 𝓟 {N | Real.log N ^ (3 / 4 : ℝ) < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N)})
            (𝓝 0) ∧
          ∀ᶠ N : ℕ in atTop ⊓
              𝓟 {N | Real.log N ^ (3 / 4 : ℝ) < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N)},
            ∀ hN : 0 < N,
            (∫⁻ ω, wasserstein 2
                (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
              ENNReal.ofReal (C * Real.exp
                (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100))) ∧
            (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
              ENNReal.ofReal (C * Real.exp
                (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100))) := by
  classical
  obtain ⟨CT, C, H⟩ := Recovery.thm_simple_internal T hT f₀ hf₀ f hf hfs Φ hΦ
  refine ⟨C, fun ν hpos hν0 Ω _ P _ X₀ V₀ W X V hL hS => ?_⟩
  set S : Set ℕ := {N | Real.log N ^ (3 / 4 : ℝ) < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N)}
    with hSdef
  set S' : Set ℕ := insert 0 S with hS'def
  set ν' : ℕ → ℝ := fun N => if N ∈ S' then ν N else (N : ℝ) ^ (-(1 / 3) : ℝ) with hν'def
  have hpos' : ∀ N, 1 ≤ N → 0 < ν' N := fun N hN => by
    simp only [hν'def]
    split_ifs
    · exact hpos N hN
    · exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hg0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hν'0 : Tendsto ν' atTop (𝓝 0) := by
    refine tendsto_nhds.2 fun U hU h0 => ?_
    filter_upwards [hν0 (hU.mem_nhds h0), hg0 (hU.mem_nhds h0)] with N h1 h2
    simp only [hν'def, mem_preimage] at h1 h2 ⊢
    split_ifs <;> assumption
  have hwin : ∃ c, CT < c ∧ ∀ᶠ N : ℕ in atTop,
      c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν' N) / Real.sqrt (Real.log N) := by
    refine ⟨CT + 1, by linarith, ?_⟩
    have hS'S : ∀ N ∈ S', 1 ≤ N →
        Real.log N ^ (3 / 4 : ℝ) < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) := fun N hN h1 => by
      rcases hN with h | h
      · omega
      · exact h
    exact eventually_window_extended CT hS'S
  -- padding off `S'` by solutions at `ν'` with the same launch
  have hex : ∀ N, ∃ (Xc Vc : ℝ≥0 → Ω N → Fin N → Space),
      N ∉ S' → IsGlobalCollisionFreeSolution (P N) N (ν' N) (X₀ N) (V₀ N) (W N) Xc Vc := by
    intro N
    by_cases hN : N ∈ S'
    · exact ⟨X N, V N, fun h => absurd hN h⟩
    · have h1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 fun h => hN (h ▸ mem_insert 0 S)
      obtain ⟨Xc, Vc, h⟩ := (Hierarchy.wellposed_full.1 (P N) N h1 (ν' N) (hpos' N h1) f₀ hf₀
        (X₀ N) (V₀ N) (W N) (hL N)).1
      exact ⟨Xc, Vc, fun _ => h⟩
  choose Xc Vc hXc using hex
  set X' : ∀ N, ℝ≥0 → Ω N → Fin N → Space := fun N => if N ∈ S' then X N else Xc N with hX'
  set V' : ∀ N, ℝ≥0 → Ω N → Fin N → Space := fun N => if N ∈ S' then V N else Vc N with hV'
  have hS' : ∀ N, IsGlobalCollisionFreeSolution (P N) N (ν' N) (X₀ N) (V₀ N) (W N) (X' N)
      (V' N) := fun N => by
    by_cases hN : N ∈ S'
    · simp only [hX', hV', hν'def, hN, ↓reduceIte]; exact hS N
    · simp only [hX', hV', hN, ↓reduceIte]; exact hXc N hN
  obtain ⟨h1, h2, h3⟩ := (H ν' hpos' hν'0 hwin).2 Ω P X₀ V₀ W X' V' hL hS'
  have hmem : ∀ᶠ N in atTop ⊓ 𝓟 S, N ∈ S' :=
    mem_inf_of_right (mem_principal.2 fun N hN => mem_insert_of_mem 0 hN)
  have hXe : ∀ N ∈ S', X' N = X N := fun N hN => by simp only [hX', hN, ↓reduceIte]
  have hVe : ∀ N ∈ S', V' N = V N := fun N hN => by simp only [hV', hN, ↓reduceIte]
  have hνe : ∀ N ∈ S', ν' N = ν N := fun N hN => by simp only [hν'def, hN, ↓reduceIte]
  refine ⟨(h1.mono_left inf_le_left).congr' ?_, (h2.mono_left inf_le_left).congr' ?_, ?_⟩
  · filter_upwards [hmem] with N hN
    simp only [hXe N hN, hVe N hN]
  · filter_upwards [hmem] with N hN
    rw [particlePath_congr (hXe N hN) (hVe N hN) (hS' N).2.1 (hS N).2.1]
  · filter_upwards [hmem, h3.filter_mono inf_le_left] with N hN h hN0
    obtain ⟨ha, hb⟩ := h hN0
    rw [particlePath_congr (hXe N hN) (hVe N hN) (hS' N).2.1 (hS N).2.1, hνe N hN] at ha hb
    exact ⟨ha, hb⟩

end TerminalFieldCoulomb.Cube
