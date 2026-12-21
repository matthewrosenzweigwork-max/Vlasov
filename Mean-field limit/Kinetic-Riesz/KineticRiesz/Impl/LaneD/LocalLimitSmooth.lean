module

public import KineticRiesz.Impl.LaneD.LocalLimitClassSmooth
public import KineticRiesz.Impl.LaneD.LocalLimitField

/-!
# lem:local, node L5 (ε → 0), part F: joint smoothness of a transported density (lane F)

Source: proof of lem:local, l.9802-9804 ("passing to the limit in the time integral of the
equation and then differentiating it gives a smooth solution").

`contDiffOn_of_transport`: let `f` have jointly continuous state derivatives of every order and
all frozen weighted bounds, uniformly in time. Suppose it satisfies the Vlasov equation
`∂_t f = -D f · (v, κ F[f_t])` within `[a, b]` (`a < b`). Then `f` is `C^∞` on `[a, b] ×ˢ univ`.

Bootstrap: `f ∈ TD univ n` gives
- `D f ∈ TD univ n`;
- `F[f] ∈ TD {0} n`;
- `(v, κ F[f]) ∈ TD {1} n`;

hence `∂_t f ∈ TD univ n`, hence `f ∈ TD univ (n + 1)`.

Proof-internal helper; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set
open KineticRiesz.LaneA.LocalFlow
open scoped ContDiff

variable {d : ℕ}

/-- A fixed continuous linear map has linear growth with all its derivatives. -/
theorem Gr.clm {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (L : X →L[ℝ] Y) : Gr ({1} : Set ℝ) (fun (_ : ℝ) (z : X) => L z) := by
  intro m hm k
  rw [mem_singleton_iff] at hm
  subst hm
  refine ⟨‖L‖, fun _ z => ?_⟩
  rw [Real.rpow_one]
  have hL := norm_nonneg L
  rcases k with _ | k
  · rw [norm_iteratedFDeriv_zero]
    calc ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
      _ ≤ ‖L‖ * (1 + ‖z‖) := by gcongr; linarith
  · have e : ‖iteratedFDeriv ℝ (k + 1) (fun z => L z) z‖ =
        ‖iteratedFDeriv ℝ k (fun _ : X => L) z‖ := by
      rw [← norm_iteratedFDeriv_fderiv]
      congr 2
      funext y
      exact L.fderiv
    rw [e]
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]
      nlinarith [norm_nonneg z]
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      positivity

/-- Joint smoothness of a solution of the Vlasov equation with the frozen regularity. -/
theorem contDiffOn_of_transport {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {a b : ℝ}
    (hab : a < b) (κ : ℝ) {f : ℝ → Phase d → ℝ} (hJ : IsJC f) (hG : Gr (univ : Set ℝ) f)
    (hD : Dt a b f (fun t z =>
      -(fderiv ℝ (f t) z (z.2, κ • rieszFieldSmooth s (f t) z.1)))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase d => f p.1 p.2) (Icc a b ×ˢ univ) := by
  let Bl : (Phase d →L[ℝ] ℝ) →L[ℝ] Phase d →L[ℝ] ℝ := ContinuousLinearMap.id ℝ _
  let L₁ : Phase d →L[ℝ] Phase d :=
    (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
  let L₂ : Pos d →L[ℝ] Phase d := κ • ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  let π : Phase d →L[ℝ] Pos d := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  have hmain : ∀ n, TD a b (univ : Set ℝ) n f := by
    intro n
    induction n with
    | zero => exact ⟨hJ, hG⟩
    | succ n ih =>
      have hDf := TD.fderiv ih
      have hE := TD.field hs hab.le n ih
      have hEπ := TD.comp_clm_right π (fun z => norm_fst_le z)
        (fun m hm => by rw [mem_singleton_iff] at hm; rw [hm]) hE
      have hV : TD a b ({1} : Set ℝ) n (fun t z => L₁ z + L₂ (rieszFieldSmooth s (f t) (π z))) :=
        TD.add (TD.const L₁.contDiff (Gr.clm L₁))
          ((hEπ.weaken (M' := ({1} : Set ℝ)) fun m' hm' =>
            ⟨0, mem_singleton 0, by rw [mem_singleton_iff] at hm'; rw [hm']; norm_num⟩).clm_left L₂)
      have hB := TD.bilinear Bl (M₁ := (univ : Set ℝ)) (M₂ := ({1} : Set ℝ)) (M := univ)
        (fun m _ => ⟨m - 1, mem_univ _, 1, rfl, by linarith⟩) hDf hV
      have hψ := hB.clm_left (-ContinuousLinearMap.id ℝ ℝ)
      have e : (fun t z => (-ContinuousLinearMap.id ℝ ℝ)
          (Bl (fderiv ℝ (f t) z) (L₁ z + L₂ (rieszFieldSmooth s (f t) (π z))))) =
          fun t z => -(fderiv ℝ (f t) z (z.2, κ • rieszFieldSmooth s (f t) z.1)) := by
        funext t z
        have hz : L₁ z + L₂ (rieszFieldSmooth s (f t) (π z)) =
            (z.2, κ • rieszFieldSmooth s (f t) z.1) := by
          refine Prod.ext ?_ ?_ <;> simp [L₁, L₂, π]
        rw [hz]
        rfl
      rw [e] at hψ
      exact ⟨hJ, hG, _, hD, hψ⟩
  exact contDiffOn_infty_of_TD hab fun n =>
    (hmain n).weaken fun m' hm' => absurd hm' (notMem_empty m')

end KineticRiesz.Impl.LaneD.LocalLimit
