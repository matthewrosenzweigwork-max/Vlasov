module

public import KineticRiesz.Impl.LaneA.ThClassExt

/-!
# th:class TC-17a layer 4 (author A): the polydisc perturbation of eq:strip (l.4665-4675)

For a real angle `α` and `p₀ = x - O_α x' ≠ 0`, every point `w` of the polydisc of radius `r ≤ 1` around `(ια, 0)`
satisfies `‖cArg w - ι p₀‖ ≤ r (8‖x'‖ + 11)`. If moreover `r (8‖x'‖ + 11) ≤ ‖p₀‖/(8d)`, then the extension
`cG` is `C^∞` over `ℂ` at `w` and `‖cG w‖ ≤ 2^{(s+4)/2} ‖p₀‖^{-(s+1)}`.
-/

set_option autoImplicit false

@[expose] public section

open Complex

namespace KineticRiesz.Impl.LaneA.ThClassStrip

open KineticRiesz

variable {d : ℕ}

theorem norm_cRot_le_of_near (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (ζ : Fin q → ℂ) {r : ℝ} (hr1 : r ≤ 1)
    (hζ : ‖ζ - fun j => (α j : ℂ)‖ ≤ r) (p : Fin d → ℂ) :
    ‖cRot q hq ζ p‖ ≤ 10 * ‖p‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hζ
  have h1 := cRot_sub_le q hq α ζ hr1 hζ p
  have h2 := norm_cRot_real_le q hq α p
  have e : cRot q hq ζ p = (cRot q hq ζ p - cRot q hq (fun j => (α j : ℂ)) p) +
      cRot q hq (fun j => (α j : ℂ)) p := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  nlinarith [norm_nonneg p]

theorem norm_cArg_sub_le (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ) {r : ℝ} (hr1 : r ≤ 1)
    (w : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)))
    (hw : ‖w - ((fun j => (α j : ℂ)), 0)‖ ≤ r) :
    ‖cArg q hq x x' w - cι (x - planeRotation q hq α x')‖ ≤ r * (8 * ‖x'‖ + 11) := by
  have h1 : ‖w.1 - fun j => (α j : ℂ)‖ ≤ r := (norm_fst_le _).trans hw
  have h2 : ‖w.2.1‖ ≤ r := by
    have := (norm_fst_le (w - ((fun j => (α j : ℂ)), 0)).2).trans ((norm_snd_le _).trans hw)
    simpa using this
  have h3 : ‖w.2.2‖ ≤ r := by
    have := (norm_snd_le (w - ((fun j => (α j : ℂ)), 0)).2).trans ((norm_snd_le _).trans hw)
    simpa using this
  have hr0 : 0 ≤ r := (norm_nonneg _).trans h1
  have e : cArg q hq x x' w - cι (x - planeRotation q hq α x') =
      -(cRot q hq w.1 (cι x') - cRot q hq (fun j => (α j : ℂ)) (cι x')) + w.2.1 - cRot q hq w.1 w.2.2 := by
    rw [cι_sub, ← cRot_real]; unfold cArg; abel
  rw [e]
  have a1 := cRot_sub_le q hq α w.1 hr1 h1 (cι x')
  have a2 := norm_cRot_le_of_near q hq α w.1 hr1 h1 w.2.2
  have a3 := norm_cι_le x'
  calc ‖-(cRot q hq w.1 (cι x') - cRot q hq (fun j => (α j : ℂ)) (cι x')) + w.2.1 - cRot q hq w.1 w.2.2‖
      ≤ ‖cRot q hq w.1 (cι x') - cRot q hq (fun j => (α j : ℂ)) (cι x')‖ + ‖w.2.1‖ +
          ‖cRot q hq w.1 w.2.2‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_neg])
    _ ≤ 8 * r * ‖x'‖ + r + 10 * r := by
        gcongr
        · exact a1.trans (by gcongr)
        · exact a2.trans (by gcongr)
    _ ≤ r * (8 * ‖x'‖ + 11) := by nlinarith

theorem cG_polydisc (s : ℝ) (hs : 0 ≤ s) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ)
    (hp : x - planeRotation q hq α x' ≠ 0) {r : ℝ} (hr1 : r ≤ 1)
    (hr : r * (8 * ‖x'‖ + 11) ≤ ‖x - planeRotation q hq α x'‖ / (8 * d))
    (w : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)))
    (hw : ‖w - ((fun j => (α j : ℂ)), 0)‖ ≤ r) :
    ContDiffAt ℂ (⊤ : ℕ∞) (cG s q hq x x') w ∧
      ‖cG s q hq x x' w‖ ≤ 2 ^ ((s + 4) / 2) * ‖x - planeRotation q hq α x'‖ ^ (-(s + 1)) := by
  obtain ⟨h1, h2⟩ := cK_bound s hs _ hp (cArg q hq x x' w)
    ((norm_cArg_sub_le q hq x x' α hr1 w hw).trans hr)
  exact ⟨contDiffAt_cG s q hq x x' w h1, h2⟩

end KineticRiesz.Impl.LaneA.ThClassStrip
