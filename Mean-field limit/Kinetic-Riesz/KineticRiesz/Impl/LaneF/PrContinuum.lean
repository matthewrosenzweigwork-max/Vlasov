module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughAboveLocal
public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughPositive
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ApproxHard
public import KineticRiesz.Impl.LaneE.C4EasyExport
public import KineticRiesz.Impl.LaneE.TMaxRange

/-! Exact implementation of the frozen pr:continuum statement. -/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Impl.LaneF
open KineticRiesz.LaneF

/-- Proposition 4.6 (pr:continuum, l.5265-5282). The approximants `(g_j, a_j)` are chosen before `T`
(l.5268-5272). R-6b for the flows of `f₀` and of `μ_j`; R-F7 for "smooth with compact support on
[0,T]"; `‖μ_{j,t} - f_t‖₁` is `etvDist` (unhalved). -/
theorem pr_continuum (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀) :
    0 < rieszTMax s f₀ ∧
    (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < rieszTMax s f₀ →
      ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ ∧
        ∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
    (s ≤ min ((d : ℝ) - 2) (max 2 (3 * ((d : ℝ) - 1) / ((d : ℝ) + 2))) → rieszTMax s f₀ = ⊤) ∧
    (orbitExcess d q s < 1 / 4 →
      ∃ (g : ℕ → Phase d → ℝ) (a : ℕ → ℝ),
        (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g j) ∧ HasCompactSupport (g j) ∧
          (∀ α z, g j (phaseRotation q hq α z) = g j z) ∧ (∀ z, 0 ≤ g j z) ∧
          (∀ᵐ z, g j z ≤ f₀ z) ∧ 0 < a j ∧ ∫⁻ z, ENNReal.ofReal (g j z) = ENNReal.ofReal (a j) ∧
          BumpForm q hq (fun z => g j z / a j)) ∧
        Tendsto a atTop (𝓝 1) ∧
        ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s f₀ →
          ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
            (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' →
              ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            ∃ (Φj : ℕ → ℝ → Phase d → Phase d)
              (hcj : ∀ j, ContinuousOn (Function.uncurry (Φj j)) (Icc 0 T ×ˢ univ)),
              (∀ᶠ j in atTop, IsRieszCharSol s (fun z => g j z / a j) T (Φj j) ∧
                (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s (fun z => g j z / a j) T Φ' →
                  ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φj j t) ∧
                ∃ (F : ℝ → Phase d → ℝ) (K : Set (Phase d)), IsCompact K ∧
                  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
                  ∀ t ∈ Icc (0 : ℝ) T, (∀ z, z ∉ K → F t z = 0) ∧
                    pushDensity (fun z => g j z / a j) (Φj j) t = densMeas (F t)) ∧
              (∀ φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ,
                Tendsto (fun j => ∫ z, φ (charPathOf (hcj j) z) ∂(densMeas (fun z => g j z / a j)))
                  atTop (𝓝 (∫ z, φ (charPathOf hΦ.flow_continuous z) ∂(densMeas f₀)))) ∧
              ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T,
                etvDist (pushDensity (fun z => g j z / a j) (Φj j) t) (pushDensity f₀ Φ t) ≤ ε) :=
  by
  have htop : 0 < rieszTMax s f₀ := by
    rcases le_or_gt s ((d : ℝ) - 2) with hbelow | habove
    · exact KineticRiesz.Impl.LaneF.ContinuumUltra.pos_rieszTMax_below hd hs0 hbelow hf₀
    · exact KineticRiesz.Impl.LaneF.ContinuumUltra.pos_rieszTMax_above hd hs0 hs habove hf₀
  refine ⟨htop, ?_, ?_, ?_⟩
  · intro T _ hT
    exact KineticRiesz.Impl.LaneE.TMax.exists_unique_of_lt_rieszTMax hd s hs0 hs q hq f₀ hf₀ T hT
  · intro hglobal
    rcases eq_or_lt_of_le hs0 with hzero | hpos
    · subst s
      exact KineticRiesz.Impl.LaneF.ContinuumUltra.rieszTMax_log hd hf₀
    · exact KineticRiesz.Impl.LaneF.ContinuumUltra.rieszTMax_positive_global hd hpos hglobal hf₀
  · intro horb
    by_cases h : s ≤ (d : ℝ) - 2 ∨ q = 0
    · exact KineticRiesz.Impl.LaneE.C4.pr_continuum_approx_easy d q s hd hs0 hs hq hp f₀ hf₀ horb h
    · have hgt : (d : ℝ) - 2 < s := lt_of_not_ge (fun h' => h (Or.inl h'))
      exact KineticRiesz.Impl.LaneF.ContinuumUltra.pr_continuum_approx_hard d q s hd hs0 hs hq hp
        f₀ hf₀ horb hgt htop

end KineticRiesz.Impl.LaneF
