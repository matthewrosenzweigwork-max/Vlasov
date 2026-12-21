module
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ApproxFlow

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra
open MeasureTheory Set Filter Topology KineticRiesz.LaneF
open KineticRiesz.Impl.LaneE
open scoped ENNReal NNReal

/-- Exact fourth conjunct of pr:continuum in the angular-cutoff range. -/
theorem pr_continuum_approx_hard (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀)
    (horb : orbitExcess d q s < 1 / 4) (hgt : (d : ℝ) - 2 < s)
    (htop : 0 < rieszTMax s f₀) :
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
              etvDist (pushDensity (fun z => g j z / a j) (Φj j) t) (pushDensity f₀ Φ t) ≤ ε := by
  classical
  obtain ⟨G⟩ := exists_minorants hd hs0 hs hq hp hf₀ horb hgt htop
  have hprob : ∀ j, IsProbDensity (G.u j) :=
    fun j => (KineticRiesz.Pro.ThMain.bump_props (G.bump j)).1
  have ha := mass_tendsto_of_bounds G.closeMass G.ale
  have hL1 := l1_tendsto_of_minorants hf₀.1 hprob G.ale ha G.dominates
  let g := fun j z => G.a j * G.u j z
  have hnorm : ∀ j, (fun z => g j z / G.a j) = G.u j :=
    fun j => funext fun z => mul_div_cancel_left₀ _ (G.apos j).ne'
  refine ⟨g, G.a, G.minorant_props, ha, ?_⟩
  simp only [hnorm]
  intro T hT
  obtain ⟨Φ, hΦ, huniq⟩ := TMax.exists_unique_of_lt_rieszTMax hd s hs0 hs q hq f₀ hf₀ T hT
  obtain ⟨Φj, hcj, hsol, hconv⟩ := G.fixed_time hd hs0 hs hf₀ htop hT hΦ huniq
  have hsolProb : ∀ᶠ j in atTop, IsProbDensity (G.u j) ∧ IsRieszCharSol s (G.u j) T (Φj j) :=
    hsol.mono fun j hj => ⟨hprob j,hj.1⟩
  refine ⟨Φ,hΦ,huniq,Φj,hcj,hsol,?_,?_⟩
  · exact X5c.x5c_pathlaw hΦ.flow_continuous hf₀.1 (Eventually.of_forall hprob) hL1 hcj hconv
  · exact X5c.x5c_tv_above hd hs0 hs hgt hf₀.1 hΦ hsolProb hL1 hconv

end KineticRiesz.Impl.LaneF.ContinuumUltra
