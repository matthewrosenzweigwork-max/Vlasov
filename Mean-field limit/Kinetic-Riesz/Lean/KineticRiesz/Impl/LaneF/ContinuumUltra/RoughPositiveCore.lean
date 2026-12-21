module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughLogAndLocal
public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughEnergy
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICUniform
public import KineticRiesz.Impl.LaneI.X7gGP6u

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Filter Topology
open KineticRiesz
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Supply the manuscript's global lifespan for the original rough datum, using
the actual common force/velocity bounds on dominated compact minorants. -/
theorem rieszTMax_positive_global_of_closing (hclose : ICClosing) (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s)
    (hs : s ≤ min ((d : ℝ) - 2) (max 2 (3 * ((d : ℝ) - 1) / ((d : ℝ) + 2))))
    {q : ℕ} {hq : 2 * q ≤ d} {f : Phase d → ℝ} (hf : IsRotationAdmissible s q hq f) :
    rieszTMax s f = ⊤ := by
  rcases le_min_iff.mp hs with ⟨hsd,hsrange⟩
  have hd3 : 3 ≤ d := by
    by_contra! hd3
    have hde : d = 2 := by omega
    subst d
    norm_num at hsd
    linarith
  obtain ⟨g,F,hgm,hgf,hS,hF,hL1⟩ := rough_approx q hq hf
  obtain ⟨i,hi⟩ := hF.exists
  have hg0 : ∀ z, 0 ≤ g z := fun z => by linarith [hi.1.1 z,hi.2.2.2 z]
  have hgp : IsProbDensity g := by
    refine ⟨hg0,hf.1.2.1.congr hgf.symm,?_⟩
    exact (integral_congr_ae hgf).trans hf.1.2.2
  have hgK : Integrable (fun z : Phase d => ‖z.2‖ ^ 2 * g z) :=
    hf.2.1.congr (hgf.mono fun z hz => congrArg (fun u : ℝ => ‖z.2‖ ^ 2 * u) hz.symm)
  obtain ⟨S,E,henergy⟩ := uniform_energy_of_minorants hs0 (by linarith) hgp hS hgK
  have he : ∀ᶠ j in atTop, SlabNorm (F j) ≤ ENNReal.ofReal S ∧ InitialEnergy s (F j) ≤ E :=
    hF.mono fun j hj => henergy (F j) hj.1 hj.2.1.continuous.measurable hj.2.2.2
  have hAll : ∀ T : ℝ, 0 < T → ∃ Φ, IsRieszCharSol s f T Φ := by
    intro T hT
    have hu : UniformVelocity d s S E T := by
      by_cases hGP : s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2)
      · exact KineticRiesz.Impl.LaneI.X7gGP6u.X7gGP6u_globalP d s hd3 hs0 hGP S E T
      · have htwo : s ≤ 2 := (le_max_iff.mp hsrange).resolve_right hGP
        have hd4 : 4 ≤ d := by
          by_contra! h
          have hdEq : d = 3 := by omega
          subst d
          norm_num at hsd hGP
          linarith
        exact ic10u_of_closing hclose d s hd4 hs0 htwo S E T
    obtain ⟨P,hP⟩ := hu
    let P' := max P 0
    have hP' : 0 ≤ P' := le_max_right _ _
    have hvel : ∀ᶠ j in atTop, ∀ b : ℝ, 0 < b → b ≤ T → ∀ f' : ℝ → Phase d → ℝ,
        IsSmoothRieszSol s 1 (F j) 0 b f' → ∀ Φ : ℝ → Phase d → Phase d,
        IsSmoothCharFlow s 1 f' 0 b Φ → ∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P' := by
      filter_upwards [hF,he] with j hj hjE b hb hbT f' hf' Φ hΦ t ht z
      exact (hP (F j) hj.1 hj.2.1 hj.2.2.1 hjE.1 hjE.2 b hb hbT f' hf' Φ hΦ t ht z).trans
        (le_max_left _ _)
    have hlife : ∀ᶠ j in atTop, ENNReal.ofReal T < smoothLifespanFwd s 1 (F j) :=
      (hF.and hvel).mono fun j hj => lifespan_gt_of_below_vel hd hs0.le hsd
        hj.1.1 hj.1.2.1 hj.1.2.2.1 hT.le hP' hj.2
    exact rough_below_of_smooth hd hs0.le hsd hT hf.1 hgm hgf hS hF hL1 hlife hvel
  by_contra h
  let T := (rieszTMax s f).toReal + 1
  have hT : 0 < T := by dsimp [T]; positivity
  let τ : ℝ≥0 := ⟨T,hT.le⟩
  have hτ := rieszTMax_lower_bound (T := τ) (hAll T hT)
  have hcontra := (ENNReal.toReal_le_toReal ENNReal.coe_ne_top h).2 hτ
  change T ≤ (rieszTMax s f).toReal at hcontra
  dsimp [T] at hcontra
  linarith

end KineticRiesz.Impl.LaneF.ContinuumUltra
