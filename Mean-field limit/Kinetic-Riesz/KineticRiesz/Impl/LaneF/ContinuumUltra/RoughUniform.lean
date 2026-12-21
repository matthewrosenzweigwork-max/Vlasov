module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughExistBelow
public import KineticRiesz.Impl.LaneE.X5aApprox
public import KineticRiesz.Impl.LaneE.X5sPre
public import KineticRiesz.Impl.LaneH.G4b.ExitBasic

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory Topology Filter
open KineticRiesz KineticRiesz.Impl.LaneE KineticRiesz.Impl.LaneE.X5d
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Pass from a uniform smooth bound on the normalized, dominated minorants to
the exact rough solution. All fields use the original labels. -/
theorem rough_below_of_smooth (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2)
    {T : ℝ} (hT : 0 < T) {f g : Phase d → ℝ} (hf : IsProbDensity f)
    (hgm : Measurable g) (hgf : g =ᵐ[volume] f)
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    {F : ℕ → Phase d → ℝ}
    (hF : ∀ᶠ j in atTop, IsProbDensity (F j) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F j) ∧
      HasCompactSupport (F j) ∧ (∀ z, F j z ≤ 2 * g z))
    (hL1 : Tendsto (fun j => ∫ z, |f z - F j z|) atTop (𝓝 0))
    (hLife : ∀ᶠ j in atTop, ENNReal.ofReal T < smoothLifespanFwd s 1 (F j))
    {P : ℝ} (hvel : ∀ᶠ j in atTop, ∀ b : ℝ, 0 < b → b ≤ T → ∀ f' : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 (F j) 0 b f' → ∀ Φ : ℝ → Phase d → Phase d,
      IsSmoothCharFlow s 1 f' 0 b Φ → ∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P) :
    ∃ Φ, IsRieszCharSol s f T Φ := by
  classical
  have hs1 : s + 1 < d := by linarith
  have hsr := X5b.lemRange_of hs0 hs1
  have hSol : ∀ᶠ j in atTop, ∃ Φ : ℝ → Phase d → Phase d,
      IsRieszCharSol s (F j) T Φ ∧
      (∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
        LipschitzWith L (rieszField s ((pushDensity (F j) Φ t).map Prod.fst))) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P) := by
    filter_upwards [hF,hLife,hvel] with j hj hL hV
    obtain ⟨b,hbl⟩ := lt_iSup_iff.1 hL
    obtain ⟨⟨f',hf'⟩,hlt⟩ := lt_iSup_iff.1 hbl
    have hTb : T ≤ b := by
      rw [← ENNReal.ofReal_coe_nnreal] at hlt
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT.le).1 hlt).le
    have hb : 0 < (b : ℝ) := hT.trans_le hTb
    have hfT : IsSmoothRieszSol s 1 (F j) 0 T f' :=
      KineticRiesz.Impl.LaneH.G4b.IsSmoothRieszSol.restrict hf' le_rfl hTb
    obtain ⟨Φ, hΦ⟩ := X5b.exists_charFlow hsr hT hfT
    obtain ⟨Rf,hRf⟩ := X5b.sol_nonneg_and_support hsr hj.1.1 hj.2.2.1 hT hfT hΦ
    exact ⟨Φ, X5b.isRieszCharSol_of_smooth hs0 hs1 hj.1.1 hj.2.2.1 hT hfT hΦ,
      X5b.lip_force_of hs0 hs1 hT hfT hΦ hRf,
      hV T hT le_rfl f' hfT Φ hΦ⟩
  let Good := fun (j : ℕ) (Φ : ℝ → Phase d → Phase d) =>
    IsRieszCharSol s (F j) T Φ ∧
      (∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
        LipschitzWith L (rieszField s ((pushDensity (F j) Φ t).map Prod.fst))) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P)
  let Φj : ℕ → ℝ → Phase d → Phase d := fun j =>
    if h : ∃ Φ, Good j Φ then Classical.choose h else fun _ z => z
  have hj' : ∀ᶠ j in atTop, Good j (Φj j) := hSol.mono fun j hj => by
    have h : ∃ Φ, Good j Φ := hj
    exact show Good j (if hh : ∃ Φ, Good j Φ then Classical.choose hh else fun _ z => z) by
      rw [dite_eq_left h]
      exact Classical.choose_spec h
  exact rough_exists_below_from_uniform hd hs0 hsd hT.le hf hgm hgf hS
    (Φj := Φj) (hF.mono fun _ hj => ⟨hj.1,hj.2.1.continuous.measurable,hj.2.2.2⟩)
    hL1 (hj'.mono fun _ hj => ⟨hj.1,hj.2.1⟩) (hj'.mono fun _ hj => hj.2.2)

end KineticRiesz.Impl.LaneF.ContinuumUltra
