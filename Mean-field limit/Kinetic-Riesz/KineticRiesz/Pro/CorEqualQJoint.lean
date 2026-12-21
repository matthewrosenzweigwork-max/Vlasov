module
public import KineticRiesz.Pro.ClassQJoint
public import KineticRiesz.Pro.CorEqualDyadEst
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
open KineticRiesz.Impl.LaneT.LemEst
open KineticRiesz.Pro.Class KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneT.LemEst
variable {β : ℝ}

theorem exact_joint_eventually (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) (hTmain0 : 0 ≤ T)
    (Tst : ℝ) (hTT : T < Tst) (hTs : ENNReal.ofReal Tst < rieszTMax s f₀)
    (ζ : Pos d → ℝ) (hζ : IsCompCutoff s q hq f₀ Tst ζ) (hT0 : 0 ≤ Tst)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      JointData s hq f₀ h χ (count β q N) (side β N q) Ψ Tst ∧
      ∀ i, ∀ τ ∈ Icc (0:ℝ) Tst, ∀ H : ℝ, 0 ≤ H → ∀ z, 0 < compDens f₀ Ψ i τ z →
        ‖scoreCLM f₀ h χ H Ψ i τ z‖ ≤ C * (2 * (H * Real.log N))^2 := by
  obtain ⟨K,δ,Rb,M,B,e,N₁,hK,hδ,hsep,_,hTC⟩ :=
    exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTs ζ hζ
  obtain ⟨C,D,hC,_,N₂,hSc⟩ :=
    exact_score_bounds d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTs ζ hζ χ hχ hχ0 hχ1
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂] with N hN₁ hN₂
  intro Ψ hΨ
  have ht := hTC N hN₁ Ψ hΨ
  have hsc := hSc N hN₂ Ψ hΨ
  have hg (l) : Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)) :=
    clamp_hflow_of_D hT0 l fun t ht' z => ⟨_, ((ht l).1 t ht').2.2.2.2.2.2 z⟩
  have hu (i) (τ) (hτ : τ ∈ Icc (0:ℝ) Tst) (H) (hH : 0 ≤ H) (z) (hz : 0 < compDens f₀ Ψ i τ z) :
      ‖scoreCLM f₀ h χ H Ψ i τ z‖ ≤ C * (2 * (H * Real.log N))^2 :=
    norm_Abar_le f₀ h χ H Ψ i τ z hz (hsc i τ hτ H hH z hz).1.2
  refine ⟨⟨hg,?_⟩,hu⟩
  intro H b φ hH hb hb2 hφ hsupp t ht0 htt i j z y hz hy
  obtain ⟨W,hW⟩ := (Set.finite_range (fun l => (N : ℝ) * gridWeight (count β q N) (side β N q) l)).bddAbove
  let X := 2 * (H * Real.log N)
  refine avgU_joint (by omega) hs0 (by linarith) hbump hζ hΨ i j hg hχ.continuous hχ0 hH
    hp hK (R := Rb) hδ (le_max_right M 0) (W := W) (fun l => hW (mem_range_self l))
    ?_ ?_ (G := C * X^2) (G' := D * (X^2 + X^3)) ?_ hb hb2 hφ hsupp ht0 htt hz hy
  · intro u htu l x hx
    obtain ⟨hk,hr⟩ := ((ht l).1 u htu).1 x hx
    exact ⟨hk,(hsep _ hk).2,(norm_snd_le _).trans hr⟩
  · exact fun u htu l x => (((ht l).1 u htu).2.1 x).trans (le_max_left _ _)
  · intro u htu l x hx
    obtain ⟨L,hL,_,hLb⟩ := (hsc l u htu H hH x hx).2
    refine ⟨hu l u htu H hH x hx, hL.differentiableAt, ?_⟩
    have hh : HasFDerivAt (scoreCLM f₀ h χ H Ψ l u) L x := hL
    rw [hh.fderiv]
    exact hLb


end KineticRiesz.Pro.EqualGrid
