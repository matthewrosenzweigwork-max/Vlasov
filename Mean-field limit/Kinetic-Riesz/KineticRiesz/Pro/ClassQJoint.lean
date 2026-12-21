module
public import KineticRiesz.Pro.ClassAvgJoint
public import KineticRiesz.Pro.ClassDyadicLaws
/-! TC-2 and the score bounds supply joint differentiability, uniformly over all positive phases. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}
open KineticRiesz.Impl.LaneT.LemEst

def JointData (s : ℝ) (hq : 2*q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ)
    (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (Tst : ℝ) : Prop :=
  (∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2))) ∧
  ∀ {H b : ℝ} {φ : ℝ → ℝ}, 0 ≤ H → 0 < b → b ≤ 1/2 →
    ContDiff ℝ 1 φ → (∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2) →
    ∀ {t : ℝ}, 0 ≤ t → t + Real.sqrt b ≤ Tst →
      ∀ (i j : Fin n) {z y : Phase d}, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t y →
        DifferentiableAt ℝ (fun p : Phase d × Phase d =>
          avgU s hq f₀ h χ H φ N side Ψ b i j t p.1 p.2) (z,y)

theorem joint_eventually (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀)
    (Tst : ℝ) (hTT : T < Tst) (hTs : ENNReal.ofReal Tst < rieszTMax s f₀)
    (ζ : Pos d → ℝ) (hζ : IsCompCutoff s q hq f₀ Tst ζ) (hT0 : 0 ≤ Tst)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      JointData s hq f₀ h χ N (side N) Ψ Tst ∧
      ∀ i, ∀ τ ∈ Icc (0:ℝ) Tst, ∀ H : ℝ, 0 ≤ H → ∀ z, 0 < compDens f₀ Ψ i τ z →
        ‖scoreCLM f₀ h χ H Ψ i τ z‖ ≤ C * (2 * (H * Real.log (nG N)))^2 := by
  obtain ⟨K,δ,Rb,M,B,e,N₁,hK,hδ,hsep,_,hTC⟩ :=
    Impl.LaneA.LemEstTC2.compFlow_tc2 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ
      nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTs ζ hζ
  obtain ⟨C,D,hC,_,N₂,hSc⟩ :=
    compFlow_score_bounds d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ
      nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTs ζ hζ χ hχ hχ0 hχ1
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂] with N hN₁ hN₂
  intro Ψ hΨ
  have ht := hTC N hN₁ Ψ hΨ
  have hsc := hSc N hN₂ Ψ hΨ
  have hg (l) : Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)) :=
    clamp_hflow_of_D hT0 l fun t ht' z => ⟨_, ((ht l).1 t ht').2.2.2.2.2.2 z⟩
  have hu (i) (τ) (hτ : τ ∈ Icc (0:ℝ) Tst) (H) (hH : 0 ≤ H) (z) (hz : 0 < compDens f₀ Ψ i τ z) :
      ‖scoreCLM f₀ h χ H Ψ i τ z‖ ≤ C * (2 * (H * Real.log (nG N)))^2 :=
    norm_Abar_le f₀ h χ H Ψ i τ z hz (hsc i τ hτ H hH z hz).1.2
  refine ⟨⟨hg,?_⟩,hu⟩
  intro H b φ hH hb hb2 hφ hsupp t ht0 htt i j z y hz hy
  obtain ⟨W,hW⟩ := (Set.finite_range (fun l => (nG N:ℝ) * gridWeight N (side N) l)).bddAbove
  let X := 2 * (H * Real.log (nG N))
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

#print axioms joint_eventually
