module
public import KineticRiesz.Pro.AngBridge
public import KineticRiesz.Pro.AngStrip
public import KineticRiesz.Impl.LaneA.LemEstAngMom
public import KineticRiesz.Pro.CutLife

/-! Slice estimates for smooth angular cuts on their common existence interval. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Metric Filter Topology KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open SingIBP N6Log

variable {d q : ℕ} {s ε M : ℝ}

variable {b T R A C c H L m P G a : ℝ} {hq : 2*q ≤ d}

def StripInput (hq : 2*q ≤ d) (P R C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ U : Phase d → ℝ,
      ContDiff ℝ 1 U → (∀ z, U z ≠ 0 → ‖z‖ ≤ R) → (∀ z, |U z| ≤ P) →
      (∀ z, ε * ‖fderiv ℝ U z‖ ≤ 1) →
      let w := spatialDensity (fun z => (1 - angCut q hq ε z) * U z)
      ∀ x : Pos d, |w x| + ε * ‖fderiv ℝ w x‖ ≤ C ∧
        ((∀ k : Fin q, Real.sqrt ε ≤ ‖pvec hq k x‖) →
          |w x| + ε * ‖fderiv ℝ w x‖ ≤ C * Real.sqrt ε)

def RegInput (d : ℕ) (s R G a : ℝ) : Prop :=
  ∀ f : Phase d → ℝ, ContDiff ℝ 1 f →
      (∀ z, f z ≠ 0 → ‖z‖ ≤ R) → (∀ z, |f z| ≤ a) → (∀ z, ‖fderiv ℝ f z‖ ≤ G) →
      ∀ x, ‖fderiv ℝ (rieszFieldSmooth s f) x‖ ≤ 1

theorem ang_slice {U f g : Phase d → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hstrip : StripInput hq P R C) (hreg : RegInput d s R (G + L) a)
    (hf : ContDiff ℝ 1 f) (hU : ContDiff ℝ 1 U)
    (hR : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) (hRU : ∀ z, U z ≠ 0 → ‖z‖ ≤ R)
    (hP : ∀ z, |U z| ≤ P)
    (hL : ∀ z, ‖fderiv ℝ f z‖ ≤ L) (hG : ∀ z, ‖fderiv ℝ U z‖ ≤ G)
    (hGε : ε * G ≤ 1)
    (hE : ∀ x, ‖fderiv ℝ (rieszFieldSmooth s f) x‖ ≤ L)
    (hgap : ∀ z, |U z - f z| ≤ a)
    (hg : ∀ z, g z = m⁻¹ * (angCut q hq ε z * U z)) :
    AngularSlice hq s ε C L m f g (fun z => U z - f z)
      (fun z => (1 - angCut q hq ε z) * U z) := by
  have hv : ContDiff ℝ 1 (fun z => U z - f z) := hU.sub hf
  have hw : ContDiff ℝ 1 (fun z => (1 - angCut q hq ε z) * U z) :=
    (contDiff_const.sub ((contDiff_angCut q hq ε).of_le (by simp))).mul hU
  have hRV : ∀ z, U z - f z ≠ 0 → ‖z‖ ≤ R := by
    intro z hz
    by_cases hu : U z = 0
    · exact hR z (fun h => hz (by rw [hu,h,sub_zero]))
    · exact hRU z hu
  have hRW : ∀ z, (1 - angCut q hq ε z) * U z ≠ 0 → ‖z‖ ≤ R :=
    fun z hz => hRU z (right_ne_zero_of_mul hz)
  refine ⟨field_ok_compact hf hR, field_ok_compact hv hRV, field_ok_compact hw hRW,
    fun z => by rw [hg]; ring, hE, hreg _ hv hRV hgap ?_,
    hstrip ε hε hε1 U hU hRU hP (fun z => (mul_le_mul_of_nonneg_left
      (hG z) hε.le).trans hGε)⟩
  intro z
  rw [fderiv_fun_sub (hU.differentiable one_ne_zero z) (hf.differentiable one_ne_zero z)]
  exact (norm_sub_le _ _).trans (add_le_add (hG z) (hL z))

theorem char_global_rep {s : ℝ} {g : ℝ → Phase d → ℝ} {Ψ Z : ℝ → Phase d → Phase d}
    (hb : 0 < b) (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ)
    (hΨZ : ∀ t ∈ Icc 0 b, ∀ z, Ψ t z = Z t z) : IsSmoothCharFlow s 1 g 0 b Z := by
  have hp : IsSmoothCharFlowExt s 1 (fun _ _ => 0) g 0 b Ψ := hΨ
  refine ⟨fun z => (hΨZ 0 ⟨le_rfl,hb.le⟩ z).symm.trans (hp.1 z), ?_⟩
  intro z t ht
  have h := hp.2 z t ht
  rw [hΨZ t ht] at h
  exact h.congr (fun u hu => (hΨZ u hu z).symm) (hΨZ t ht z).symm


end KineticRiesz.Impl.LaneE.C4
