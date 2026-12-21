module
public import KineticRiesz.Pro.MainCClipExp
public import KineticRiesz.Pro.MainCClipLimit
public import KineticRiesz.Pro.MainCVarying

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

variable {e a' c₀ c₁ c₂ κ p ξ γ s h₀ : ℝ} {Cp : ℝ → ℝ}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S V : X → ℝ} {l D M' : ℝ}

variable {E D₀ M₀ W₀ : ℝ} {i N₀ m j : ℕ}

theorem end_mem (hc : 0 < c₀) {n : ℕ} (hn : i ≤ n) :
    ∀ᶠ N in atTop, n ∈ kept i N₀ N c₀ := by
  have hr : 0 < (2:ℝ)^(-(n:ℝ)) := by positivity
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop N₀,eventually_rpow_neg_le hc hr]
    with N hN hN' hN''
  exact mem_kept.mpr ⟨hN,hN',hn,hN''⟩

theorem ustat_extension_mem (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hf₀ : IsLengthAdmissible w f₀) {W : ℝ → Phase d → Phase d → ℝ}
    (hW : Measurable fun p : ℝ × Phase d × Phase d =>
      W (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2)
    (N : ℕ) (l : ℝ) :
    ∃ F : ℝ → ℝ≥0∞, Measurable F ∧ ∀ t ∈ Icc (0:ℝ) T,
      F t = ∫⁻ z, ENNReal.ofReal (|ustat (W t) z| - l) ∂prodLaw (f t) N := by
  obtain ⟨F,hm,hF⟩ := ustat_time_extension hsol hf₀ N
    (fun t => W (projIcc 0 (T:ℝ) T.2 t)) hW l
  refine ⟨F,hm,fun t ht => ?_⟩
  have he : (projIcc 0 (T:ℝ) T.2 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
  simpa only [he] using hF t ht

noncomputable def clipRef (R E ξ C : ℝ) (m n : ℕ) (z : ℝ≥0∞) :=
  let r := (2:ℝ)^(-(n:ℝ))
  min (ENNReal.ofReal (C*r)) (clipMajor R E ξ r m z)

theorem clipRef_meas (R E ξ C : ℝ) (m n : ℕ) {F : ℝ → ℝ≥0∞} (h : Measurable F) :
    Measurable fun t => clipRef R E ξ C m n (F t) :=
  measurable_const.min (measurable_const.add (measurable_const.mul h))

theorem clip_ref_le {n : ℕ} {R : ℝ} (hm : 1 ≤ m) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hj : 1 ≤ j) (hj' : 2*E+2 ≤ ξ*j) (hS : Measurable S) (hV : Measurable V)
    (hmom : eLpNorm S j μ ≤ ENNReal.ofReal (C*((2:ℝ)^(-(n:ℝ)))^(2*ξ)))
    (h₂ : eLpNorm V 2 μ ≤ ENNReal.ofReal (R*((2:ℝ)^(-(n:ℝ)))^(-E))) :
    ∫⁻ z, clipLoss (amplitude ξ m n) (V z) (S z) ∂μ ≤
      clipRef R E ξ (R^2+(2*C)^j) m n
        (∫⁻ z, ENNReal.ofReal (|S z| - amplitude ξ m n/2) ∂μ) := by
  let r := (2:ℝ)^(-(n:ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl := amplitude_pos hm ξ n
  refine le_min ?_ ?_
  · exact (polynomial_clip hl (D := r^(-(2*E+1))) (by positivity)
      hV (by positivity) h₂ hj hS (by positivity) hmom).trans
      (ENNReal.ofReal_le_ofReal (clip_poly_numeric hr hr1 hm' hC hj'))
  · exact clipLoss_integral hl (D := r^(-(2*E+1)) * Real.exp (6*m)) (by positivity)
      hV (by positivity) h₂ S

#print axioms clip_ref_le
end KineticRiesz.Pro.MainC
