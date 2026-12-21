module
public import KineticRiesz.Pro.MainCClosing
public import KineticRiesz.Pro.MainCEqualClipping
 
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

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

theorem corrected_laws (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
        ∃ Qm : (N : ℕ) → ℝ → Config d N → ℝ,
          (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ Qm N t Z) ∧
          (∀ N, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ)
            (fun p : ℝ × Config d N => Qm N p.1 p.2)) ∧
          (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z,
            Real.exp (-(m : ℝ)) * prodDensity (f t) Z ≤ Qm N t Z ∧
              Qm N t Z ≤ Real.exp (m : ℝ) * prodDensity (f t) Z) ∧
          limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
              ENNReal.ofReal (|logDerivAlong (newtonField K) (Qm N) t Z| - A * m)
                ∂(prodLaw (f t) N)) atTop ≤ ENNReal.ofReal (B * Real.exp (-6 * (m : ℝ))) := by
  obtain ⟨e₂,xs,_,hx,hε⟩ :=
    corrected_clipping hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ 1 one_pos
  obtain ⟨ε,_,e,a,c₀,c₁,c₂,hrow,hκ⟩ := hε 1 one_pos
  obtain ⟨κ,hκ',hξ⟩ := hκ 1 one_pos
  obtain ⟨p,ξ,γ,_,hp,C,Cp,δ₁,hδ₁,hδ⟩ := hξ 1 one_pos
  obtain ⟨δ₂,hδ₂,hδ'⟩ :=
    Equal.mid_clip_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
      (fun h5 => ⟨(hx h5).1, (lt_min_iff.mp (hx h5).2.1).2, (hx h5).2.2⟩)
      hrow hκ'.1 hp
  obtain ⟨δ,hd₀,hd'⟩ := exists_between (lt_min hδ₁ hδ₂)
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd'
  obtain ⟨L,hL,hh⟩ := hδ δ ⟨hd₀,hd₁⟩
  obtain ⟨L',hL',hh'⟩ := hδ' δ ⟨hd₀,hd₂⟩
  let h₀ := min L L'
  have hh₀ : 0 < h₀ := lt_min hL hL'
  obtain ⟨i₀,hi⟩ := hh h₀ ⟨hh₀,min_le_left _ _⟩
  let i := max i₀ 1
  have hi2 : (2:ℝ)^(-(i:ℝ)) ≤ 1/2 :=
    ((dyadic_le_iff i 1).mpr (le_max_right _ _)).trans (by norm_num [Real.rpow_neg])
  obtain ⟨N₀,hN⟩ := hi i (le_max_left _ _)
  obtain ⟨Q,hshift,hW,A,B,hA,hB,hest⟩ := hN N₀ le_rfl
  have hvan := hh' h₀ ⟨hh₀,min_le_right _ _⟩ i hi2 hshift hW
  refine ⟨A,B,hA,hB,?_⟩
  intro m hm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hest m hm
  refine ⟨_,h₁,h₂,h₃,h₄.trans ?_⟩
  exact (add_le_add le_rfl (hvan m hm).limsup_eq.le).trans (add_zero _).le

#print axioms corrected_laws
end KineticRiesz.Pro.MainC
