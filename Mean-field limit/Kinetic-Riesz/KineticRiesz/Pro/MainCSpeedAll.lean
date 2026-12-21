module
public import KineticRiesz.Pro.MainCSpeed
public import KineticRiesz.Pro.MainCDeletedMoment

/-! Equation allmom, including all deleted subconfigurations in the
velocity-window range. The characteristic scale choices are kept unchanged. -/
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

theorem speed_allmom (hd : 2 ≤ d) (hd3 : 3 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ)

    {j : ℕ} (hj : Even j) (hj' : 2 ≤ j) :
    ∃ H > 0, ∀ h₀ ∈ Ioc (0:ℝ) H,
    ∃ Cj : ℝ, 0 < Cj ∧ ∀ {N : ℕ} {r R : ℝ} {C₀ : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
      2 ≤ N → (N:ℝ)^(-c₁) ≤ r →
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R (bb d e κ N r) (lam d e κ N r)
        (h₀ * r^a') C₀ Cp Q →
      let U := B K χ ψ f (aAt a₀ Z) r (bb d e κ N r) (lam d e κ N r) (h₀ * r^a')
        true Q
      let V := project (fun t => densMeas (f t)) U
      ∀ t ∈ Icc (0:ℝ) T,
      let μ := densMeas (f t)
      let S := fun x y => V (t,x,y)
  
      ∀ I : Finset (Fin N),
      eLpNorm (fun z : Config d N => pairAggr I (fun i k => S (z i) (z k))) j
        (prodLaw (f t) N) ≤ ENNReal.ofReal (Cj * r^(2*ξ)) := by
  obtain ⟨D,hD⟩ := deleted_moment (d := d) j hj hj'
  obtain ⟨CF,C,_,hc⟩ := pair_core_bounds hd hs hK2 hKb hr hw hf₀ ha₀ hT hχ hψ hsol hZ
  obtain ⟨_,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  let H : ℝ := 1 / (32*((CF:ℝ)+1))
  have hH : 0 < H := by unfold H; positivity
  refine ⟨H,hH,?_⟩
  intro h₀ hh
  have hh₀ := hh.1
  let W := rootCost C h₀
  have hW : 0 ≤ W := rootCost_nonneg
  refine ⟨max 1 (|D| * (W+2*W+4*|C|)), by positivity, ?_⟩
  intro N r R C₀ Cp Q hN hNr hQ U V t ht μ S I
  have hμ : IsProbabilityMeasure (densMeas (f t)) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  obtain ⟨hU,_,_⟩ := projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr
    (hQ.hl.trans_le hQ.hlb) hN hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl
    true hQ.path
  have hr' := hQ.hr

  let h := h₀ * r^a'
  have hsmall : ((CF:ℝ) + 2 * (((N:ℝ)-1)⁻¹ * (0:ℝ≥0))) * h^2 ≤ 1/32 := by
    simp only [NNReal.coe_zero,mul_zero,add_zero]
    have he : h ≤ 1 / (32*((CF:ℝ)+1)) :=
      (mul_le_of_le_one_right hh.1.le
        (Real.rpow_le_one hQ.hr.le (hQ.hr1.trans (by norm_num)) hpow.ha.le)).trans hh.2
    rw [le_div_iff₀ (by positivity)] at he
    have he' : h^2 ≤ h := pow_le_of_le_one hQ.hh.le (hQ.hh1.trans (by norm_num)) (by decide)
    nlinarith [mul_le_mul_of_nonneg_left he' CF.2,show 0 < h from hQ.hh]
  have hLR : LipschitzWith 0 (KR K χ R) := by
    have he : KR K χ R = fun _ => 0 := by
      funext x
      simp [KR,show d ≠ 2 by omega]
    rw [he]; exact LipschitzWith.const _
  obtain ⟨hB,hrw,hsp⟩ := hc (cutoff := true) (e := e)
    (by linarith [hpow.hα]) hN hQ.hr hQ.hr1 hQ.hh (hQ.hh1.trans (by norm_num))
    (le_max_right (t-h) 0) (max_le (sub_le_self _ hQ.hh.le) ht.1)
    (sub_le_comm.mpr (le_max_left _ _)) ht.2 hQ.hl hQ.hlb hQ.hb1 hLR hsmall (E:=0)
    (by intro y; simp [KR,show d ≠ 2 by omega]) (by simpa using hQ.hl.le) (hQ.path t ht)
  obtain ⟨hcen,h₂,hrow,hsup⟩ := speed_moment_costs (C:=C) hQ ht hU
    (fun x => ((hG t ht).2.1.2.1 x).1) ((le_add_right le_rfl).trans hB) hrw hsp
  obtain ⟨h₁,h₂',h₃⟩ := speed_costs hN hpow hh₀ hr' (hQ.hr1.trans (by norm_num)) hNr C
  have h₂W := h₂.trans (ENNReal.ofReal_le_ofReal h₁)
  refine (hD N hN I μ S hcen).trans ?_
  have hrow' := mul_le_mul_right hrow (ENNReal.ofReal ((N:ℝ)^(-(1/2:ℝ))))
  have hsup' := mul_le_mul_right hsup (ENNReal.ofReal ((N:ℝ)⁻¹))
  rw [← ENNReal.ofReal_mul (by positivity)] at hrow' hsup'
  refine (mul_le_mul (ENNReal.ofReal_le_ofReal (le_abs_self D))
    (add_le_add (add_le_add h₂W (hrow'.trans (ENNReal.ofReal_le_ofReal h₂')))
      (hsup'.trans (ENNReal.ofReal_le_ofReal h₃))) zero_le zero_le).trans ?_
  change ENNReal.ofReal |D| * (ENNReal.ofReal (W * r^(2*ξ)) +
    ENNReal.ofReal (2 * W * r^(2*ξ)) + ENNReal.ofReal (4 * |C| * r^(2*ξ))) ≤ _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  simp only [← add_mul,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms speed_allmom
end KineticRiesz.Pro.MainC
