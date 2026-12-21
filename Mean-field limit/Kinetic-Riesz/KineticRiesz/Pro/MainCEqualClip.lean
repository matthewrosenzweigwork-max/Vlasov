module
public import KineticRiesz.Pro.MainCEqualCanon
public import KineticRiesz.Pro.MainCDeleteRaw
public import KineticRiesz.Pro.MainCMidMaterial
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

variable {LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

variable {Q' : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {h₀ C : ℝ} {Cp : ℝ → ℝ} {N₀ i : ℕ}

namespace Equal

variable {r₀ δ H α M : ℝ}

theorem mid_eq_pair_Y (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r₀) (hM : 0 < (M:ℝ)) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h)
    (P : ℝ × Phase d × Phase d → ℝ) (z : Config d N) :
    mid K χ ψ r₀ M δ H α r b h f a₀ Z Finset.univ (fun t p => P (t,p)) t z =
      (pairStatistic (N:=N) P + Mid.Y (N:=N) K χ ψ r₀ M δ H α r b f a₀ Z h) (t,z) := by
  rw [mid,Pi.add_apply,pairStatistic,ustat_nest]
  exact congrArg (_ + ·) (Mid.window_eq hd hK2 hs hKb hr hw hsol hZ hf₀ hχ
    hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh (fun u => 1-(t-u)/h) (by fun_prop) z)

theorem clip_loss_decompose (L S A B C : ℝ) :
    clipLoss L (A-B-C) S ≤ ‖C‖ₑ + (‖B‖ₑ + clipCostAt L S A) := by
  by_cases h : L < |S|
  · rw [clipLoss,ite_eq_left h,clipCostAt_eq,ite_eq_left h,mul_one,
      add_comm ‖C‖ₑ,add_comm ‖B‖ₑ]
    exact enorm_sub_le.trans (add_le_add enorm_sub_le le_rfl)
  · rw [clipLoss,ite_eq_right h]
    exact zero_le

theorem mid_clip_transfer (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {D : ℕ → Finset ℕ} {l : ℕ → ℝ}
    {W : ℕ → ℕ → ℝ → Phase d → Phase d → ℝ}
    {η : ℕ → ℕ → ℝ → ℝ} {S U : (N : ℕ) → ℕ → ℝ × Config d N → ℝ}
    (hW : ∀ N, ∀ n ∈ D N, Measurable (fun p : ℝ × Phase d × Phase d =>
      W N n (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2))
    (hS : ∀ N, ∀ n ∈ D N, ∀ t ∈ Icc (0:ℝ) T, ∀ z, S N n (t,z) = U N n (t,z))
    (hη : ∃ B : ℕ → ℝ≥0∞, Tendsto B atTop (𝓝 0) ∧
      ∀ N, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∑ n ∈ D N, ‖η N n t‖ₑ ≤ B N)
    (hw : Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ D N, ‖ustat (W N n t) z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0))
    (hclip : Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ D N, clipCostAt (l n) (S N n (t,z))
        (ustat (fluct (Kr K χ ((2:ℝ)^(-(n:ℝ)))) (f t)) z)
      ∂prodLaw (f t) N) atTop (𝓝 0)) :
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ D N, clipLoss (l n) (scaleForce K χ f (W N) (η N) n t z) (U N n (t,z))
      ∂prodLaw (f t) N) atTop (𝓝 0) := by
  obtain ⟨B,hB,hbound⟩ := hη
  have hB' : Tendsto (fun N => B N * ENNReal.ofReal (T:ℝ)) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.mul_const hB (Or.inr (ENNReal.ofReal_ne_top (r := (T:ℝ)))))
  have hl := hB'.add (hw.add hclip)
  rw [zero_add,zero_add] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun N => ?_)
  let A := fun t (z : Config d N) => ∑ n ∈ D N, ‖ustat (W N n t) z‖ₑ
  let C := fun t (z : Config d N) => ∑ n ∈ D N, clipCostAt (l n) (S N n (t,z))
    (ustat (fluct (Kr K χ ((2:ℝ)^(-(n:ℝ)))) (f t)) z)
  let π := fun t => (projIcc 0 (T:ℝ) T.2 t : ℝ)
  have ha : Measurable (fun p : ℝ × Config d N => A (π p.1) p.2) := by
    have hx (i : Fin N) : Measurable (fun p : ℝ × Config d N => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    refine Finset.measurable_sum _ fun n hn => ?_
    unfold ustat
    exact (measurable_const.mul (Finset.measurable_sum _ fun (r : Fin N × Fin N) _ =>
      (hW N n hn).comp (measurable_fst.prodMk ((hx r.1).prodMk (hx r.2))))).enorm
  have heT : ENNReal.ofReal (T : ℝ) = volume (Icc (0 : ℝ) T) := by rw [Real.volume_Icc,sub_zero]
  rw [← add_time_cost hsol hf₀ (U:=A) ha C,heT,← setLIntegral_const,← lintegral_add_left measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,hbound N] with t ht hb
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have : IsProbabilityMeasure (prodLaw (f t) N) := by unfold prodLaw; infer_instance
  have hB₀ : (∫⁻ _z, B N ∂prodLaw (f t) N) = B N := by simp
  rw [← hB₀,← lintegral_add_left measurable_const]
  refine lintegral_mono fun z => ?_
  refine le_trans ?_ (add_le_add hb le_rfl)
  unfold A C
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [hS N n hn t ht z]
  exact clip_loss_decompose _ _ _ _ _

#print axioms mid_eq_pair_Y
#print axioms mid_clip_transfer
end Equal
end KineticRiesz.Pro.MainC
