module
public import KineticRiesz.Pro.MainCJ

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

theorem reflected_kernel_bounds {s CK : ℝ} (hK : KernelBounds s CK K) :
    KernelBounds s CK (K ∘ (LinearIsometryEquiv.neg ℝ (E := Pos d))) := by
  intro j hj
  let L := LinearIsometryEquiv.neg ℝ (E := Pos d)
  constructor
  · intro y hy hy'
    rw [L.norm_iteratedFDeriv_comp_right]
    simpa only [L.norm_map] using
      (hK j hj).1 (L y) (by rwa [L.norm_map]) (by rwa [L.norm_map])
  · intro y hy
    rw [L.norm_iteratedFDeriv_comp_right]
    exact (hK j hj).2 (L y) (by rwa [L.norm_map])

theorem force_weight_reverse (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ z : Phase d,
      ∫⁻ x : Phase d, ENNReal.ofReal (shearWeight w t x) *
        ‖K (x.1-z.1) - vlasovForce K (f t) x.1‖ₑ ≤ D := by
  obtain ⟨D,hD,hK⟩ := kernel_weight_lintegral hd (reflected_kernel_bounds hKb)
    (one_add_lt_of_eqRange hr) hw
  obtain ⟨C,_,hF⟩ := enorm_force_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨M,_,hM⟩ := shearWeight_mass_le hw
  refine ⟨D + ENNReal.ofReal M * ENNReal.ofReal C,by finiteness,fun t ht z => ?_⟩
  let W := fun x => ENNReal.ofReal (shearWeight w t x)
  have hW : Measurable W := ((hw.2.1.continuous.measurable).comp
    ((measurable_fst.sub (measurable_snd.const_smul t)).prodMk measurable_snd)).ennreal_ofReal
  have hm : MeasurePreserving (fun q : Phase d => ((z.1 - q.1,q.2):Phase d)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_sub_left volume z.1).prod (MeasurePreserving.id volume)
  have hE : MeasurableEmbedding (fun q : Phase d => ((z.1 - q.1,q.2):Phase d)) :=
    ((Homeomorph.subLeft z.1).prodCongr (Homeomorph.refl (Pos d))).measurableEmbedding
  have hK' : ∫⁻ x : Phase d, W x * ‖K (x.1-z.1)‖ₑ ≤ D := by
    rw [← hm.lintegral_comp_emb hE]
    have eneg (q : Pos d) : LinearIsometryEquiv.neg ℝ q = -q := rfl
    simpa only [Function.comp_apply,eneg,sub_right_comm,
      sub_self,zero_sub,W] using hK t z.1
  refine le_trans (b := ∫⁻ x : Phase d, W x * ‖K (x.1-z.1)‖ₑ + W x * ENNReal.ofReal C) ?_ ?_
  · refine lintegral_mono fun x => ?_
    rw [← mul_add]
    exact mul_le_mul_right (enorm_sub_le.trans (add_le_add le_rfl (hF t ht _))) _
  have hKm := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hm' : Measurable (fun x : Phase d => W x * ‖K (x.1-z.1)‖ₑ) :=
    hW.mul (hKm.comp (measurable_fst.sub measurable_const)).enorm
  rw [lintegral_add_left hm',lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact add_le_add hK' (mul_le_mul_left (hM t) _)

#print axioms force_weight_reverse
end KineticRiesz.Pro.MainC
