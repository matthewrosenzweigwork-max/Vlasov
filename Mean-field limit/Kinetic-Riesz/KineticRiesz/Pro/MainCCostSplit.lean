module
public import KineticRiesz.Pro.MainCJointCost

/-! Split scaleResidual at c₁. The near tail and the two costs above c₁
can be integrated separately, even without any time regularity of the
scalar on the lower ranges. -/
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


variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ} {i N₀ : ℕ}

theorem ustat_on_slab (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)

    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)

    {k : Pos d → Pos d} (hk : Measurable k) (N : ℕ) :
    Measurable (fun p : ℝ × Config d N => ustat (fluct k (f (projIcc 0 (T:ℝ) T.2 p.1))) p.2) := by
  have hm := fluct_meas_on_slab hd hK2 hs hKb hr hw hf₀ hsol hZ hk
  have hx (i : Fin N) : Measurable (fun p : ℝ × Config d N => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  unfold ustat
  exact measurable_const.mul (Finset.measurable_sum _ fun r _ =>
    hm.comp (measurable_fst.prodMk ((hx r.1).prodMk (hx r.2))))

noncomputable def keptCost (K : Pos d → Pos d) (D : Finset ℕ) (l : ℕ → ℝ)
    (S : ℕ → ℝ × Config d N → ℝ) (V : ℕ → ℝ → Config d N → ℝ)
    (t : ℝ) (z : Config d N) :=
  ∑ n ∈ D, ENNReal.ofReal (|V n t z - material K (S n) t z| +
    if l n < |S n (t,z)| then |V n t z| else 0)

theorem scaleResidual_split (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)

    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)

    (hχ : IsRadialCutoff χ) (hc : c₁ ≤ c₂)
    (W : ℕ → ℝ → Phase d → Phase d → ℝ) (μ : ℕ → ℝ → ℝ)
    (l : ℕ → ℝ) (S : ℕ → ℝ × Config d N → ℝ) (M : ℝ)
    (hμ : ∀ t ∈ Icc (0:ℝ) T, |∑ n ∈ kept i N₀ N c₂, μ n t| ≤ M)
    (hz : ∀ n ∈ kept i N₀ N c₂ \ kept i N₀ N c₁, W n = 0 ∧ μ n = 0)
    (hS : ∀ n ∈ kept i N₀ N c₂ \ kept i N₀ N c₁,
      LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (S n)) :
    let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
    let D := kept i N₀ N c₂ \ kept i N₀ N c₁
    let k := endpoint i N₀ N c₂
    let V := scaleForce (N := N) K χ f W μ
    let U := fun n t => ustat (N := N) (fluct (Kr K χ (r n)) (f t))
    (∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, scaleResidual K f (kept i N₀ N c₂) l S V
      (finiteKernel K χ f i k W) M t z ∂prodLaw (f t) N) ≤
    (∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, ‖ustat (fluct (near K χ (r k)) (f t)) z‖ₑ ∂prodLaw (f t) N) +
    ((∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, ∑ n ∈ D,
      ‖U n t z - material K (S n) t z‖ₑ ∂prodLaw (f t) N) +
    ((∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, ∑ n ∈ D,
      clipCostAt (l n) (S n (t,z)) (U n t z) ∂prodLaw (f t) N) +
    (∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, keptCost K (kept i N₀ N c₁) l S V t z ∂prodLaw (f t) N))) := by
  intro r D k V U
  let π := fun t : ℝ => (projIcc 0 (T:ℝ) T.2 t : ℝ)
  let A := fun t (z : Config d N) => ‖ustat (fluct (near K χ (r k)) (f t)) z‖ₑ
  let E := fun t z => ∑ n ∈ D, ‖U n t z - material K (S n) t z‖ₑ
  let B := fun t z => ∑ n ∈ D, clipCostAt (l n) (S n (t,z)) (U n t z)
  let L := keptCost K (kept i N₀ N c₁) l S V
  have hA : Measurable (fun p : ℝ × Config d N => A (π p.1) p.2) :=
    (ustat_on_slab hd hK2 hs hKb hr hw hf₀ hsol hZ
      (measurable_near (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn) hχ (r k)) N).enorm
  have hU (n : ℕ) : Measurable (fun p : ℝ × Config d N => U n (π p.1) p.2) :=
    ustat_on_slab hd hK2 hs hKb hr hw hf₀ hsol hZ
      (Kr_continuous hχ hK2.continuousOn (show 0 < r n by unfold r; positivity)).measurable N
  have hπ : Continuous (fun p : ℝ × Config d N => (π p.1,p.2)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hE : Measurable (fun p : ℝ × Config d N => E (π p.1) p.2) := by
    refine Finset.measurable_sum _ fun n hn => ?_
    have hM : Measurable (fun p : ℝ × Config d N => material K (S n) (π p.1) p.2) :=
      (measurable_fderiv_apply_field (S n) (measurable_pairField ((N:ℝ)-1)⁻¹ hK2)).comp hπ.measurable
    exact ((hU n).sub hM).enorm
  have hB : Measurable (fun p : ℝ × Config d N => B (π p.1) p.2) := by
    refine Finset.measurable_sum _ fun n hn => ?_
    have hm : Measurable (fun p : ℝ × Config d N => S n (π p.1,p.2)) :=
      ((hS n hn).continuousOn.comp_continuous hπ (fun p => ⟨(projIcc 0 (T:ℝ) T.2 p.1).2,mem_univ _⟩)).measurable
    simp only [clipCostAt_eq]
    exact (hU n).enorm.mul (Measurable.ite (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp hm)) measurable_const measurable_const)
  rw [← add_time_cost hsol hf₀ (U := B) hB L,
    ← add_time_cost hsol hf₀ (U := E) hE (fun t z => B t z + L t z),
    ← add_time_cost hsol hf₀ (U := A) hA (fun t z => E t z + (B t z + L t z))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine lintegral_mono fun z => ?_
  unfold scaleResidual residual
  refine add_le_add ?_ ?_
  · have h := unmatched_eq hsol hχ ht (endpoint_ge i N₀ N c₂) W μ z
    unfold A
    rw [Real.enorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [kept,V,k]
    rw [h]
    exact sub_le_iff_le_add.mpr ((abs_add_le _ _).trans (add_le_add le_rfl (hμ t ht)))
  · rw [← Finset.sum_sdiff (kept_mono hc : kept i N₀ N c₁ ⊆ kept i N₀ N c₂), ← add_assoc]
    refine add_le_add ?_ le_rfl
    unfold E B
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hv : V n t z = U n t z := by
      simp [V,U,scaleForce,(hz n hn).1,(hz n hn).2,ustat,r]
    dsimp only
    rw [hv,Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_add_le

#print axioms scaleResidual_split
end KineticRiesz.Pro.MainC
