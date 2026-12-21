module
public import KineticRiesz.Pro.MainPVariation
public import KineticRiesz.Impl.LaneC.PropGradientPairs
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine
open KineticRiesz.Impl.LaneC.PropGradientAux

theorem slope_le {g : ℝ → Pos d} {v : Pos d} {A : ℝ}
    (hg : HasDerivAt g v 1) (hl : ∀ᶠ x in 𝓝 (1:ℝ), ‖g x - g 1‖ ≤ A * |x-1|) :
    ‖v‖ ≤ A := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hg).norm ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hl] with x hx h
  have hp : 0 < |x-1| := abs_pos.mpr (sub_ne_zero.mpr (show x ≠ 1 from hx))
  rw [slope_def_module,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ hp,mul_comm]
  exact h

theorem st_bounds (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) T,
      ∀ u ∈ Icc (0:ℝ) T, ∀ N : ℕ, ∀ i : Fin N, ∀ z : Config d N, ∀ v : Fin N → Pos d,
        ‖st ψ b a₀ f Zf i t u z‖ ≤ C * (aAt a₀ Zf t (z i) + b)⁻¹ ∧
        ‖fderiv ℝ (st ψ b a₀ f Zf i t u) z (stepV v)‖ ≤
          C * (aAt a₀ Zf t (z i) + b)⁻¹ ^ 2 * ‖v i‖ := by
  obtain ⟨Cs,hs'⟩ := scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨Cl,hl⟩ := regScore_local_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨hD,_,_,L,hL⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  let C := |Cs| + |Cl| * |L|
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro b hb t ht u hu N i z v
  have hσ := add_pos_of_nonneg_of_pos (ha₀.2.1 (Zf ⟨0,left_mem_Icc.mpr T.2⟩
    (projIcc _ _ T.2 t) (z i))).1 hb.1
  have hproj : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 hu)
  let V : ℝ → Phase d := fun x => z i+(x-1) • ((0:Pos d),v i)
  let Φ := flowAt Zf u t
  have hL' (x : ℝ) : ‖Φ (V x) - Φ (z i)‖ ≤ |L| * (|x-1| * ‖v i‖) := by
    have hx := norm_sub_le_of_fderiv_bound (fun y => (hD u t y).differentiableAt)
      (fun y => (hL _ _ _).trans (le_abs_self L)) (V x) (z i)
    simpa only [V,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,Prod.norm_def,norm_zero,
      max_eq_right (norm_nonneg _)] using hx
  constructor
  · have h1 := (hs' b hb u hu).2.1 (Φ (z i))
    change _ ≤ Cs * (aAt a₀ Zf u (flowAt Zf u t (z i)) + b)⁻¹ at h1
    rw [aAt_flowAt hd hs hK2 hKb hr hw hsol hZ hu ht] at h1
    simp only [st,score,hproj]
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity))) (inv_nonneg.mpr hσ.le))
  by_cases hdif : DifferentiableAt ℝ (st ψ b a₀ f Zf i t u) z
  · refine slope_le (direction hdif (stepV v)) ?_
    have hevent : ∀ᶠ x : ℝ in 𝓝 (1:ℝ), |L| * (|x-1| * ‖v i‖) < b :=
      (show Continuous fun x : ℝ => |L| * (|x-1| * ‖v i‖) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using hb.1))
    filter_upwards [hevent] with x hx
    have h1 := (hl b hb u hu (Φ (z i)) (Φ (V x)) ((hL' x).trans hx.le)).1
    change _ ≤ Cl * (aAt a₀ Zf u (flowAt Zf u t (z i)) + b)⁻¹ ^ 2 * _ at h1
    rw [aAt_flowAt hd hs hK2 hKb hr hw hsol hZ hu ht] at h1
    simp only [st,score,hproj,sub_self,zero_smul,add_zero]
    refine h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
      (hL' x) (norm_nonneg _) (by positivity)).trans ?_)
    unfold C
    rw [add_mul,add_mul,add_mul]
    exact le_add_of_nonneg_of_le (by positivity) (by apply le_of_eq; ring)
  rw [fderiv_zero_of_not_differentiableAt hdif]
  simp only [ContinuousLinearMap.zero_apply,norm_zero]
  positivity

#print axioms st_bounds
end Fine
end KineticRiesz.Pro.MainC
