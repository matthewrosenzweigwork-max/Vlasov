module
public import KineticRiesz.Pro.MainCEndpoint
public import KineticRiesz.Impl.LaneC.PropGradientFinePairAux
public import KineticRiesz.Impl.LaneC.ShiftsJ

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

noncomputable def freePair (Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (t : ℝ) (p : Phase d × Phase d) (u : ℝ) := (flowAt Z u t p.1, flowAt Z u t p.2)

theorem n_inv_tendsto : Tendsto (fun n : ℕ => ((n:ℝ)-1)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x+1))] with n hn
  exact le_sub_iff_add_le.mpr hn

theorem fixed_path (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (ht : t ∈ Icc (0:ℝ) T) (hR : 0 < R) (hR1 : R ≤ 1)
    (hp : ∀ᶠ N in atTop, IsPairPath K χ f N R (max (t-h) 0) t (P N t))
    (z : Phase d × Phase d) {u : ℝ} (hu : u ∈ Icc (max (t-h) 0) t) :
    Tendsto (fun N => P N t z u) atTop (𝓝 (freePair Z t z u)) := by
  obtain ⟨L,_,hF,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hCK := kernelBounds_nonneg hd hKb
  let E := fun n : ℕ => ‖((n:ℝ)-1)⁻¹‖ * (CK * R ^ (-(1+s)))
  have hlim : Tendsto (fun n => E n * (t-u) * Real.exp (max 1 (L:ℝ) * (t-u))) atTop (𝓝 0) := by
    simpa only [E,norm_zero,zero_mul] using
      ((n_inv_tendsto.norm.mul_const (CK * R ^ (-(1+s)))).mul_const (t-u)).mul_const
        (Real.exp (max 1 (L:ℝ) * (t-u)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hp] with n hn
  have hsub : Icc (max (t-h) 0) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2
  have hY (v : ℝ) (hv : v ∈ Icc (max (t-h) 0) t) :=
    join_deriv (flowAt_hasDerivWithinAt hZ ht z.1 (hsub hv))
      (flowAt_hasDerivWithinAt hZ ht z.2 (hsub hv)) hsub
  have he (y : Pos d) : ‖((n:ℝ)-1)⁻¹ • KR K χ R y‖ ≤ E n := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_KR_le hd hs hKb hχ hR hR1 y) (norm_nonneg _)
  have hEq : P n t z t = freePair Z t z t :=
    (hn z).1.trans (Prod.ext (hZ _ z.1).1.symm (hZ _ z.2).1.symm)
  exact pair_displacement (fun v => vlasovForce K (f v))
    (fun v => ((n:ℝ)-1)⁻¹ • KR K χ R ((P n t z v).1.1 - (P n t z v).2.1))
    (fun v => ((n:ℝ)-1)⁻¹ • KR K χ R ((P n t z v).2.1 - (P n t z v).1.1))
    (fun v hv => hF v (hsub (Ioc_subset_Icc_self hv))) (hn z).2
    (fun _ _ => ⟨he _,he _⟩) hY hEq (by unfold E; positivity) u hu

#print axioms fixed_path
end KineticRiesz.Pro.MainC
