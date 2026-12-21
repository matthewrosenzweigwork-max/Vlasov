module
public import KineticRiesz.Ext.KRTagMoment.Observe
public import KineticRiesz.Ext.KRTag.ImpulseCont
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

variable {d k : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
    {χ : Pos d → ℝ} {β : ℝ}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    {Kl : ℕ → Pos d → Pos d} {w f₀ : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem compare_J (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hχ : IsRadialCutoff χ) (hKl : IsSmoothTruncation K χ Kl)
    (a m : ℕ → ℕ) (i : Fin k) (n : ℕ) (hN : 2 ≤ k+n) (hl : a n ≤ m n)
    (Z : Config d (k+n))
    (hpair : SurvivesUniquelyOn (newtonField K) T Z → ∀ l : ℕ, labelLaw K χ f Zf β
      (fun u => particlePath (newtonField K) T Z (clampT T u)) (Fin.castAdd n i) l)
    (t : Icc (0:ℝ) T) :
    ‖JPath K K f T Z (Fin.castAdd n i) t - JPath K (Kl (a n)) f T Z (Fin.castAdd n i) t‖ₑ ≤
      retainedObservation K χ f Zf β (a n) (m n) (Fin.castAdd n i) Z t +
        totalCost K χ Kl f Zf β a m i n Z := by
  classical
  have hC := continuous_actual_force hd hK2 hs hKb hr hw hsol
  obtain ⟨L,hL⟩ := (hKl (a n)).2.1 0
  have hCt := continuous_cut_force hf hsol (hKl (a n)).1.continuous
    (B:=L) (fun y => by simpa only [norm_iteratedFDeriv_zero] using hL y)
  rw [JPath_apply hK2.continuousOn hC, JPath_apply (hKl _).1.continuous.continuousOn hCt]
  unfold J
  by_cases hz : SurvivesUniquelyOn (newtonField K) T Z
  case neg => simp only [ite_eq_right hz,sub_self,enorm_zero,zero_le]
  simp only [ite_eq_left hz]
  let j := Fin.castAdd n i
  let X := fun u => particlePath (newtonField K) T Z (clampT T u)
  let r := fun u => ENNReal.ofReal (smoothCost K χ Kl f T a i n (clampT T u) (X u))
  let q := fun u => ENNReal.ofReal (shortCost K χ f T m i n (clampT T u) (X u))
  let c := fun u => retainedObservation K χ f Zf β (a n) (m n) j Z (clampT T u)
  have hcl : Continuous (clampT T) := continuous_projIcc (h:=T.2)
  have hX : Continuous X := by
    have h := continuousOn_iff_continuous_domRestrict.mp
      (Impl.LaneE.Criterion.IsCFSolution.continuousOn hz.choose_spec.1)
    simp only [X,particlePath,dite_eq_left hz]
    exact h.comp hcl
  have hmr : Measurable r := ((smooth_meas hK2 hsol hχ hKl a i n).comp
    (hcl.measurable.prodMk hX.measurable)).ennreal_ofReal
  have hall := ShellLaw.sum (Finset.Ico (a n) (m n)) fun l _ =>
    averaged_label (hpair hz l)
  have he : c t = retainedObservation K χ f Zf β (a n) (m n) (Fin.castAdd n i) Z t := by
    simp only [c,j,show clampT T t = t from projIcc_val _ _]
  rw [← he]
  refine hall.bound (continuous_centeredForce hK2.continuousOn hC hz j)
    (continuous_centeredForce (hKl _).1.continuous.continuousOn hCt hz j)
    (q:=q) hmr (fun u => (cost_bounds K χ f Zf β (a n) (m n) j (clampT T u) (X u)).1)
    (fun u => (cost_bounds K χ f Zf β (a n) (m n) j (clampT T u) (X u)).2)
    (fun u => ?_) t.2
  have ht := force_telescope hχ hl (hsol.force_integrable _ (clampT T u).2) Kl hN (X u) j
  refine le_trans (congrArg (fun x => ‖x‖ₑ) ht).le ((enorm_add_le _ _).trans ?_)
  simp only [r,q,smoothCost,shortCost,ofReal_norm,averaged,j,le_refl]

#print axioms compare_J
end KineticRiesz.Pro.Tagged
