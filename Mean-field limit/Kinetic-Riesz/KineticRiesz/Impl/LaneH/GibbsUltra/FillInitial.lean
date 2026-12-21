module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillLabels
public import KineticRiesz.Frozen.LaneH.InitEntropyCond
public import KineticRiesz.LaneH.Observed
public import KineticRiesz.LaneG.FailureRestoreKL
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneF InformationTheory
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal
variable {d N k : ℕ}

theorem fillLaw_pi_symmetric {f : Phase d → ℝ} (hf : IsProbDensity f)
    {D : Phase d → Phase d} (hD : Measurable D)
    (Q : Measure (Config d N)) [IsFiniteMeasure Q] (hs : IsSymmetric Q) :
    IsSymmetric (fillLaw (prodLaw f N) (fun Z i => D (Z i)) Q) := by
  intro σ
  let e : Config d N ≃ᵐ Config d N :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Phase d) σ).symm
  let T : Config d N → Config d N := fun Z i => D (Z i)
  have hT : Measurable T := Measurable.of_eval fun i => hD.comp (measurable_pi_apply i)
  have he : ⇑e = (fun Z : Config d N => Z ∘ σ) := rfl
  have hE : T ∘ e = e ∘ T := rfl
  have hP := LaneE.prodLaw_isProbabilityMeasure hf N
  rw [← he,map_fillLaw_equiv _ _ e e hT hT hE,he,hs σ,LaneE.prodLaw_isSymmetric hf N σ]

theorem filled_marginal_KL_le {f : Phase d → ℝ} (hf : IsProbDensity f) (hk : k ≤ N)
    {D : Phase d → Phase d} (hD : Measurable D)
    (Q : Measure (Config d N)) [IsProbabilityMeasure Q] (hQ : Q ≪ prodLaw f N) :
    klDiv (margLE k hk (fillLaw (prodLaw f N) (fun Z i => D (Z i)) Q)) (prodLaw f k) ≤
      klDiv (margLE k hk Q) (prodLaw f k) := by
  let T : Config d k → Config d k := fun Z i => D (Z i)
  have hT : Measurable T := Measurable.of_eval fun i => hD.comp (measurable_pi_apply i)
  have hp := LaneE.prodLaw_isProbabilityMeasure hf k
  have hmq : IsProbabilityMeasure (margLE k hk Q) := by
    unfold margLE
    infer_instance
  have hmarg : Measurable (fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hk i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hAc := (hQ.map hmarg).map hT
  have hP : margLE k hk (prodLaw f N) = prodLaw f k := by
    have := LaneE.densMeas_isProbabilityMeasure hf
    exact KineticRiesz.Impl.LaneF.restore_margLE_pi (densMeas f) hk
  change (margLE k hk Q).map T ≪ (margLE k hk (prodLaw f N)).map T at hAc
  rw [hP] at hAc
  rw [margLE_fillLaw hk hD hf Q hQ,klDiv_fillLaw hT hAc]
  exact klDiv_map_le _ _ hT

/-- Fixed-block entropy convergence is inherited by all observation fills.
The observation may depend on the population size and need not be continuous
or close to the identity. -/
theorem fillLaw_initEntropy {f : Phase d → ℝ} (hf : IsProbDensity f)
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hQ : ∀ N, Q N ≪ prodLaw f N)
    (D : ℕ → Phase d → Phase d) (hD : ∀ N, Measurable (D N))
    (hI : InitEntropyCond f Q) :
    InitEntropyCond f (fun N => fillLaw (prodLaw f N) (fun Z i => D N (Z i)) (Q N)) := by
  intro k hk
  have HH (n : ℕ) :
      klDiv (marg k n (fillLaw (prodLaw f (k+n)) (fun Z i => D (k+n) (Z i)) (Q (k+n))))
          (prodLaw f k) ≤ klDiv (marg k n (Q (k+n))) (prodLaw f k) := by
    rw [← margLE_add_eq_marg,← margLE_add_eq_marg]
    exact filled_marginal_KL_le hf (Nat.le_add_right _ _) (hD _) (Q _) (hQ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hI k hk)
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall HH)

end KineticRiesz.Impl.LaneH.GibbsUltra
