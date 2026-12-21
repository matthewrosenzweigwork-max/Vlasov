module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillRoundCost
public import KineticRiesz.Impl.LaneH.GibbsUltra.RestoreFilledEnergy
public import KineticRiesz.Impl.LaneH.GibbsUltra.PotBound
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory ProbabilityTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneG
open KineticRiesz.Pro.Round KineticRiesz.Pro.Round.Recovery KineticRiesz.LaneG.Scaling
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb
open KineticRiesz.Impl.LaneG.Round KineticRiesz.Impl.LaneC.FailIII InformationTheory
open scoped ENNReal
variable {d N : ℕ}
variable {s lam a b c η u V W₀ R r K U : ℝ}
variable {D : FailData d} {E : ℕ → ℕ → ℝ}
variable {Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}

theorem particlePotential_integrable_prodLaw {f : Phase d → ℝ} (hf : IsProbDensity f)
    (hs : 0 < s) (hW : ModEnergyWellDefined s f) (N : ℕ) :
    Integrable (particlePotential (d := d) (N := N) s) (prodLaw f N) :=
  (integrable_finsetSum _ fun _p hp => (V_pair_prodLaw hs hf hW (Finset.mem_filter.1 hp).2.ne).1).const_mul _

theorem filledPotential_of_pair {f : Phase d → ℝ} (hf : IsProbDensity f)
    (hs : 0 < s) (hW : ModEnergyWellDefined s f) (hN : 2 ≤ N)
    (P : Measure (Config d N)) [IsProbabilityMeasure P] (hP : IsSymmetric P)
    {D₀ : Phase d → Phase d} (hD : Measurable D₀)
    {C : ℝ≥0∞} (hdom : P ≤ C • prodLaw f N) (hC : C ≠ ∞)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hPair : ∫ Z, Vpair s Z ∂margLE 2 hN (fillLaw (prodLaw f N) (fun Z i => D₀ (Z i)) P) ≤
      potI s f + ε) :
    ∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw (prodLaw f N) (fun Z i => D₀ (Z i)) P ≤
      ENNReal.ofReal (potI s f / 2 + ε/2) := by
  let Q := fillLaw (prodLaw f N) (fun Z i => D₀ (Z i)) P
  have hSym : IsSymmetric Q := fillLaw_pi_symmetric hf hD P hP
  have hT : Measurable (fun Z : Config d N => fun i => D₀ (Z i)) :=
    Measurable.of_eval fun i => hD.comp (measurable_pi_apply i)
  have hPr := LaneE.prodLaw_isProbabilityMeasure hf N
  have Hf : Integrable (particlePotential (N := N) s) Q :=
    fillLaw_integrable_of_le_smul hT hdom hC (particlePotential_integrable_prodLaw hf hs hW _)
  have hV : Measurable (fun p : Phase d × Phase d => rieszPotential s (p.1.1-p.2.1)) :=
    (Impl.LaneF.restore_measurable_rieszPotential _).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hI (i j : Fin N) (hij : i < j) :
      Integrable (fun Z : Config d N => rieszPotential s ((Z i).1-(Z j).1)) Q :=
    fillLaw_integrable_of_le_smul hT hdom hC (V_pair_prodLaw hs hf hW hij.ne).1
  have hE : (∫ Z, particlePotential s Z ∂Q) =
      (((N:ℝ)-1)/(2*(N:ℝ))) * (∫ Z, Vpair s Z ∂margLE 2 hN Q) :=
    pair_expectation hN hSym hV hI
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hC0 : 0 ≤ ((N:ℝ)-1)/(2*(N:ℝ)) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ N))) (by positivity)
  have hC1 : ((N:ℝ)-1)/(2*(N:ℝ)) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal Hf (ae_of_all _ (particlePotential_nonneg hs)),hE]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (((N:ℝ)-1)/(2*(N:ℝ))) * (potI s f + ε) := mul_le_mul_of_nonneg_left hPair hC0
    _ ≤ (1/2) * (potI s f + ε) :=
      mul_le_mul_of_nonneg_right hC1 (add_nonneg (potI_nonneg hs hf.1) hε)
    _ = _ := by ring

/-- Original position-rounded laws attain the actual normalized interaction
upper bound at every stage, simultaneously for every fixed set of rounded
coordinates. -/
theorem setup_fill_roundPotential (T : Setup D s lam a b c η u E V W₀ R r K U Y)
    (hg : GoodDom (failF D s) (fun j n => mixed D s lam (stepH a (2*n)) j
      (event D j a b c u (E j) V W₀ n) (Y j n)))
    {A : ℝ} (hA : 0 < A) (q : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    let F := pushDens (phaseScale d hA.ne' hA.ne') (failF D s)
    let H := fun (I : Finset (Fin d)) j n =>
      fillLaw (prodLaw F (2*n)) (fun Z i => roundX I (q n) (Z i))
        ((raw D s lam a b c u E V W₀ Y j n).map (scaleMap A A))
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ I,
      ∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂H I j n ≤ ENNReal.ofReal (potI s F / 2 + ε) := by
  intro F H
  have hfc := isCcProbDensity_failF T.H.hd T.hD
  have hf := isCcProbDensity_f₀ hA hfc
  have hF := isProbDensity_of_isCcProbDensity hf
  obtain ⟨M,hM⟩ := spatialDensity_bounded hf.1.continuous hf.2.1
  have hW := modEnergyWellDefined_of_bounded T.H.hs T.H.hsd hF hf.1.continuous.measurable hM
  have hWP : Integrable (Vpair s) (prodLaw F 2) :=
    (V_pair_prodLaw T.H.hs hF hW (show (0 : Fin 2) ≠ 1 by decide)).1
  have hp' (I : Finset (Fin d)) := setup_fill_round_pair_cost T hg hA I q hWP (2*ε) (by positivity)
  have hp  := (eventually_all.2 hp' :
    ∀ᶠ j in atTop, ∀ I : Finset (Fin d), ∀ᶠ n in atTop, ∀ h : 2 ≤ 2*n,
      Integrable (Vpair s) (margLE 2 h (H I j n)) ∧
      (∫ Z, Vpair s Z ∂margLE 2 h (H I j n)) ≤ (∫ Z, Vpair s Z ∂prodLaw F 2) + 2*ε)
  filter_upwards [hp,T.hS,T.hprob] with j hpj hSj hPj
  filter_upwards [eventually_all.2 hpj,hSj,hPj,eventually_ge_atTop (1:ℕ)] with n hn hS hP hN I
  have hNN : 2 ≤ 2*n := by omega
  let P := raw D s lam a b c u E V W₀ Y j n
  have : IsProbabilityMeasure P := hP
  have hsp : IsSymmetric P := isSymmetric_roundLawGen _ _ _ _ _ _
  let S := P.map (scaleMap A A)
  have : IsProbabilityMeasure S :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scaleMap A A).aemeasurable).mpr hP
  obtain ⟨g,_,⟨C,hC⟩,hEq⟩ := hS
  have hPb : P ≤ ENNReal.ofReal C • prodLaw (failF D s) (2*n) := by
    change P = _ at hEq
    rw [hEq,← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun Z => ENNReal.ofReal_le_ofReal (hC Z).2)
  have hSb : S ≤ ENNReal.ofReal C • prodLaw F (2*n) := by
    have h := Measure.map_mono hPb (measurable_scaleMap A A)
    rw [Measure.map_smul _ (measurable_scaleMap A A).aemeasurable,
      prodLaw_map_scaleMap hfc.1.continuous.measurable _ hA.ne' hA.ne'] at h
    exact h
  have ht := (hn I hNN).2
  rw [show (∫ Z, Vpair s Z ∂prodLaw F 2) = potI s F from
    (V_pair_prodLaw T.H.hs hF hW (show (0 : Fin 2) ≠ 1 by decide)).2] at ht
  have hh := filledPotential_of_pair hF T.H.hs hW hNN S (isSymmetric_map_scaleMap hsp)
    (measurable_roundX I (q n)) hSb ENNReal.ofReal_ne_top (2*ε) (by positivity) ht
  rwa [show 2*ε/2 = ε by ring] at hh

end KineticRiesz.Impl.LaneH.GibbsUltra
