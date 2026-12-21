module
public import KineticRiesz.Pro.MainCFineCharge
public import KineticRiesz.Pro.MainCFineLag
public import KineticRiesz.Pro.MainCFineFubini
public import KineticRiesz.Pro.MainPErrMeas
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

open KineticRiesz.Impl.LaneE.Criterion

/-- Lag-dependent costs, retaining both orientations and arbitrary score
weights needed before integration over time. -/
def costsAt (K : Pos d → Pos d) (χ : Pos d → ℝ)
    (r₀ M δ e r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t p E : ℝ) (N : ℕ) : Prop :=
  ∀ u ∈ Icc (max (t-h) 0) t, u < t →
    HitCosts K χ r₀ M δ (alpha d e) r b h f a₀ Zf t u
      (coarseCost d p E r (alpha d e) N (t-u))
      (devCost d e M E r (alpha d e) N (t-u))
      (pushCost d h E r (alpha d e) N (t-u)) N

theorem total_rate
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) {e : ℝ} (hαs : 1+s ≤ alpha d e) :
    ∃ L : ℝ, 0 ≤ L ∧
    ∀ (r₀ M δ r b h p E t : ℝ) (N : ℕ), 0 < r₀ → 0 < M → r ∈ Ioc (0:ℝ) (1/2) →
    b ∈ Ioc (0:ℝ) 1 → h ∈ Ioc (0:ℝ) 1 → 0 ≤ E → t ∈ Icc (0:ℝ) T → 2 ≤ N →
    costsAt K χ r₀ M δ e r b h f a₀ Zf t p E N →
    ∫⁻ z, ‖totalError K χ ψ r₀ M δ (alpha d e) r b h f a₀ Zf t z‖ₑ ∂prodLaw (f t) N ≤
      ENNReal.ofReal (L * E * posRate d e h M p N r) := by
  obtain ⟨C,Cq,hC,hq,herr⟩ := err_major hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hχ hαs
  refine ⟨200*C*(Cq+1),by positivity,?_⟩
  intro r₀ M δ r b h p E t N hr₀ hM hrr hb hh hE ht hN hcost
  have hrpos := hrr.1
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have : IsProbabilityMeasure (prodLaw (f t) N) := by unfold prodLaw; infer_instance
  have hl := lag_cost (p := p) (d := d) (e := e) (by linarith) hrr hh ht.1 hM hn hC hq hE
  rw [show 200*C*(Cq+1)*E = 200*C*E*(Cq+1) by ring]
  refine le_trans ?_ hl
  refine total_lintegral hN hh.1 ht _ ?_ ?_
  · intro i j
    exact err_meas (U := fun p : Config d N × ℝ => (projIcc 0 (T:ℝ) T.2 p.2 : ℝ)) (Z := Prod.fst)
      hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ (alpha d e) h ht i j
      ((continuous_subtype_val.comp ((continuous_projIcc (h := T.2)).comp continuous_snd)).measurable)
      measurable_fst (fun p => (projIcc 0 (T:ℝ) T.2 p.2).2)
  · intro u hu hut i j hij
    have hτ := sub_pos.mpr hut
    have hu' : u ∈ Icc (0:ℝ) t := ⟨(le_max_right _ _).trans hu.1,hu.2⟩
    have hpt := point_cost hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hrpos hb.1 ht hu'
      hij (hC := hC) (hq := hq) (hcost := hcost u hu hut)
      (by unfold coarseCost; positivity) (by unfold devCost; positivity) (by unfold pushCost; positivity)
    refine le_trans (lintegral_mono fun z => ?_) hpt.bd
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (herr r₀ M δ h r ⟨hrpos,by linarith [hrr.2]⟩ b hb t ht u hu' N i j z)

#print axioms total_rate
end Fine
end KineticRiesz.Pro.MainC
