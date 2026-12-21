module

public import KineticRiesz.Pro.ThMainZeroBound
public import KineticRiesz.Pro.ClassStopFinal
public import KineticRiesz.Pro.ThMainReduction
public import KineticRiesz.Impl.LaneA.LemEstCloseQ0
public import KineticRiesz.Pro.ClassSurvivalClose
public import KineticRiesz.Impl.LaneE.CriterionC4
public import KineticRiesz.Pro.ClassSurvival
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneA KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneA.ThClassPathMeas KineticRiesz.Impl.LaneE.Criterion
variable {β η lam A A' A'' R θ : ℝ} {nG m : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}
    {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClass
variable {c Tst : ℝ} {h : Phase d → ℝ} {ζ : Pos d → ℝ}

open KineticRiesz.Impl.LaneA.ThClassStab
variable {h0 : 2*0 ≤ d}
variable {Y : ℝ → Config d N → Config d N} {S : Set (Config d N)}
  {acc : ℝ → Config d N → Fin N → Pos d} {K : Set (Pos d)}
  {δ Csp : ℝ} {sd : Fin N → Fin 0 → ℕ} {m₀ : ℕ}

theorem single_row (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < (d:ℝ)-1)
    (hbump : BumpWith 0 h0 c h f) (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f)
    (hζ : IsCompCutoff s 0 h0 f Tst ζ)
    (hstop : ∃ K : Set (Pos d), ∃ δ : ℝ, IsCompact K ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
        SurvivalBound s h0 (1/2) 3 2 (3/2) K δ T Tst f ζ id (fun n => n^4) singleSide l γ)
    (ha : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => prodLaw f N {Z | ε ≤ avgPath s T Φ Z})
      atTop (𝓝 0)) :
    row s 0 f T hΦ (fun _ => prodDensity f) := by
  have hb : BumpForm 0 h0 f := ⟨c,h,hbump⟩
  obtain ⟨hf,hfc,hfs⟩ := bump_props hb
  obtain ⟨Φ',hΦ'⟩ := Impl.LaneE.TMax.exists_of_lt_rieszTMax hTst
  have he := LaneA.rieszCharSol_eqOn_of_bump hd hs hsd hbump hΦ
    (LaneA.rieszCharSol_mono hΦ' hTT.le)
  obtain ⟨N₀,hEq⟩ := LemEstCloseQ0.compDens_eq_push_of_q_eq_zero hd hs hsd rfl hbump
    hTst (hT.le.trans hTT.le) hΦ' hζ 4 0 (1/2) id singleSide
      (fun _ => ⟨_,singleFamily⟩) (fun _ _ => rfl)
  obtain ⟨K,δ,_,_,hstop⟩ := hstop
  obtain ⟨l,γ,hl,hl',hγ,Csp,C,hC,hstop⟩ := hstop 1 one_pos
  let r := fun N : ℕ => (N:ℝ≥0∞)^(-γ)*C
  have hr : Tendsto r atTop (𝓝 0) :=
    power_small (nG:=id) tendsto_natCast_atTop_atTop (neg_neg_of_pos hγ) hC

  have hgood : ∀ᶠ N in atTop, ∃ (Y : ℝ → Config d N → Config d N)
      (S : Set (Config d N)) (acc : ℝ → Config d N → Fin N → Pos d),
      survivors s h0 (1/2) 3 2 (3/2) K δ T Csp N (N^4) (singleSide N) Y S acc ∧
      MeasurableSet S ∧ Measurable (fun p : Config d N × ℝ => Y p.2 p.1) ∧
      prodLaw f N Sᶜ ≤ r N ∧ ∀ t : Icc (0:ℝ) T, ((prodLaw f N).restrict S).map (Y t) ≤
        (N:ℝ≥0∞)^(3*l) • Measure.pi (fun _ : Fin N => pushDensity f Φ t) := by
    filter_upwards [hstop,eventually_ge_atTop N₀] with N hN hn
    obtain ⟨Ψ,Y,S,acc,hΨ,hy,hS,hY,hr,hdom⟩ := hN
    refine ⟨Y,S,acc,hy,hS,hY,hr,fun t => ?_⟩
    refine le_trans (hdom t t.2) ?_
    have ht : (t:ℝ) ∈ Icc (0:ℝ) Tst := ⟨t.2.1,t.2.2.trans hTT.le⟩
    have hEq' (i) : densMeas (compDens f Ψ i t) = pushDensity f Φ t := by
      rw [hEq N hn Ψ hΨ i t ht,pushDensity,pushDensity,he t t.2]
    simp only [hEq']
    exact le_rfl
  refine iid_row hd hs hsd hb hΦ ha ?_ (fun _ => ?_)
  · refine track_supported hd hs hsd hf hfc.continuous hfs hT hΦ hr ?_ ha
    intro R hR
    filter_upwards [hgood] with N hN
    obtain ⟨Y,S,acc,hy,hS,hY,hb,hdom⟩ := hN
    exact ⟨S,hS,hb,survivor_bound hs hT hf hfc.continuous.measurable hΦ hR hy hS hY hdom⟩
  · refine tv_of_law hs hf hΦ (by positivity : 0 ≤ 3*l) hl' hr ?_
    filter_upwards [hgood] with N hN
    obtain ⟨Y,S,acc,hy,hS,hY,hb,hdom⟩ := hN
    intro t U hU
    exact (survivor_law hs hy hS hY (hdom t) U hU).trans (add_le_add hb le_rfl)

#print axioms single_row
