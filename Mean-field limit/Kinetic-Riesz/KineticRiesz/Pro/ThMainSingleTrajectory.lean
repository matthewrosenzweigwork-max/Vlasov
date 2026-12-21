module
public import KineticRiesz.Pro.ThMainSingleAcceleration

public import KineticRiesz.Pro.ThMainZeroTV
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

theorem single_trajectory (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < (d:ℝ)-1)
    (horb : orbitExcess d 0 s < 1/4)
    (hbump : BumpWith 0 h0 c h f) (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f)
    (hζ : IsCompCutoff s 0 h0 f Tst ζ)
    (hstop : ∃ K : Set (Pos d), ∃ δ : ℝ, IsCompact K ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
        SurvivalBound s h0 (1/2) 3 2 (3/2) K δ T Tst f ζ id (fun n => n^4) singleSide l γ) :
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => prodLaw f N {Z | ε ≤ avgPath s T Φ Z}) atTop (𝓝 0) := by

  have hT' := (ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst
  obtain ⟨K',δ',V,M,_,_,N₀,hK',hδ',_,_,hTC⟩ := LemEstTC2.compFlow_tc2 d 0 s hd hs hsd h0 hd horb
    (fun h => by omega) 4 0 (1/2) 3 2 (3/2) (2/3) (3/4) id singleSide
    (fun h => by omega) (fun _ _ => rfl) f c h hbump T hT' Tst hTT hTst ζ hζ
  obtain ⟨_,_,_,_,_,B,_,hB,_⟩ := LemEstCloseRef.ref_data hd hs hsd hbump hT' hΦ
  obtain ⟨ρ,hρ,C₁,D,hC₁,hD,h₁⟩ := tc15 hd hs hsd hd horb hbump hT.le hT' hΦ hK' hδ' (abs_nonneg M) V 1
  obtain ⟨K,δ,_,_,hstop'⟩ := hstop
  obtain ⟨l,γ,_,hl,hγ,Csp,C,hC,hsu⟩ := hstop' ρ hρ
  intro ε hε
  let e := fun N : ℕ => (N:ℝ)⁻¹ * |B|
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using (tendsto_inv_atTop_zero.comp hn).mul_const |B|
  obtain ⟨τ,hτ,hτ',hgap⟩ := threshold hε hD he T
  have hlim₁ := scaled_bound_small (nG := id) hn (κ := 0) (u := 3*l-ρ) (by linarith) hC₁
    (ENNReal.ofReal_ne_top (r := T)) hτ
  have hlim₀ := scaled_bound_small (nG := id) hn (κ := 0) (u := -γ)
    (by linarith) hC ENNReal.one_ne_top one_ne_zero
  have hlim := hlim₀.add hlim₁
  simp only [id,ENNReal.rpow_zero,zero_add,one_mul,div_one] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hsu,hgap,eventually_ge_atTop N₀,eventually_gt_atTop 0]
    with N hN hgN hn₀ hnN
  obtain ⟨Ψ,Y,S,acc,hΨ,hsurv,hS,hY,hsc,hlaw⟩ := hN
  have hTC' := hTC N hn₀ Ψ hΨ
  have ht' (t) (ht : t ∈ Icc (0:ℝ) T) : t ∈ Icc (0:ℝ) Tst :=
    ⟨ht.1,ht.2.trans hTT.le⟩
  have hh (t) (ht : t ∈ Icc (0:ℝ) T) (i) := (hTC' i).1 t (ht' t ht)
  let : IsProbabilityMeasure (densMeas f) := ⟨by
    rw [densMeas,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hbump.2.2.2.2.2.2⟩
  let : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  have hsize : (∑ i, ∏ k, singleSide N i k) = N := by simp
  have hder := hsurv
  obtain ⟨_,exc,_,_,_,_,hpath⟩ := hder
  refine le_trans (measure_mono (show {Z : Config d N | ε ≤ avgPath s T Φ Z} ⊆
    Sᶜ ∪ {x | x ∈ S ∧ ε ≤ repError N (singleSide N) T Φ (fun t => Y t x)} from ?_))
    ((measure_union_le _ _).trans (add_le_add hsc ?_))
  · intro x hx
    by_cases h : x ∈ S
    · exact Or.inr ⟨h,le_trans hx (survivor_error hs hsurv h (Φ := Φ)).le⟩
    exact Or.inl h
  refine h₁ l N N (singleSide N) Ψ (prodLaw f N) Y S acc (e N) τ ε hnN hsize
    (by unfold e; positivity) hτ hτ' hgN ?_ hY ?_
    (fun t ht i => (hh t ht i).2.2.1)
    (fun t ht i y => ((hh t ht i).2.1 y).trans (le_abs_self _))
    (fun t ht i y hy => (norm_snd_le y).trans ((hh t ht i).1 y hy).2)
    (fun t ht i y hy => ⟨((hh t ht i).1 y hy).1,fun j => Fin.elim0 j⟩)
    ?_ hlaw (fun x hx => (hpath x hx).2.1) ?_
  · intro j p hp'
    have htr := (LemEstTransport.compFlow_transport (by omega : 1 ≤ d) hs (by linarith)
      hbump hζ hΨ j (ht' p.1 hp'.1) p.2).continuousWithinAt
    exact htr.mono (prod_mono (Icc_subset_Icc_right hTT.le) subset_rfl)
  · obtain ⟨_,_,hreg⟩ := hΨ.regular
    exact fun t ht j => (hreg j t (ht' t ht)).1.continuous.measurable
  · intro i
    rw [weight_single,mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0)]
  · intro x hx i t ht
    have hν (j) := ((hTC' j).2 Φ hΦ t ht).2 rfl
    rw [(hpath x hx).2.2.1 i t ht]
    exact single_acceleration_bound hnN (singleSide N) exc (Y t x) i Ψ t hν (hB t ht)

#print axioms single_trajectory

end KineticRiesz.Pro.ThMain
