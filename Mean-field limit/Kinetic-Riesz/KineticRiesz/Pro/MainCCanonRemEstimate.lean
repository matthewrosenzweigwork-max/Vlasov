module
public import KineticRiesz.Pro.MainCCanonRemCost
public import KineticRiesz.Pro.MainCCanonRemNorm
public import KineticRiesz.Pro.MainCCanonRemPairEstimate
public import KineticRiesz.Pro.MainCCanonRemPosEstimate
public import KineticRiesz.Pro.MainCCanonRemTriple
public import KineticRiesz.Pro.MainCSameOrder

/-! The actual second-range projection error, prior to dyadic summation. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux
variable {R l e c₀ C : ℝ} {Cp : ℝ → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem projection_diag_meas (W : Phase d → Phase d → Phase d → ℝ)
    (h : Measurable fun p : Phase d × Phase d × Phase d => W p.1 p.2.1 p.2.2) :
    Measurable (Function.uncurry (fun x y => W x y y)) :=
  h.comp (show Measurable (fun q : Phase d × Phase d => (q.1,q.2,q.2)) from
    measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))

attribute [local irreducible] posAccel scoreAccel midR H pairBScoreDeriv flowAt

theorem projection_estimate (hd3 : 3 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hα : 1+s ≤ alpha d e)
    (hg : SameGap d (alpha d e) δ)
    {p : ℝ} (hp : p ∈ Ioo (1:ℝ) 2) (hpd : (1+s)*p < d) :
    ∃ L : ProjectionConstants, ∃ hbar > (0:ℝ),
      ∀ {N : ℕ} {c₀ r R b l h C : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
      2 ≤ N → WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r R b l h C Cp Q →
      r < (N:ℝ)^(-c₀) → h ≤ hbar →
      let ν := fun t => densMeas (f t)
      let U := B K χ ψ f (aAt a₀ Zf) r b l h (inRange1 N c₀ r) Q
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
        let G := H K f (project ν U) t
        eLpNorm (fun Z : Config d N => tripleStatistic (remainder (ν t) G) Z -
          midR K χ ψ r b h f a₀ Zf t Z) 1 (prodLaw (f t) N) ≤
        projectionCost d N p e δ r b h C Cp L := by
  have hd : 2 ≤ d := by omega
  have hd' : d ≠ 2 := by omega
  obtain ⟨A,B',_,_,htp⟩ := score_triple_estimate hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hp hpd
  obtain ⟨S,M,h₁,_,_,hh₁,hsp⟩ := score_pair_estimate hd' hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
    hχ hψ hα hp hpd
  obtain ⟨J,_,hjp⟩ := J_estimate hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
  obtain ⟨P,W,_,_,hpp⟩ := pos_mid_estimate hd' hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hα hp hpd
  obtain ⟨D,_,h₂,hh₂,hdp⟩ := pos_diag hd3 hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hα hg
  refine ⟨⟨A,B',S,M,J,P,W,D⟩,min h₁ h₂,lt_min hh₁ hh₂,?_⟩
  intro N c₀ r R b l h C Cp Q hN hQ hrN hh ν U
  have hb := hQ.hl.trans_le hQ.hlb
  obtain ⟨hJ,hJe⟩ := hjp hN hQ
  have hsplit := midR_projected_split hd' hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hN hQ hrN
  have he : inRange1 N c₀ r = false := by simp [inRange1,not_le.mpr hrN]
  have hu : U = B K χ ψ f (aAt a₀ Zf) r b l h false Q := by unfold U; rw [he]
  filter_upwards [ae_restrict_mem measurableSet_Icc,hsplit,hJe,hpp hN hQ hrN] with t ht hsplit' heq hpos
  intro G
  have : IsProbabilityMeasure (ν t) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  let Z := posAccel K χ ψ r b h f a₀ Zf t
  let V := scoreAccel K f (pairBScoreDeriv K χ ψ f (aAt a₀ Zf) r b h (max (t-h) 0) t (Q t)) t
  have hmeas := rem_pos_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb hQ.hh ht
  have hm := projection_diag_meas Z hmeas
  have hscore := hsp hN hQ hrN (le_min_iff.mp hh).1 t ht
  have htri := (htp hN hQ hrN t ht).2.2
  have hdiag := hdp r ⟨hQ.hr,hQ.hr1⟩ b ⟨hb,hQ.hb1⟩ h ⟨hQ.hh,(le_min_iff.mp hh).2⟩ t ht
  have hactual : ∀ᵐ X ∂prodLaw (f t) N,
      tripleStatistic (remainder (ν t) G) X - midR K χ ψ r b h f a₀ Zf t X =
      tripleStatistic (remainder (ν t) (centerMid (ν t) V)) X +
        ((N:ℝ)-2)/(N-1) * (ustat (contract (ν t) (centerMid (ν t) V)) X -
          ustat (contract (ν t) G) X - ustat (omitMid (ν t) Z) X) -
        ((N:ℝ)-1)⁻¹ * ustat (fun x y => Z x y y) X := by
    unfold G
    rw [hu]
    exact hsplit'
  have hmain := projected_mid_norm (μ:=ν t) (N:=N) (p:=p)
    (Y:=fun X => tripleStatistic (remainder (ν t) G) X - midR K χ ψ r b h f a₀ Zf t X)
    (U:=tripleStatistic (remainder (ν t) (centerMid (ν t) V)))
    (S:=contract (ν t) (centerMid (ν t) V)) (G:=contract (ν t) G)
    (J:=weakJ K f (project ν U) t) (W:=omitMid (ν t) Z) (D:=fun x y => Z x y y)
    hN hp.1.le hactual htri hscore heq (hJ t ht).1 (hJ t ht).2 hpos hm hdiag
  unfold projectionCost
  exact hmain

#print axioms projection_estimate
end KineticRiesz.Pro.MainC
