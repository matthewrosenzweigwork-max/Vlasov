module

public import KineticRiesz.Pro.ThMainAdm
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

variable {c Tst : ℝ} {h : Phase d → ℝ} {ζ : Pos d → ℝ}

theorem grid_row (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4) (hq0 : 0 < q)
    (hP : PowersCond (d-q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m side)
    (hbump : BumpWith q hq c h f) (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f)
    (hζ : IsCompCutoff s q hq f Tst ζ)
    (hdata : smoothData f hq θ nG side)
    (hstop : ∃ K : Set (Pos d), ∃ δ : ℝ, IsCompact K ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
        SurvivalBound s hq lam A A' A'' K δ T Tst f ζ nG m side l γ) :
    ∃ Q, row s q f T hΦ Q := by
  obtain ⟨Ξ,b,hb,hb1,ht,hpΞ,hraw,hi,ho,hrep,hnoise⟩ := hdata
  have hbum : BumpForm q hq f := ⟨c,h,hbump⟩
  have hrot := bump_isRotationAdmissible hbump s
  obtain ⟨hf,hfs,hfc⟩ := bump_props hbum
  obtain ⟨Q,w,hQ,hiQ,hw,hr,hdom⟩ := correctAll hrot hfs hfc hb hb1 ht hraw hi

  obtain ⟨δ,hδ,hradius⟩ := radius_data hbum hrep
  have hn := ThClassFbGrowth.tendsto_nG hG hP.1 hP.2.2.2.1
  obtain ⟨Ξ',ha,he⟩ := admissible (by omega) hq0 hpΞ hraw hnoise
  obtain ⟨K,δ',hK,hδ',hstop⟩ := hstop
  obtain ⟨ρ,hρ,htrack⟩ := tracking_probability_of_stop hd hs.le hsd hp horb hq0 hP hG
    hK hδ' hT hTT.le hTst hbump hΦ hζ
  obtain ⟨l,γ,_,hl,hγ,hbound⟩ := hstop ρ hρ
  obtain ⟨κ,hκ,hκ'⟩ := exists_between (lt_min (sub_pos.mpr hl) hγ)
  obtain ⟨hl',hγ'⟩ := lt_min_iff.mp hκ'
  have hlike : LikeCond f κ nG side Ξ' := likelihood ha.1 hn (by
    filter_upwards [he,hrep] with N heN hN
    rwa [heN]) hκ
  have ht' := htrack l κ γ (lt_sub_iff_add_lt.mp hl') hγ' hbound Ξ' ha hlike
  refine ⟨Q,grid_positive hd hs hsd hq0 hbum hT hΦ Q hQ hiQ hP hG hδ ?_ hf hfs.continuous
    hfc (by norm_num : (4:ℝ≥0∞) ≠ ⊤) ho hb ht hr ENNReal.one_ne_top hdom ?_⟩
  · filter_upwards [hnoise,hradius] with N hN hN'
    exact hN.and hN'
  intro ε hε
  refine (ht' ε hε).congr' ?_
  filter_upwards [he] with N heN
  rw [heN]
  rfl

#print axioms grid_row
