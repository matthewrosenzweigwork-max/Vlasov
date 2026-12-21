module
public import KineticRiesz.Pro.ThMainGridRow
public import KineticRiesz.Pro.ClassStopFinal
public import KineticRiesz.Pro.ClassInit
public import KineticRiesz.Pro.ThMainIIDRows
public import KineticRiesz.Frozen.LaneF.LemPowers
public import KineticRiesz.Frozen.LaneF.LemEst

/-! Smooth rows with at least one rotation plane. All choices are made
for the actual fixed datum and horizon before the diagonal selection. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Pro.Class

theorem rows_positive {d q : ℕ} {s : ℝ} {hq : 2*q ≤ d} (hd : 2 ≤ d) (hs0 : 0 ≤ s)
    (hs : s < (d:ℝ)-1) (hq0 : 0 < q) (hp : 2 ≤ d-q)
    (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d-q → ExtraCond (d-q) (orbitExcess d q s)) :
    rows s q hq := by
  rcases hs0.eq_or_lt with hzero|hpos
  · have hdim : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    exact rows_subcritical hd hs0 hs (by linarith)
  obtain ⟨β,η,lam,A,A',A'',R,θ,hP,nG,m,side,hG⟩ :=
    lem_powers d q s hd hs0 hs hq0 hq hp horb (hextra hq0)
  rintro f ⟨c,h,hb⟩ T hT hmax
  obtain ⟨Φ,hΦ⟩ := Impl.LaneE.TMax.exists_of_lt_rieszTMax hmax
  obtain ⟨Tst,hTT,hTst,ζ,hζ⟩ := (lem_est d q s hd hs0 hs hq hp horb hextra
    β η lam A A' A'' R θ nG side (fun _ => ⟨hP,m,hG⟩) (fun hq' => absurd hq' hq0.ne')
    f c h hb T hmax).1
  exact ⟨Φ,hΦ,grid_row hd hpos hs hp horb hq0 hP hG hb hT hΦ hTT hTst hζ
    (smooth_data hb hP hG) (survival_bound hd hs0 hs hq0 hp horb hextra hP hG hb hT.le hTT hTst hζ)⟩

#print axioms rows_positive
end KineticRiesz.Pro.ThMain
