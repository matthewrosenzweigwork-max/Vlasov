module
public import KineticRiesz.Pro.ClassMesh
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {J : Type*} [Fintype J] {Pairs : J → Finset (Fin n × Fin n)}
    {Y : ℝ → Config d n → Config d n} {H : ℝ → Fin n → Config d n → ℝ}
    {Q : ℝ → Config d n → ℝ} {T b r l L : ℝ} {ρ : J → ℝ}

/-- A continuous representative for log G + Q through all safe times. -/
def safeLog (H : ℝ → Fin n → Config d n → ℝ) (Q : ℝ → Config d n → ℝ)
    (c b t : ℝ) (x : Config d n) :=
  (∑ i, (Real.log c - 1 / max b (H t i x))) + Q t x

theorem safeLog_cont {c : ℝ} (hb : 0 < b)
    (hY : Continuous (fun p : ℝ × Config d n => Y p.1 p.2))
    (hH : ∀ i, Continuous (fun p : ℝ × Config d n => H p.1 i p.2))
    (hQ : Continuous (Function.uncurry Q)) :
    Continuous (Function.uncurry fun z t => safeLog H Q c b t (Y t z)) := by
  have hC : Continuous (fun p : Config d n × ℝ => (p.2,Y p.2 p.1)) :=
    continuous_snd.prodMk (hY.comp continuous_swap)
  refine Continuous.add (continuous_finsetSum _ fun i _ => ?_) (hQ.comp hC)
  exact continuous_const.sub (continuous_const.div
    (continuous_const.max ((hH i).comp hC)) fun p => (hb.trans_le (le_max_left _ _)).ne')

theorem safeLog_eq {c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {G : ℝ → Config d n → ℝ}
    (hG : ∀ t x, (∀ i, b < H t i x) → G t x =
       ∏ i, c * Real.exp (-1 / H t i x))
    {t : ℝ} {x : Config d n} (hh : ∀ i, b < H t i x) :
    0 < G t x ∧ safeLog H Q c b t x = Real.log (G t x) + Q t x := by
  rw [hG t x hh]
  constructor
  · exact Finset.prod_pos fun i _ => mul_pos hc (Real.exp_pos _)
  rw [Real.log_prod (fun i _ => (mul_pos hc (Real.exp_pos _)).ne')]
  unfold safeLog
  refine congrArg (· + Q t x) (Finset.sum_congr rfl fun i _ => ?_)
  rw [max_eq_right (hh i).le,Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp,neg_div,
    sub_eq_add_neg]

theorem safeLog_bound {c t V v : ℝ} {z : Config d n} (hb : 0 < b)
    (hH : ∀ i, b < H t i (Y t z)) (hL : LocalBounds Y H Q L V t z)
    (hv : HasDerivAt (fun u => safeLog H Q c b u (Y u z)) v t) :
    |v| ≤ n * (L / b^2) + L := by
  obtain ⟨_,hh,a,ha,ha'⟩ := hL
  choose w hw hw' using hh
  let R i := fun u => Real.log c - 1 / max b (H u i (Y u z))
  have hd (i : Fin n) : HasDerivAt (R i) (w i / H t i (Y t z)^2) t := by
    have hp := hb.trans (hH i)
    have hh : HasDerivAt (fun u => Real.log c - (H u i (Y u z))⁻¹)
        (w i / H t i (Y t z)^2) t := by
      have hh := ((hw i).inv hp.ne').const_sub (Real.log c)
      simp only [neg_div,neg_neg] at hh
      exact hh
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [(hw i).continuousAt.eventually (lt_mem_nhds (hH i))] with u hu
    change b < H u i (Y u z) at hu
    simp only [R,max_eq_right hu.le,one_div]
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)).add ha
  rw [hv.unique hsum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ha')
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hL0 : 0 ≤ L := (abs_nonneg _).trans ha'
  calc
    _ ≤ ∑ _ : Fin n, (L / b^2) := Finset.sum_le_sum fun i _ => by
      rw [abs_div,abs_of_nonneg (sq_nonneg (H t i (Y t z)))]
      exact (div_le_div_of_nonneg_right (hw' i) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hL0 (by positivity) (pow_le_pow_left₀ hb.le (hH i).le 2))
    _ = _ := by simp

end KineticRiesz.Pro.Class
