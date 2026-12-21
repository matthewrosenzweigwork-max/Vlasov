module
public import KineticRiesz.LaneG.RoundParams
public import KineticRiesz.LaneG.RoundSep
public import KineticRiesz.Ext.KRLaw.Pack
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneG.Round

structure Powers (d : ℕ) (s a b c η : ℝ) : Prop where
  hd : 2 ≤ d
  hs : 0 < s
  hsd : s < d
  heta : 0 < η
  heta1 : η < 1
  hdim : s+η < d
  ha : 0 < a
  had : a < 1/d
  hb : 1/(d:ℝ) < b
  hbc : b < c
  hc : c < 1/s
  hsep : 1 - a - c*(d-1) < 0
  hkernel : a + ((d:ℝ)-1)*b < 1
  hforce : c*(d+2-η) - 2*a - 1 < 0
  htail : c - a + min (s/2) (1/2) * (a - 1/s) < 0

/-- Adapted from the continuity argument of RoundParams.round_exponents. -/
theorem powers_exist (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ a₀ < 1 / (d : ℝ), ∀ a : ℝ, a₀ < a → a < 1 / d →
      ∀ b : ℝ, 1 / d < b → b < (1 - a) / (d - 1) →
        ∃ c η : ℝ, Powers d s a b c η := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  let η : ℝ := min (1/2) ((d-s)/2)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηd : s+η < d := by linarith [show η ≤ ((d:ℝ)-s)/2 from min_le_right _ _]
  set x₀ : ℝ := 1 / d with hx₀
  have hx0 : 0 < x₀ := by positivity
  have hxd : x₀ * d = 1 := by rw [hx₀]; field_simp
  have hinv : x₀ < 1 / s := one_div_lt_one_div_of_lt hs hsd
  let c : ℝ → ℝ := fun a => (1 - a) / ((d : ℝ) - 1) + (x₀ - a)
  have hc0 : c x₀ = x₀ := by
    simp only [c, sub_self, add_zero]
    rw [div_eq_iff hd1.ne']
    nlinarith
  have hcc : Continuous c := by fun_prop

  have key : ∀ᶠ a in 𝓝 x₀, c a < 1 / s ∧ c a * (d + 2 - η) - 2 * a - 1 < 0 ∧
      c a - a + min (s/2) (1/2) * (a - 1/s) < 0 := by
    have ev : ∀ F : ℝ → ℝ, Continuous F → F x₀ < 0 → ∀ᶠ a in 𝓝 x₀, F a < 0 := fun F hF h =>
      hF.continuousAt.eventually_lt continuousAt_const h
    refine (hcc.continuousAt.eventually_lt continuousAt_const (by rw [hc0]; exact hinv)).and
      ((ev (fun a => c a * (d + 2 - η) - 2*a - 1) (by fun_prop) ?_).and
       (ev (fun a => c a - a + min (s/2) (1/2) * (a - 1/s)) (by fun_prop) ?_))
    · rw [hc0]; nlinarith [mul_pos hx0 hη]
    · rw [hc0, sub_self, zero_add]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hinv)
  obtain ⟨ε,hε,hP⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨max (x₀ - ε) 0, max_lt (by linarith) hx0, fun a ha ha' b hb hb' => ?_⟩
  have ha0 : 0 < a := lt_of_le_of_lt (le_max_right _ _) ha
  have hdist : dist a x₀ < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_left (x₀ - ε) 0]
  obtain ⟨h1,h2,h3⟩ := hP hdist
  have hlt : (1 - a) / ((d : ℝ) - 1) < c a := by simp only [c]; linarith
  have hlt' : 1 - a < c a * ((d : ℝ) - 1) := (div_lt_iff₀ hd1).1 hlt
  refine ⟨c a,η,hd,hs,hsd,hη,hη1,hηd,ha0,ha',hb,hb'.trans hlt,h1,by linarith,?_,h2,h3⟩
  nlinarith [(lt_div_iff₀ hd1).1 hb']

end KineticRiesz.Pro.Round
