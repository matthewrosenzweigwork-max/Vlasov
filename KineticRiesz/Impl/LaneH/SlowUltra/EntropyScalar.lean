module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Filter Topology Set InformationTheory
open scoped ENNReal

noncomputable def klTest (r t : ℝ) : ℝ := r * t + 1 - Real.exp t

theorem klTest_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : klTest r t ≤ klFun r := by
  rcases eq_or_lt_of_le hr with he | hp
  · subst r
    simp only [klTest,zero_mul,zero_add,klFun_zero,sub_le_self_iff]
    exact (Real.exp_pos t).le
  · have hq : 0 < Real.exp t / r := div_pos (Real.exp_pos _) hp
    have hh := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div (Real.exp_ne_zero _) hp.ne', Real.log_exp] at hh
    have hmul := mul_le_mul_of_nonneg_left hh hp.le
    have he : r * (Real.exp t / r) = Real.exp t := by field_simp
    dsimp [klTest,klFun]
    nlinarith only [hmul,he]

noncomputable def clippedLog (n : ℕ) (r : ℝ) : ℝ :=
  if r = 0 then -n else max (-n) (min n (Real.log r))

noncomputable def entropyArg (n : ℕ) (r : ℝ) : ℝ :=
  if 0 ≤ klTest r (clippedLog n r) then clippedLog n r else 0

theorem measurable_clippedLog (n : ℕ) : Measurable (clippedLog n) := by
  unfold clippedLog
  exact measurable_const.ite (measurableSet_singleton 0) (measurable_const.max
    (measurable_const.min Real.measurable_log))

theorem measurable_entropyArg (n : ℕ) : Measurable (entropyArg n) := by
  have h : Measurable (fun r : ℝ => klTest r (clippedLog n r)) :=
    ((measurable_id.mul (measurable_clippedLog n)).add measurable_const).sub
      (Real.continuous_exp.measurable.comp (measurable_clippedLog n))
  unfold entropyArg
  exact (measurable_clippedLog n).ite (measurableSet_le measurable_const h) measurable_const

theorem abs_entropyArg_le (n : ℕ) (r : ℝ) : |entropyArg n r| ≤ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc : |clippedLog n r| ≤ n := by
    unfold clippedLog
    split
    · simpa only [abs_neg,abs_of_nonneg hn] using (le_rfl : (n : ℝ) ≤ n)
    · rw [abs_le]
      exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  unfold entropyArg
  split
  · exact hc
  · simpa only [abs_zero] using hn

theorem klTest_entropyArg_nonneg (r : ℝ) (n : ℕ) : 0 ≤ klTest r (entropyArg n r) := by
  unfold entropyArg
  split
  · assumption
  · simp [klTest]

theorem tendsto_klTest_clippedLog {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => klTest r (entropyArg n r)) atTop (𝓝 (klFun r)) := by
  rcases eq_or_lt_of_le hr with he | hp
  · subst r
    have heq : ∀ n : ℕ, klTest 0 (entropyArg n 0) = 1 - Real.exp (-(n : ℝ)) := by
      intro n
      have h : 0 ≤ 1 - Real.exp (-(n : ℝ)) := by
        rw [sub_nonneg]
        simpa only [Real.exp_zero] using Real.exp_le_exp.2 (neg_nonpos.mpr (Nat.cast_nonneg n))
      have hcl : clippedLog n 0 = -(n : ℝ) := by simp [clippedLog]
      have he : klTest 0 (clippedLog n 0) = 1 - Real.exp (-(n : ℝ)) := by
        rw [hcl]; simp [klTest]
      rw [entropyArg, ite_eq_left (he.symm ▸ h), he]
    have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hh := tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht
    simpa only [Function.comp_apply,sub_zero,klFun_zero,heq] using hh
  · have hk : klTest r (Real.log r) = klFun r := by
      rw [klTest,klFun_apply,Real.exp_log hp]
    have hnn := klFun_nonneg hp.le
    obtain ⟨N,hN⟩ := exists_nat_ge |Real.log r|
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hbound : |Real.log r| ≤ n := hN.trans (by exact_mod_cast hn)
    have huu := abs_le.1 hbound
    have he' : clippedLog n r = Real.log r := by
      simp only [clippedLog,ite_eq_right hp.ne', min_eq_right huu.2, max_eq_right huu.1]
    simp only [entropyArg,he',hk,ite_eq_left hnn]

end KineticRiesz.Impl.LaneH.SlowUltra
