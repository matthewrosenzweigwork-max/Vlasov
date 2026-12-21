module
public import KineticRiesz.Ext.KRReview.Theta
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneD KineticRiesz.Impl.LaneD.PairThetaRange
  KineticRiesz.Impl.LaneD.PairInverse intervalIntegral

variable {d : ℕ}


theorem unit_step {x y : Pos d} (hx : ‖x‖=1) (hy : ‖y‖=1)
    {r t α D : ℝ} (ha : 0 < α) (hr : α ≤ r) (ht : 0 ≤ t)
    (hc : dist (r • x) (t • y) ≤ D) :
    |r - t| ≤ D ∧ dist x y ≤ (2/α) * D := by
  have hrt : |r-t| ≤ D := by
    have h := (abs_norm_sub_norm_le (r • x) (t • y))
    rw [← dist_eq_norm,norm_smul,norm_smul,Real.norm_of_nonneg (ha.le.trans hr),
      Real.norm_of_nonneg ht,hx,hy,mul_one,mul_one] at h
    exact h.trans hc
  refine ⟨hrt,?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
  refine (mul_le_mul_of_nonneg_right hr dist_nonneg).trans ?_
  have he : r * dist x y = dist (r • x) (r • y) := by
    rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (ha.le.trans hr)]
  rw [he]
  refine (dist_triangle _ (t • y) _).trans ?_
  rw [dist_comm (t • y),dist_eq_norm (r • y),← sub_smul,norm_smul,Real.norm_eq_abs,hy,mul_one]
  linarith

theorem angle_bound {x y D : ℝ}
    (hx : x ∈ Ioo 0 (Real.pi/2)) (hy : y ∈ Ioo 0 (Real.pi/2))
    (hc : |Real.cos x - Real.cos y| ≤ D)
    (hs : |Real.sin x - Real.sin y| ≤ D) :
    |x-y| ≤ Real.pi * D := by
  have hsin := Real.mul_le_sin (abs_nonneg (x-y))
    (show |x-y| ≤ Real.pi/2 from abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩)
  have h : |Real.sin (x-y)| ≤ D + D := by
    rw [Real.sin_sub,show Real.sin x * Real.cos y - Real.cos x * Real.sin y =
       (Real.sin x - Real.sin y) * Real.cos y - (Real.cos x - Real.cos y) * Real.sin y by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hs)
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hc)
  have hu : Real.sin |x-y| ≤ |Real.sin (x-y)| := by
    rcases le_total 0 (x-y) with h|h
    · rw [abs_of_nonneg h]; exact le_abs_self _
    · rw [abs_of_nonpos h,Real.sin_neg]; exact neg_le_abs _
  have hh := hsin.trans (hu.trans h)
  rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at hh
  linarith

theorem proj_dist {x y z t : Pos d} {R : ℝ} (hx : dist x y ≤ R) (hz : dist z t ≤ R) :
    dist (x-z) (y-t) ≤ 2*R ∧ dist (x+z) (y+t) ≤ 2*R := by
  rw [dist_eq_norm] at hx hz
  rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_comm,add_sub_add_comm,two_mul]
  exact ⟨(norm_sub_le _ _).trans (add_le_add hx hz),(norm_add_le _ _).trans (add_le_add hx hz)⟩

theorem proj_eq (s : ℝ) (k : PairParam d) :
    pairNPlus s k - pairNMinus s k = (2 * Real.cos (pairTheta s k.2.1)) • k.2.2.1 ∧
    pairNPlus s k + pairNMinus s k = (2 * Real.sin (pairTheta s k.2.1)) • k.2.2.2.1 := by
  simp only [pairNPlus, pairNMinus, neg_smul, two_mul, add_smul]
  constructor <;> abel

theorem proj_data {s α : ℝ} (hs : 0 < s) (hα : 0 < α) {k k' : PairParam d}
    (hk : IsPairParamDomain s k) (hk' : IsPairParamDomain s k')
    (hc : α ≤ 2*Real.cos (pairTheta s k.2.1))
    (hst : α ≤ 2*Real.sin (pairTheta s k.2.1)) :
    let D := dist (qParam s k) (qParam s k')
    |pairTheta s k.2.1 - pairTheta s k'.2.1| ≤ Real.pi * D ∧
    dist k.2.2.1 k'.2.2.1 ≤ 2/α * (2*D) ∧
    dist k.2.2.2.1 k'.2.2.2.1 ≤ 2/α * (2*D) := by
  let D := dist (qParam s k) (qParam s k')
  have hm : dist (pairNMinus s k) (pairNMinus s k') ≤ D :=
    (dist_fst_le' (qParam s k).2 (qParam s k').2).trans (dist_snd_le' _ _)
  have hp : dist (pairNPlus s k) (pairNPlus s k') ≤ D :=
    (dist_fst_le' (qParam s k).2.2 (qParam s k').2.2).trans
      ((dist_snd_le' (qParam s k).2 (qParam s k').2).trans (dist_snd_le' _ _))
  have hth : pairTheta s k.2.1 ∈ Ioo 0 (Real.pi/2) := by
    simpa only [pairTheta,ite_eq_right hs.ne'] using PairUnique.thetaPos_mem hs (hk.2.1 hs)
  have hth' : pairTheta s k'.2.1 ∈ Ioo 0 (Real.pi/2) := by
    simpa only [pairTheta,ite_eq_right hs.ne'] using PairUnique.thetaPos_mem hs (hk'.2.1 hs)
  obtain ⟨hA,hB⟩ := proj_dist hp hm
  rw [(proj_eq s k).1,(proj_eq s k').1] at hA
  rw [(proj_eq s k).2,(proj_eq s k').2] at hB
  obtain ⟨h₁,h₁'⟩ := unit_step hk.2.2.2.1 hk'.2.2.2.1 hα hc
    (mul_nonneg zero_le_two (Real.cos_pos_of_mem_Ioo ⟨by linarith [hth'.1,Real.pi_pos],hth'.2⟩).le) hA
  obtain ⟨h₂,h₂'⟩ := unit_step hk.2.2.2.2.1 hk'.2.2.2.2.1 hα hst
    (mul_nonneg zero_le_two (Real.sin_pos_of_pos_of_lt_pi hth'.1 (by linarith [hth'.2,Real.pi_pos])).le) hB
  rw [← mul_sub,abs_mul,abs_of_pos two_pos] at h₁ h₂
  exact ⟨angle_bound hth hth' (by linarith) (by linarith), h₁', h₂'⟩

end KineticRiesz.Pro.Round

