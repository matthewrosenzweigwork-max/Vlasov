module
public import KineticRiesz.Pro.MainCFineCombine
public import KineticRiesz.Pro.MainCClipShift
public import KineticRiesz.Pro.MainCAllPowers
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

theorem scale_bounds {s e₂ xs ε e a c₀ c₁ c₂ κ p ξ γ h₀ : ℝ}
    (hs : 0 ≤ s) (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ)
    (hκ : 0 < κ) (hh₀ : h₀ ∈ Ioc (0:ℝ) 1)
    (hN : 2 ≤ N) (hr : r ∈ Ioc (0:ℝ) (1/2))
    (h₂ : (N:ℝ)^(-c₂) ≤ r) (h₁ : r < (N:ℝ)^(-c₁)) :
    let h := h₀*r^a
    let M := (N:ℝ)^(-shiftM d xs c₀ c₁ (-Real.log r / Real.log N))
    let b := bb d e κ N r
    0 < M ∧ h ∈ Ioc (0:ℝ) 1 ∧ b ∈ Ioc (0:ℝ) 1 ∧
    posRate d e h M p N r ≤ 8 * (N:ℝ)^(-(0.0001:ℝ)) ∧
    Real.sqrt N * r ^ rho d e + Acal d e N r * b^(3/2:ℝ) ≤ 3 * (N:ℝ)^(-(0.0001:ℝ)) := by
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N:ℝ) := by linarith
  have hlt : c₁ < c₂ := by
    have h' := (Real.rpow_lt_rpow_left_iff hN1).mp (h₂.trans_lt h₁)
    linarith
  have hβ : 0 ≤ beta e := by
    rcases hrow with ⟨_,_,_,_,x,y⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,_,_,_,x,y⟩ | ⟨_,_,_,_,x,y⟩
    · linarith
    · norm_num [beta]
    · norm_num [beta]
    · linarith
    · linarith
  have hr0 := hr.1
  have hr1 : r ≤ 1 := by linarith [hr.2]
  have hh : h₀*r^a ∈ Ioc (0:ℝ) (r^a) :=
    ⟨mul_pos hh₀.1 (by positivity),mul_le_of_le_one_left (by positivity) hh₀.2⟩
  obtain ⟨hl,hb⟩ := bb_bounds hN1.le hr0 hr1 h₂
    (hpow.hc.trans_le (hpow.hc1.trans hpow.hc2)).le hβ (by linarith [hpow.hα]) hpow.hlam.le
  simp only [shiftM_eq_posM hN1 hr0 h₁]
  exact ⟨by positivity,⟨hh.1,hh.2.trans (Real.rpow_le_one hr0.le hr1 hpow.ha.le)⟩,
    ⟨(Real.rpow_pos_of_pos hN0 _).trans_le hl,hb⟩,
    (hpow.pos hs hrow).hdecay N hN r hr h₂ h₁ _ hh⟩

theorem combine_rates {A B D C E L G g n : ℝ}
    (hn : 1 ≤ n) (hC : 0 ≤ C) (hL : 0 ≤ L) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hA : A ≤ 3 * n^(-(0.0001:ℝ))) (hD : D ≤ 8 * n^(-(0.0001:ℝ))) (hB : B ≤ G * n^(-g)) :
    ENNReal.ofReal (C*A) + (ENNReal.ofReal B + ENNReal.ofReal (L*E*D)) ≤
      ENNReal.ofReal ((C*3 + (G+L*E*8))*n^(-min 0.0001 g)) := by
  have hn0 : 0 < n := by linarith
  have h₁ := Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left (0.0001:ℝ) g))
  have h₂ := Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_right (0.0001:ℝ) g))
  rw [add_mul,add_mul G,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),mul_assoc C,mul_assoc (L*E)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (hA.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))) hC))
    (add_le_add (ENNReal.ofReal_le_ofReal (hB.trans (mul_le_mul_of_nonneg_left h₂ hG)))
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hD.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))) (by positivity))))

#print axioms scale_bounds
#print axioms combine_rates
end Fine
end KineticRiesz.Pro.MainC
