module
public import KineticRiesz.Pro.MainCParams
public import KineticRiesz.Pro.MainCSamePowers

/-! Projection exponents use the already chosen first-range p. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
variable {d N : ℕ} {s e a c₀ c₁ c₂ κ p ξ γ δ e₂ xs ε : ℝ}

theorem projection_slack (hd : 3 ≤ d)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hpow : FirstPowers d s e a c₀ c₁ c₂ κ p ξ γ)
    (hδ : 0 < δ) (hrange : c₀ < c₁) :
    ∃ g > 0, ∀ c ∈ Icc c₀ c₁,
      scorePowP d e a (1/p) κ c ≤ -g ∧
      2/p-1-c*(rho d e+a) ≤ -g ∧
      2/p-1-c*(rho d e+2*a) ≤ -g ∧
      1/2-c*(rho d e+2*a) ≤ -g ∧
      -c*(xStar e + a/2) ≤ -g ∧ -c*δ ≤ -g := by
  have h0 := (hpow.hbound 0 ⟨le_rfl,hpow.hc.le.trans hpow.hc1⟩).1
  norm_num [scorePowP,zExpK] at h0
  have hp : 2/p-1 < 1/3 := by rw [div_eq_mul_inv 2]; linarith [hpow.hγ]
  have hxa : 0 < xStar e := by linarith [hpow.ha,hpow.hxa]
  have hr : 0 < rho d e := by
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    unfold rho alpha
    unfold xStar at hxa
    linarith
  have hgap : 1/3 < c₀*rho d e ∧ 1/2 < c₀*(rho d e+2*a) := by
    rcases hrow with h|h|h|h|h
    · omega
    · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      norm_num [rho,alpha]
    · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      norm_num [rho,alpha]
    · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      have hx := hpow.ha
      norm_num [rho,alpha]
      constructor <;> linarith
    · exact False.elim ((ne_of_lt hrange) (h.2.2.2.2.1.symm))
  let y := c₀*rho d e-1/3
  let z := c₀*(rho d e+2*a)-1/2
  let v := c₀*(xStar e+a/2)
  let w := c₀*δ
  have hy : 0 < y := sub_pos.mpr hgap.1
  have hz : 0 < z := sub_pos.mpr hgap.2
  have hv : 0 < v := mul_pos hpow.hc (by linarith [hpow.ha])
  have hw : 0 < w := mul_pos hpow.hc hδ
  let g := min γ (min y (min z (min v w)))
  refine ⟨g,lt_min hpow.hγ (lt_min hy (lt_min hz (lt_min hv hw))),fun c hc => ?_⟩
  have ha := hpow.ha
  have hc' := hpow.hc.trans_le hc.1
  have hg : g ≤ γ ∧ g ≤ y ∧ g ≤ z ∧ g ≤ v ∧ g ≤ w := by
    simpa only [le_min_iff] using (show g ≤ min γ (min y (min z (min v w))) from le_rfl)
  rcases hg with ⟨hg,hy',hz',hv',hw'⟩
  unfold y at hy'
  unfold z at hz'
  unfold v at hv'
  unfold w at hw'
  have hca := mul_pos hc' ha
  have hcr := mul_le_mul_of_nonneg_right hc.1 hr.le
  have hcw := mul_le_mul_of_nonneg_right hc.1 hδ.le
  have hcv := mul_le_mul_of_nonneg_right hc.1 hxa.le
  have hca' := mul_le_mul_of_nonneg_right hc.1 ha.le
  refine ⟨(hpow.hbound c ⟨hc'.le,hc.2⟩).1.trans (neg_le_neg hg),?_,?_,?_,?_,?_⟩ <;>
    linarith only [hp,hca,hcr,hcw,hcv,hca',hy',hz',hv',hw']

#print axioms projection_slack
end KineticRiesz.Pro.MainC
