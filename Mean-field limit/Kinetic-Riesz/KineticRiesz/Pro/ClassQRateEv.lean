module
public import KineticRiesz.Pro.ClassQRateBound
public import KineticRiesz.Impl.LaneF.LemEst
public import KineticRiesz.Impl.LaneA.ThClassFbGrowth
/-! Supply the polynomial exit bound from the actual lem:est and kernel bounds, with fixed exponent. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}
open KineticRiesz.Pro.Est
open KineticRiesz.Impl.LaneT.LemEst

theorem q_deriv_eventually (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀)
    (Tst : ℝ) (hTT : T < Tst) (hTs : ENNReal.ofReal Tst < rieszTMax s f₀)
    (ζ : Pos d → ℝ) (hζ : IsCompCutoff s q hq f₀ Tst ζ) (hT0 : 0 ≤ Tst)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) (B₀ : ℝ) :
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      JointData s hq f₀ h χ N (side N) Ψ Tst ∧
      ∀ (S : Finset ℕ), (∀ k ∈ S, (nG N : ℝ)^(-B₀) ≤ bst/2^k) →
      ∀ t ∈ Ioo (0:ℝ) T, ∀ Y : ℝ → Config d (nG N), ∀ a : Fin (nG N) → Pos d,
      (∀ i, HasDerivWithinAt (fun u => Y u i) ((Y t i).2, a i) (Icc (0:ℝ) T) t) →
      (∀ i, 0 < compDens f₀ Ψ i t (Y t i)) →
      ∀ Dpow : ℝ, 0 ≤ Dpow →
      (∀ i, ‖a i - refAcc s hq f₀ ζ N (side N) Ψ i t (Y t i).1‖ ≤ (nG N:ℝ)^Dpow) →
      ∃ v, HasDerivAt
        (fun r => statSum S (fun k i j => avgU s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i j r) (Y r)) v t ∧
        |v| ≤ (nG N:ℝ)^(3+B₀*(((d-q:ℕ):ℝ)/2+orbitExcess d q s+1)+Dpow) := by
  obtain ⟨He,be,hbe,he⟩ := (lem_est d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
    hgrid hgrid0 f₀ c h hbump T hT).2 Tst hTT hTs ζ hζ χ hχ hχ0 hχ1
  obtain ⟨Hk,bk,hbk,hk⟩ := KineticRiesz.Impl.LaneT.LemEst.compFlow_kernel_bounds
    d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
    hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTs ζ hζ χ hχ hχ0 hχ1

  obtain ⟨_,_,hj⟩ := joint_eventually d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ
    nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTs ζ hζ hT0 χ hχ hχ0 hχ1
  have hn : Tendsto nG atTop atTop := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · rw [show nG = id from funext (hgrid0 hq0)]
      exact tendsto_id
    · obtain ⟨hP,m,hG⟩ := hgrid hq0
      have hn := Impl.LaneA.ThClassFbGrowth.tendsto_nG hG hP.1 hP.2.2.2.1
      refine tendsto_atTop.2 fun n => ?_
      filter_upwards [hn.eventually (eventually_ge_atTop (n:ℝ))] with N hN
      exact_mod_cast hN
  have hgap : 0 < Tst-T := sub_pos.mpr hTT
  refine ⟨max 0 (max He Hk), min (min (1/2) ((Tst-T)^2)) (min be bk), by positivity, ?_⟩
  intro H hH' bst hbst hbb φ φfar hφ
  obtain ⟨hH,hH'⟩ := max_le_iff.mp hH'
  obtain ⟨hHe,hHk⟩ := max_le_iff.mp hH'
  obtain ⟨hb1,hwin⟩ := le_min_iff.mp (le_min_iff.mp hbb).1
  obtain ⟨hbe',hbk'⟩ := le_min_iff.mp (le_min_iff.mp hbb).2
  obtain ⟨C,Ne,hest⟩ := he H hHe bst hbst hbe' φ φfar hφ
  obtain ⟨K,M,hK,hM,Nk,hker⟩ := hk H hHk bst hbst hbk' φ φfar hφ
  let D := max 3 (max C (K*(2*H)^2*(1+M)))
  have hD3 : 3 ≤ D := le_max_left _ _
  obtain ⟨hCD,hKD⟩ := max_le_iff.mp (show max C (K*(2*H)^2*(1+M)) ≤ D from le_max_right _ _)
  have hD : 0 < D := by linarith

  let e := ((d-q:ℕ):ℝ)/2 + orbitExcess d q s
  have he' : 0 ≤ e := add_nonneg (by positivity) (le_max_right _ _)
  filter_upwards [hj, eventually_ge_atTop Ne, eventually_ge_atTop Nk, hn.eventually (eventually_ge_atTop 3),
    hn.eventually (retained_poly hbst hD he' B₀)] with N hjN hNe hNk hn3 hpoly
  intro Ψ hΨ
  have hJ := (hjN Ψ hΨ).1
  refine ⟨hJ,?_⟩
  intro S hS t ht Y a hY hpos Dpow hDp hacc
  have ht' : t ∈ Icc (0:ℝ) T := ⟨ht.1.le,ht.2.le⟩
  have ht'' : t ∈ Icc (0:ℝ) Tst := ⟨ht'.1,ht'.2.trans hTT.le⟩
  have hb (k : ℕ) : 0 < bst/2^k := by positivity
  have hb' (k : ℕ) : bst/2^k ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
  have hb1' (k : ℕ) : bst/2^k ≤ 1 := (hb' k).trans (by linarith)
  have hw (k : ℕ) : T + Real.sqrt (bst/2^k) ≤ Tst := by
    have h := Real.sqrt_le_iff.mpr ⟨hgap.le, (hb' k).trans hwin⟩
    linarith
  have hpt (k : ℕ) (i j) (hij : i ≠ j) :
      PointBounds s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i j t K M :=
    hker N hNk Ψ hΨ i j hij t ht' _ (hb k) (hb' k)
  have hL (k : ℕ) (i j) (hij : i ≠ j) :=
    (((hest N hNe).2 Ψ hΨ).2.2 i j hij t ht' k).2.2.2.2.1 _ _ (hpos i) (hpos j)
  obtain ⟨v,hv,hvb⟩ := q_deriv_bound (by omega) hs0 (by linarith) hbump hζ hΨ hJ hχ.continuous
    hχ0 hH (hφ.1.of_le (by norm_num)) hφ.2.1 S (fun k => bst/2^k)
    (fun k _ => ⟨hb k,(hb' k).trans hb1,hw k⟩) ht' hY hpos (by exact_mod_cast hn3)
    hDp hacc _ (hpoly S hS)
    (fun k _ i j hij => avgV_sup hK hH hM (hb k) (hb1' k) (hpt k i j hij) hD3 hKD (hpos i) (hpos j))
    (fun k _ i j hij => pair_sup hΨ ht'' hK hH hM (hb k) (hb1' k) (hpt k i j hij) hD3 hKD
      (hpos i) (hpos j))
    (fun k _ i j hij => (hL k i j hij).2.trans
      (mul_le_mul_of_nonneg_right (log_mono hD.le hCD _) (by positivity)))
  refine ⟨v,hv.hasDerivAt (Icc_mem_nhds ht.1 ht.2),?_⟩
  rw [show (3:ℝ)+B₀*(((d-q:ℕ):ℝ)/2+orbitExcess d q s+1)+Dpow = 2+(1+B₀*(e+1))+Dpow by
    unfold e; ring]
  exact hvb

#print axioms q_deriv_eventually
