module
public import KineticRiesz.Pro.CorEqualStability
public import KineticRiesz.Impl.LaneF.ThClass
public import KineticRiesz.Pro.ClassLaw

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.EqualGrid

open MeasureTheory Set Filter Topology
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Pro.Class KineticRiesz.Pro.TC KineticRiesz.Pro.ThMain
open KineticRiesz.Impl.LaneA.ThClassStab
open scoped ENNReal NNReal

variable {d q n : ℕ} {hq : 2*q ≤ d} {β A R θ s T : ℝ}
variable {μ h : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

def ordinaryGood (s : ℝ) (hq : 2*q ≤ d) (β A R : ℝ) (K : Set (Pos d))
    (δ T : ℝ) (Φ : ℝ → Phase d → Phase d) (n : ℕ)
    (ε : ℝ≥0∞) (x : Config d n) : Prop :=
  ∃ Y : ℝ → Config d n, Y 0 = x ∧ repError (count β q n) (side β n q) T Φ Y < ε ∧
    (∀ i t, t ∈ Icc (0:ℝ) T → HasDerivWithinAt (fun u => Y u i)
      ((Y t i).2,exactAcc s hq β (fun j => (Y t j).1) i) (Icc 0 T) t) ∧
    (∀ t ∈ Icc (0:ℝ) T, ∀ i, (Y t i).1 ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l (Y t i).1) ∧
    (∀ t ∈ Icc (0:ℝ) T, ∀ i j, i ≠ j → (n:ℝ)^(-A) < gridDist q hq (Y t i).1 (Y t j).1) ∧
    (let a : ℝ := ((d-q:ℕ):ℝ)/2 + orbitExcess d q s
     ∫ t in (0:ℝ)..T, 1 + ⨆ i, (n:ℝ)⁻¹*∑ j ∈ Finset.univ.erase i,
       gridDist q hq (Y t i).1 (Y t j).1 ^ (-a-1)) ≤ (n:ℝ)^(2*R)

theorem actual_lift_equal (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1) (hp : 2 ≤ d-q) (hq0 : 0 < q)
    (hβ : 0 < β) (hβe : β*max (s-q) 0 < 1) (hAβ : A < β) (hA2 : 0 < A+2)
    (hR : 0 < R) (hRθ : R < θ) {K : Set (Pos d)} (hK : IsCompact K) {δ : ℝ}
    (hδ : 0 < δ) (hT : 0 < T) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc (0:ℝ) T, ∀ z w, ‖Φ t z-Φ t w‖ ≤ L*‖z-w‖)
    (hrot : ∀ t ∈ Icc (0:ℝ) T, ∀ a z, Φ t (phaseRotation q hq a z) = phaseRotation q hq a (Φ t z)) :
    ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ≥0∞, ∀ ξ : DataSp d q n (side β n q),
      NoiseOK θ ξ.2.1 ξ.2.2 → ordinaryGood s hq β A R K δ T Φ n ε ξ.1 →
      ∀ e : Fin (count β q n) ≃ Σ i, GridIdx (side β n q i),
      avgError s T Φ (fun j => arrayMap hq ξ (e j)) ≤
        ε + ENNReal.ofReal ((1+L)*Real.exp (-((n:ℝ)^θ)/2)) := by
  filter_upwards [exact_grid_stability (hq:=hq) hq0 hs0 hs hp hβ hβe hAβ hA2 hR hRθ hK hδ hT,
    eventually_gt_atTop (0:ℕ)] with n hstab hn
  rintro ε ξ hnoise ⟨Y,h0,he,hY,hK,hsep,hint⟩ e
  obtain ⟨Z,hZ0,hZend,hZb⟩ := hstab Y hY hK hsep hint ξ h0 hnoise
  have hpath := labelled_path hs0 e Z hZend (side_pos hn) (div_pos hδ Real.pi_pos)
    (fun t ht b b' hbb => (half_pos (lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (hsep t ht b.1 b'.1 hbb))).trans_le ((hZb t ht).2.1 b b' hbb))
    (fun t ht => (hZb t ht).2.2)
  rw [← hZ0]
  exact (lift_bound s hT hL hlip hrot e Y Z hpath (fun t ht => (hZb t ht).1)).trans
    (add_le_add_left he.le _)

theorem tracking_from_ordinary_prob (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (hq0 : 0 < q)
    (hβ : 0 < β) (hβe : β*max (s-q) 0 < 1) (hAβ : A < β) (hA2 : 0 < A+2)
    (hR : 0 < R) (hRθ : R < θ) {K : Set (Pos d)} (hK : IsCompact K) {δ : ℝ}
    (hδ : 0 < δ) (hT : 0 < T) (hmax : ENNReal.ofReal T < rieszTMax s μ) {c : ℝ}
    (hb : BumpWith q hq c h μ) (hΦ : IsRieszCharSol s μ T Φ)
    {κ : ℝ} {P : (n : ℕ) → Measure (DataSp d q n (side β n q))}
    (ha : AdmData hq θ id (fun n => side β n q) P)
    (hlike : LikeCond μ κ id (fun n => side β n q) P)
    (hreps : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n : ℕ => (n:ℝ≥0∞)^κ *
      prodLaw μ n {x | ¬ordinaryGood s hq β A R K δ T Φ n ε x}) atTop (𝓝 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => arrayLaw hq (count β q n) (P n)
      {Z | ε ≤ avgError s T Φ Z}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨ε',hε',hgap⟩ := exists_between hε
  let E (n : ℕ) := {x | ¬ordinaryGood s hq β A R K δ T Φ n ε' x}
  obtain ⟨L,hL,hlip⟩ := reference_lipschitz hd hs0 hs hb hT hmax hΦ
  have hv := actual_lift_equal hs0 hs hp hq0 hβ hβe hAβ hA2 hR hRθ hK hδ hT hL hlip
    (reference_equivariant hd hs0 hs hb hΦ)
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hrate := (exp_noise_zero (hR.trans hRθ) hcast L).const_add ε'
  rw [add_zero] at hrate
  have hlim := ha.2.2.1.add (sublaw_outer ha.1 hlike E (hreps ε' hε'))
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hv,hrate.eventually_lt_const hgap] with n hvn hsmall
  exact marginal_bad_bound (P n) hs0 hΦ (E n)
    (fun ξ hξ hgood e => (hvn ε' ξ hξ (not_not.mp hgood) e).trans_lt hsmall)

end KineticRiesz.Pro.EqualGrid
