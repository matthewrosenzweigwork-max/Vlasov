module

public import KineticRiesz.Pro.ClassArray
public import KineticRiesz.Pro.ClassReference

/-!
Transfer the trajectory error of the representative system to all labels,
uniformly over the relabelling. The initial perturbation is controlled by
the same TC-19 estimate at time zero. No regularity of a measurable choice
of representative solution is used in this deterministic step.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA
open KineticRiesz.Impl.LaneA.ThClassStab

variable {d q n N : ℕ} {s T : ℝ} {hq : 2 * q ≤ d} {side : Fin n → Fin q → ℕ}
variable {Φ : ℝ → Phase d → Phase d}

def avgError (s T : ℝ) (Φ : ℝ → Phase d → Phase d) (Z : Config d N) : ℝ≥0∞ :=
  (N : ℝ≥0∞)⁻¹ * ∑ i, ⨆ t : Icc (0 : ℝ) T,
    edist (particlePath (odeField s 1) T Z t i) (Φ t (Z i))

def repError (N : ℕ) (side : Fin n → Fin q → ℕ) (T : ℝ) (Φ : ℝ → Phase d → Phase d)
    (Ξ : ℝ → Fin n → Phase d) : ℝ≥0∞ :=
  (N : ℝ≥0∞)⁻¹ * ∑ b : Σ i, GridIdx (side i),
    ⨆ t : Icc (0 : ℝ) T, edist (Ξ t b.1) (Φ t (Ξ 0 b.1))

theorem lift_bound (s : ℝ) (hT : 0 < T) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc (0 : ℝ) T, ∀ z w, ‖Φ t z - Φ t w‖ ≤ L * ‖z - w‖)
    (heq : ∀ t ∈ Icc (0 : ℝ) T, ∀ α z, Φ t (phaseRotation q hq α z) = phaseRotation q hq α (Φ t z))
    (e : Fin N ≃ Σ i, GridIdx (side i)) (Ξ : ℝ → Fin n → Phase d)
    (Z : ℝ → (Σ i, GridIdx (side i)) → Phase d)
    (hpath : ∀ t : Icc (0 : ℝ) T,
      particlePath (odeField s 1) T (fun i => Z 0 (e i)) t = fun i => Z t (e i))
    {r : ℝ} (hclose : ∀ t ∈ Icc (0 : ℝ) T, ∀ b : Σ i, GridIdx (side i),
      ‖Z t b - phaseRotation q hq (gridAngle b.2) (Ξ t b.1)‖ ≤ r) :
    avgError s T Φ (fun i => Z 0 (e i)) ≤ repError N side T Φ Ξ + ENNReal.ofReal ((1 + L) * r) := by
  let E : (Σ i, GridIdx (side i)) → ℝ≥0∞ := fun b =>
    ⨆ t : Icc (0 : ℝ) T, edist (Ξ t b.1) (Φ t (Ξ 0 b.1))
  let R := ENNReal.ofReal ((1 + L) * r)
  have hpt (i : Fin N) : (⨆ t : Icc (0 : ℝ) T,
      edist (particlePath (odeField s 1) T (fun j => Z 0 (e j)) t i) (Φ t (Z 0 (e i)))) ≤ E (e i) + R := by
    refine iSup_le fun t => ?_
    rw [hpath t]
    let b := e i
    let U := LemEst.phRot q hq (gridAngle b.2)
    have h1 : ‖Z t b - U (Ξ t b.1)‖ ≤ r := hclose _ t.2 b
    have h0 : ‖Z 0 b - U (Ξ 0 b.1)‖ ≤ r := hclose 0 ⟨le_rfl, hT.le⟩ b
    have h2 : ‖U (Ξ t b.1) - Φ t (U (Ξ 0 b.1))‖ = ‖Ξ t b.1 - Φ t (Ξ 0 b.1)‖ := by
      rw [show Φ t (U (Ξ 0 b.1)) = U (Φ t (Ξ 0 b.1)) from heq _ t.2 _ _, ← map_sub, U.norm_map]
    have h3 : ‖Φ t (U (Ξ 0 b.1)) - Φ t (Z 0 b)‖ ≤ L * r :=
      (hlip _ t.2 _ _).trans (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).le.trans h0) hL)
    refine le_trans ?_ (add_le_add_left (le_iSup (fun u : Icc (0 : ℝ) T =>
      edist (Ξ u b.1) (Φ u (Ξ 0 b.1))) t) R)
    unfold R
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    apply le_trans _ ENNReal.ofReal_add_le
    apply ENNReal.ofReal_le_ofReal
    change ‖Z t b - Φ t (Z 0 b)‖ ≤ _
    linarith [norm_sub_le_norm_sub_add_norm_sub (Z t b) (U (Ξ t b.1)) (Φ t (Z 0 b)),
      norm_sub_le_norm_sub_add_norm_sub (U (Ξ t b.1)) (Φ t (U (Ξ 0 b.1))) (Φ t (Z 0 b))]
  unfold avgError
  refine (mul_le_mul_right (Finset.sum_le_sum fun i _ => hpt i) _).trans ?_
  rw [Finset.sum_add_distrib, Equiv.sum_comp e E, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _))

/-- Good representative configurations at accuracy ε. All inequalities are
in the physical variables, including the separation among exceptional grids. -/
def repGood (s : ℝ) (hq : 2 * q ≤ d) (lam A A' A'' R : ℝ)
    (K : Set (Pos d)) (δ T Csp : ℝ) (Φ : ℝ → Phase d → Phase d)
    (N m : ℕ) (side : Fin n → Fin q → ℕ) (ε : ℝ≥0∞) (x : Fin n → Phase d) : Prop :=
  ∃ (spec exc : Finset (Fin n)), spec ⊆ exc ∧
    (∀ i, i ∉ exc → ∀ l, side i l = m) ∧
    (∀ i ∈ spec, ∀ l, |(side i l : ℝ) - m| ≤ Csp * Real.sqrt m) ∧
    (∀ i ∈ exc \ spec, ∀ l, |(side i l : ℝ) - m| ≤ Csp * (n : ℝ) ^ lam) ∧
    ∃ (Ξ : ℝ → Fin n → Phase d), Ξ 0 = x ∧ repError N side T Φ Ξ < ε ∧
    let nr : ℝ := n
    let a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s
    let Jr : Fin n → Fin n → Pos d → Pos d → Pos d := fun i j u u' =>
      if i ∉ exc ∧ j ∉ exc then
        (Fintype.card (GridIdx (side j)) : ℝ)⁻¹ •
          ∑ α' : GridIdx (side j), rieszForce s (u - planeRotation q hq (gridAngle α') u')
      else angAvgForce s q hq u u'
    let Λ : ℝ → ℝ := fun t =>
      1 + ⨆ i, nr⁻¹ * ∑ j ∈ Finset.univ.erase i, gridDist q hq (Ξ t i).1 (Ξ t j).1 ^ (-a - 1)
    -- eq:reps on [0,T]
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun t' => Ξ t' i)
      ((Ξ t i).2, selfForce s q hq N (side i) (Ξ t i).1 +
        ∑ j ∈ Finset.univ.erase i, gridWeight N side j • Jr i j (Ξ t i).1 (Ξ t j).1) (Icc 0 T) t) ∧
    -- σ > T: the comparison region up to T
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i, (Ξ t i).1 ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l (Ξ t i).1) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → nr ^ (-A) < gridDist q hq (Ξ t i).1 (Ξ t j).1) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → (i ∈ exc ∨ j ∈ exc) →
      nr ^ (-A') < gridDist q hq (Ξ t i).1 (Ξ t j).1) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → (i ∈ spec ∨ j ∈ spec) →
      nr ^ (-A'') < gridDist q hq (Ξ t i).1 (Ξ t j).1) ∧
    IntervalIntegrable Λ volume 0 T ∧ ∫ t in (0 : ℝ)..T, Λ t ≤ nr ^ (2 * R)

variable {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ} {β η lam A A' A'' R θ : ℝ}

theorem tc19_eventual_bound (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4) (hq0 : 0 < q)
    (hP : PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    {K : Set (Pos d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) (hT : 0 < T) (Csp : ℝ)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc (0 : ℝ) T, ∀ z w, ‖Φ t z - Φ t w‖ ≤ L * ‖z - w‖)
    (heq : ∀ t ∈ Icc (0 : ℝ) T, ∀ α z, Φ t (phaseRotation q hq α z) = phaseRotation q hq α (Φ t z)) :
    ∀ᶠ N in atTop, ∀ ε : ℝ≥0∞, ∀ ξ : DataSp d q (nG N) (sd N),
      NoiseOK θ ξ.2.1 ξ.2.2 →
      repGood s hq lam A A' A'' R K δ T Csp Φ N (m N) (sd N) ε ξ.1 →
      ∀ e : Fin N ≃ Σ i, GridIdx (sd N i),
      avgError s T Φ (fun i => arrayMap hq ξ (e i)) ≤
        ε + ENNReal.ofReal ((1 + L) * Real.exp (-((nG N : ℝ) ^ θ) / 2)) := by
  obtain ⟨c, N₀, hc, hst⟩ := tc19_stability d q s hq hd hs0 hsd hp horb hq0 β η lam A A' A'' R θ
    nG sd m hP hG K hK δ T hδ hT Csp
  obtain ⟨_, hgrid⟩ := hG.2
  filter_upwards [eventually_ge_atTop N₀, hgrid] with N hN hg
  rintro ε ξ hnoise
    ⟨spec, exc, hse, hcube, hsp, hex, Ξ, hx, herr, hder, hK', hA, hA', hA'', hI, hΛ⟩ e
  obtain ⟨⟨Z, hZ⟩, hclose⟩ := hst N hN spec exc hse hcube hsp hex Ξ hder hK' hA hA' hA''
    hI hΛ ξ.2 hnoise
  have hZ0 : Z 0 = arrayMap hq ξ := by rw [hZ.1, hx]
  have hpath := labelled_path hs0 e Z hZ.2 hg.1 hc (fun t ht b b' hbb => by
    have hpos : 0 < gridDist q hq (Ξ t b.1).1 (Ξ t b'.1).1 :=
      lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hA t ht b.1 b'.1 hbb)
    exact (half_pos hpos).trans_le ((hclose Z hZ t ht).2.1 b b' hbb))
    (fun t ht => (hclose Z hZ t ht).2.2)
  rw [← hZ0]
  exact (lift_bound s hT hL hlip heq e Ξ Z hpath (fun t ht => (hclose Z hZ t ht).1)).trans
    (add_le_add_left herr.le _)

end KineticRiesz.Pro.Class
