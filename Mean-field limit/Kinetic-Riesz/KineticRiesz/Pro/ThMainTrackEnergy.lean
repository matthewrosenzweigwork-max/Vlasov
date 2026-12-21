module

public import KineticRiesz.Pro.ThMainEnergy
public import KineticRiesz.Impl.LaneB.LemStatsB

/-! Deterministic particle estimate for the restoring product.  Compare the
initial and final logarithms before integration, including when the spatial
logarithmic moment is infinite.  Manuscript, lines 5610–5674. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF KineticRiesz.LaneG MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d N : ℕ} {s T : ℝ}

def modEnergy (s : ℝ) (Z : Config d N) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
    ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      max 0 (rieszPotential s ((Z p.1).1 - (Z p.2).1))

theorem modEnergy_nonneg (s : ℝ) (Z : Config d N) : 0 ≤ modEnergy s Z :=
  add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_max_left _ _))

theorem potential_change_le (hs : 0 ≤ s) (x y : Pos d) :
    rieszPotential s x - rieszPotential s y ≤ max 0 (rieszPotential s x) + ‖y - x‖ := by
  have h := le_max_right 0 (rieszPotential s x)
  rcases hs.eq_or_lt with h0 | hp
  · subst s
    simp only [rieszPotential, ite_true] at h ⊢
    have hdist := norm_sub_norm_le y x
    by_cases hy : y = 0
    · rw [hy, norm_zero, Real.log_zero]; linarith [norm_nonneg (0 - x)]
    have hY := norm_pos_iff.mpr hy
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · linarith [Real.log_le_sub_one_of_pos hY]
    have hX : 0 < ‖x‖ := by linarith
    have ht := Real.log_le_sub_one_of_pos (div_pos hY hX)
    rw [Real.log_div hY.ne' hX.ne'] at ht
    have hle : ‖y‖ / ‖x‖ ≤ 1 + ‖y - x‖ := by
      rw [div_le_iff₀ hX]
      nlinarith [mul_le_mul_of_nonneg_left hx.le (norm_nonneg (y - x))]
    linarith [le_max_left (0:ℝ) (-Real.log ‖x‖)]
  · linarith [rieszPotential_nonneg_of_pos hp y, norm_nonneg (y - x)]

def speedSum (Z : Config d N) : ℝ := ∑ i, ‖(Z i).2‖ ^ 2

def pairs (N : ℕ) := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)

theorem group_pairs (s c : ℝ) (Z : Config d N) :
    groupEnergy s c Z = speedSum Z / 2 +
      c * ∑ p ∈ pairs N, rieszPotential s ((Z p.1).1 - (Z p.2).1) := by
  let F := fun p : Fin N × Fin N => rieszPotential s ((Z p.1).1 - (Z p.2).1)
  have hswap (p : Fin N × Fin N) : F p.swap = F p := by
    simp only [F, Prod.fst_swap, Prod.snd_swap, rieszPotential, norm_sub_rev (Z p.2).1 (Z p.1).1]
  have hh := Impl.LaneB.LemStats.sum_ne_eq_sum_lt F
  simp only [hswap, Finset.sum_add_distrib] at hh
  have hleft :
      (∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), rieszPotential s ((Z i).1 - (Z j).1)) =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2), F p := by
    simp only [Finset.sum_filter, Fintype.sum_prod_type, F]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      by_cases e : i = j
      · simp [e]
      · simp [e, Ne.symm e]
  rw [groupEnergy, hleft, hh, ← Finset.sum_div]
  unfold speedSum pairs F
  ring

theorem speedSum_le (hs : 0 ≤ s) (hN : 0 < N) {Z Y : Config d N}
    (he : groupEnergy s (1 / (N:ℝ)) Y = groupEnergy s (1 / (N:ℝ)) Z) :
    speedSum Y / 2 ≤ (N:ℝ) * modEnergy s Z + 2 * ∑ i, ‖(Y i).1 - (Z i).1‖ := by
  let D := fun i => ‖(Y i).1 - (Z i).1‖
  let P := fun W : Config d N => fun p : Fin N × Fin N =>
    rieszPotential s ((W p.1).1 - (W p.2).1)
  have hsum :
      (∑ p ∈ pairs N, P Z p) - (∑ p ∈ pairs N, P Y p) ≤
        (∑ p ∈ pairs N, max 0 (P Z p)) + 2 * (N:ℝ) * (∑ i, D i) := by
    rw [← Finset.sum_sub_distrib]
    have haux : (∑ p ∈ pairs N, (D p.1 + D p.2)) ≤ 2 * (N:ℝ) * (∑ i, D i) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (pairs N))
        (fun p _ _ => show 0 ≤ D p.1 + D p.2 from add_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
      simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      exact le_of_eq (by ring)
    refine le_trans ?_ (add_le_add le_rfl haux)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => (potential_change_le hs _ _).trans (add_le_add le_rfl ?_)
    rw [show (Y p.1).1 - (Y p.2).1 - ((Z p.1).1 - (Z p.2).1) =
      (Y p.1).1 - (Z p.1).1 - ((Y p.2).1 - (Z p.2).1) by abel]
    exact norm_sub_le _ _
  rw [group_pairs, group_pairs] at he
  change speedSum Y / 2 + 1 / (N:ℝ) * (∑ p ∈ pairs N, P Y p) =
    speedSum Z / 2 + 1 / (N:ℝ) * (∑ p ∈ pairs N, P Z p) at he
  have hn : (0:ℝ) < N := by positivity
  have hz : (N:ℝ) * modEnergy s Z = speedSum Z / 2 +
      (1 / (N:ℝ)) * ∑ p ∈ pairs N, max 0 (P Z p) := by
    unfold modEnergy speedSum P pairs
    field_simp
  have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (N:ℝ) by positivity)
  rw [mul_add, ← mul_assoc, show (1 / (N:ℝ)) * (2 * N) = 2 by field_simp] at hh
  rw [hz]
  change speedSum Y / 2 ≤ _ + 2 * ∑ i, D i
  linarith

#print axioms potential_change_le
#print axioms speedSum_le

def moveSum (Z Y : Config d N) : ℝ := ∑ i, ‖(Y i).1 - (Z i).1‖ ^ 2

theorem moveSum_le {Z : Config d N} {w : ℝ → Config d N}
    (hw : IsCFSolution (odeField s 1) T Z w) {u : ℝ}
    (hu : ∀ t ∈ Icc (0 : ℝ) T, speedSum (w t) ≤ speedSum (w u))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : moveSum Z (w t) ≤ T^2 * speedSum (w u) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => Pos d)).symm.toContinuousLinearMap
  let X := fun t => L (fun i => (w t i).1)
  let V := fun t => L (fun i => (w t i).2)
  have hder : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt X (V t) (Icc 0 T) t := by
    intro t ht
    refine L.hasFDerivAt.comp_hasDerivWithinAt t (f := fun a i => (w a i).1)
      (f' := fun i => (w t i).2) (hasDerivWithinAt_pi.2 fun i => ?_)
    exact (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.1 (hw.2.2 t ht) i)
  have hv (t : ℝ) : ‖V t‖ ^ 2 = speedSum (w t) := PiLp.norm_sq_eq_of_L2 _ _
  have hb : ∀ t ∈ Icc (0 : ℝ) T, ‖V t‖ ≤ ‖V u‖ := by
    intro t ht
    exact le_of_sq_le_sq (by rw [hv, hv]; exact hu t ht) (norm_nonneg _)
  have hpos := norm_image_sub_le_of_norm_deriv_le_segment' hder (fun t ht => hb t (Ico_subset_Icc_self ht)) t ht
  rw [sub_zero] at hpos
  have hbd : ‖X t - X 0‖ ≤ ‖V u‖ * T :=
    hpos.trans (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _))
  have hx : ‖X t - X 0‖ ^ 2 = moveSum Z (w t) := by
    rw [PiLp.norm_sq_eq_of_L2, ← hw.1]
    rfl
  rw [← hx, ← hv, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hbd _

theorem particle_max (hs : 0 ≤ s) (hT : 0 < T) (hN : 0 < N)
    {Z : Config d N} {w : ℝ → Config d N}
    (hw : IsCFSolution (odeField s 1) T Z w) :
    ∃ K : ℝ, K ≤ 4 * (N:ℝ) * modEnergy s Z + 16 * (N:ℝ) * T^2 ∧
      ∀ t ∈ Icc (0:ℝ) T, speedSum (w t) ≤ K ∧ moveSum Z (w t) ≤ T^2 * K := by
  have hcw : ContinuousOn w (Icc 0 T) := fun t ht => (hw.2.2 t ht).continuousWithinAt
  have hcs : Continuous (speedSum (d := d) (N := N)) := by unfold speedSum; fun_prop
  obtain ⟨u, hum, hu⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) (hcs.comp_continuousOn hcw)
  have hv : ∀ t ∈ Icc (0:ℝ) T, speedSum (w t) ≤ speedSum (w u) := fun t ht => hu ht
  refine ⟨speedSum (w u), ?_, fun t ht => ⟨hv t ht, moveSum_le hw hv ht⟩⟩
  have he := groupEnergy_eq s (1 / (N:ℝ)) (γ := w) (a := 0) (b := T)
    (fun t ht => ⟨hw.2.1 t ht, hw.2.2 t ht⟩) u hum
  rw [hw.1] at he
  have hspd := speedSum_le hs hN he
  let D := ∑ i, ‖(w u i).1 - (Z i).1‖
  have hC : D^2 ≤ (N:ℝ) * moveSum Z (w u) := by
    simpa [D, moveSum] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin N => (1:ℝ)) (fun i => ‖(w u i).1 - (Z i).1‖)
  have hC' := hC.trans (mul_le_mul_of_nonneg_left (moveSum_le hw hv hum) (Nat.cast_nonneg N))
  have hK : 0 ≤ speedSum (w u) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : D ≤ speedSum (w u) / 8 + 2 * (N:ℝ) * T ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith only [hC', sq_nonneg (speedSum (w u) / 8 - 2 * (N:ℝ) * T ^ 2)]
  change speedSum (w u) / 2 ≤ _ + 2 * D at hspd
  linarith only [hD, hspd]

#print axioms particle_max
