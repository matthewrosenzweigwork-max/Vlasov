module

public import KineticRiesz.Impl.LaneF.GridJ
public import KineticRiesz.Impl.DensityGap
public import KineticRiesz.Frozen.Shared.IsRotationAdmissible
public import KineticRiesz.Frozen.Shared.phaseRotation

/-!
# th:main approximation chain, X5a.1-X5a.2 (source l.9175-9180, sec:rough)

X5a.1: the nonnegative invariant lower semicontinuous representative `g⁺ = max g 0` of an
`IsRotationAdmissible` datum, bounded by its first slab sum (eq:slabs, l.346-347).

X5a.2: the inf-convolution `h_j z = inf_{z'} (g z' + j |z - z'|)` (l.9175-9180): nonnegative, at most `g`,
`j`-Lipschitz, monotone in `j`, invariant under the plane rotations, equal to `g` once `j` dominates a
Lipschitz constant of `g`, and increasing pointwise to `g` for lower semicontinuous bounded `g`.
The distance is that of `Phase d` (product norm), which the rotations preserve.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5a

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Rotations: inverse and isometry -/

theorem planeRotation_neg_apply (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) :
    planeRotation q hq (-α) (planeRotation q hq α x) = x := by
  ext c
  by_cases hc : 2 * q ≤ c.val
  · rw [LaneF.planeRotation_rest q hq _ _ c hc, LaneF.planeRotation_rest q hq _ _ c hc]
  · replace hc : c.val < 2 * q := not_le.1 hc
    obtain ⟨j, hj | hj⟩ : ∃ j : Fin q, c = ⟨2 * j.val, by have := j.isLt; omega⟩ ∨
        c = ⟨2 * j.val + 1, by have := j.isLt; omega⟩ := by
      refine ⟨⟨c.val / 2, by omega⟩, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one c.val with h | h
      · exact Or.inl (Fin.ext (by simp; omega))
      · exact Or.inr (Fin.ext (by simp; omega))
    · rw [hj]
      rw [LaneF.planeRotation_even, LaneF.planeRotation_even, LaneF.planeRotation_odd]
      simp only [Pi.neg_apply, Real.cos_neg, Real.sin_neg]
      linear_combination x.ofLp ⟨2 * j.val, by have := j.isLt; omega⟩ * Real.sin_sq_add_cos_sq (α j)
    · rw [hj]
      rw [LaneF.planeRotation_odd, LaneF.planeRotation_even, LaneF.planeRotation_odd]
      simp only [Pi.neg_apply, Real.cos_neg, Real.sin_neg]
      linear_combination x.ofLp ⟨2 * j.val + 1, by have := j.isLt; omega⟩ * Real.sin_sq_add_cos_sq (α j)

theorem phaseRotation_neg_apply (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (z : Phase d) :
    phaseRotation q hq (-α) (phaseRotation q hq α z) = z := by
  simp only [phaseRotation, planeRotation_neg_apply]

theorem phaseRotation_apply_neg (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (z : Phase d) :
    phaseRotation q hq α (phaseRotation q hq (-α) z) = z := by
  simpa using phaseRotation_neg_apply q hq (-α) z

theorem dist_planeRotation (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x y : Pos d) :
    dist (planeRotation q hq α x) (planeRotation q hq α y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← LaneF.rotCLM_apply, ← LaneF.rotCLM_apply, ← map_sub,
    LaneF.rotCLM_apply, LaneF.norm_planeRotation]

theorem dist_phaseRotation (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (z w : Phase d) :
    dist (phaseRotation q hq α z) (phaseRotation q hq α w) = dist z w := by
  simp only [phaseRotation, Prod.dist_eq, dist_planeRotation]

/-! ### X5a.1: the representative `g⁺` -/

theorem ofReal_max_zero (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

theorem edist_max_zero_le (a b : ℝ) : edist (max a 0) (max b 0) ≤ edist a b := by
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_max_sub_max_le_abs a b 0)

/-- X5a.1. The representative used by the approximation: nonnegative, lower semicontinuous, invariant,
a.e. equal to `f₀`, bounded, with both slab sums of eq:slabs finite. -/
theorem exists_rep {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
    (hf₀ : IsRotationAdmissible s q hq f₀) :
    ∃ g : Phase d → ℝ, LowerSemicontinuous g ∧ g =ᵐ[volume] f₀ ∧ (∀ z, 0 ≤ g z) ∧
      (∀ α z, g (phaseRotation q hq α z) = g z) ∧
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤ ∧
      (∃ S : ℝ, 0 ≤ S ∧ ∀ z, g z ≤ S) ∧
      ((d : ℝ) - 2 < s → (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
        ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤) := by
  obtain ⟨⟨hf0, -, -⟩, -, g, hlsc, hgf, hinv, hsup, hlip⟩ := hf₀
  have hsup' : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (max (g z) 0)) < ⊤ := by
    simpa only [ofReal_max_zero] using hsup
  refine ⟨fun z => max (g z) 0, hlsc.sup lowerSemicontinuous_const, ?_, fun z => le_max_right _ _,
    fun α z => by simp only [hinv], hsup', ?_, fun hs => lt_of_le_of_lt ?_ (hlip hs)⟩
  · filter_upwards [hgf] with z hz
    rw [hz, max_eq_left (hf0 z)]
  · refine ⟨(∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (max (g z) 0)).toReal,
      ENNReal.toReal_nonneg, fun z => ?_⟩
    set ν₀ := IntFlow.roundIdx z
    have h1 : ENNReal.ofReal (max (g z) 0) ≤
        ∑' ν : Fin d → ℤ, ⨆ w ∈ velocitySlab ν, ENNReal.ofReal (max (g w) 0) :=
      (le_iSup₂ (f := fun w (_ : w ∈ velocitySlab ν₀) =>
        ENNReal.ofReal (max (g w) 0)) z (IntFlow.mem_slab_round z)).trans
        (ENNReal.le_tsum (f := fun ν => ⨆ w ∈ velocitySlab ν, ENNReal.ofReal (max (g w) 0)) ν₀)
    exact (ENNReal.ofReal_le_iff_le_toReal hsup'.ne).1 h1
  · exact ENNReal.tsum_le_tsum fun ν => iSup₂_mono fun z _ => iSup₂_mono fun z' _ =>
      iSup_mono fun _ => ENNReal.div_le_div_right (edist_max_zero_le _ _) _

/-! ### X5a.2: the inf-convolution `h_j` -/

/-- `h_j z = inf_{z'} (g z' + j |z - z'|)` (l.9176). -/
noncomputable def infConv (g : Phase d → ℝ) (j : ℝ) (z : Phase d) : ℝ :=
  ⨅ w, g w + j * dist z w

section infConv

variable {g : Phase d → ℝ} {j : ℝ}

theorem bddBelow_infConv (hg : ∀ z, 0 ≤ g z) (hj : 0 ≤ j) (z : Phase d) :
    BddBelow (range fun w => g w + j * dist z w) :=
  ⟨0, by rintro _ ⟨w, rfl⟩; exact add_nonneg (hg w) (mul_nonneg hj dist_nonneg)⟩

theorem infConv_le (hg : ∀ z, 0 ≤ g z) (hj : 0 ≤ j) (z w : Phase d) :
    infConv g j z ≤ g w + j * dist z w :=
  ciInf_le (bddBelow_infConv hg hj z) w

theorem infConv_le_self (hg : ∀ z, 0 ≤ g z) (hj : 0 ≤ j) (z : Phase d) : infConv g j z ≤ g z := by
  simpa using infConv_le hg hj z z

theorem infConv_nonneg (hg : ∀ z, 0 ≤ g z) (hj : 0 ≤ j) (z : Phase d) : 0 ≤ infConv g j z :=
  le_ciInf fun w => add_nonneg (hg w) (mul_nonneg hj dist_nonneg)

theorem le_infConv {a : ℝ} {z : Phase d} (h : ∀ w, a ≤ g w + j * dist z w) : a ≤ infConv g j z :=
  le_ciInf h

theorem lipschitzWith_infConv (hg : ∀ z, 0 ≤ g z) (hj : 0 ≤ j) :
    LipschitzWith (Real.toNNReal j) (infConv g j) := by
  refine LipschitzWith.of_le_add_mul' j fun x y => ?_
  have : infConv g j x - j * dist x y ≤ infConv g j y := le_infConv fun w => by
    have h1 := infConv_le hg hj x w
    have h2 := dist_triangle x y w
    nlinarith [mul_le_mul_of_nonneg_left h2 hj]
  linarith

theorem infConv_mono (hg : ∀ z, 0 ≤ g z) (hj : 0 ≤ j) {j' : ℝ} (hjj : j ≤ j') (z : Phase d) :
    infConv g j z ≤ infConv g j' z :=
  le_infConv fun w => (infConv_le hg hj z w).trans
    (by gcongr)

theorem infConv_phaseRotation {q : ℕ} {hq : 2 * q ≤ d} (hg : ∀ z, 0 ≤ g z) (hj : 0 ≤ j)
    (hinv : ∀ α z, g (phaseRotation q hq α z) = g z) (α : Fin q → ℝ) (z : Phase d) :
    infConv g j (phaseRotation q hq α z) = infConv g j z := by
  refine le_antisymm (le_infConv fun w => ?_) (le_infConv fun w => ?_)
  · have := infConv_le hg hj (phaseRotation q hq α z) (phaseRotation q hq α w)
    rwa [hinv, dist_phaseRotation] at this
  · have := infConv_le hg hj z (phaseRotation q hq (-α) w)
    rwa [hinv, ← dist_phaseRotation q hq α, phaseRotation_apply_neg] at this

theorem infConv_eq_of_lipschitz {L : ℝ≥0} (hg : ∀ z, 0 ≤ g z) (hL : LipschitzWith L g)
    (hLj : (L : ℝ) ≤ j) (z : Phase d) : infConv g j z = g z := by
  have hj : 0 ≤ j := L.2.trans hLj
  refine le_antisymm (infConv_le_self hg hj z) (le_infConv fun w => ?_)
  have h1 : g z - g w ≤ L * dist z w := (le_abs_self _).trans (by
    simpa [Real.dist_eq] using hL.dist_le_mul z w)
  nlinarith [mul_le_mul_of_nonneg_right hLj (dist_nonneg (x := z) (y := w))]

/-- `h_j ↑ g` pointwise (l.9178-9180): approximate minimizers lie within `S/j` of `z`, and `g` is
lower semicontinuous. -/
theorem tendsto_infConv (hg : ∀ z, 0 ≤ g z) (hlsc : LowerSemicontinuous g) {S : ℝ}
    (hS : ∀ z, g z ≤ S) (z : Phase d) :
    Tendsto (fun n : ℕ => infConv g n z) atTop (𝓝 (g z)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun n =>
    (infConv_le_self hg n.cast_nonneg z).trans_lt hb⟩
  set a' := (a + g z) / 2 with ha'
  have haa : a < a' := by rw [ha']; linarith
  have hag : a' < g z := by rw [ha']; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hlsc z a' hag)
  obtain ⟨N, hN⟩ := exists_nat_gt (S / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine haa.trans_le (le_infConv fun w => ?_)
  by_cases hw : dist w z < δ
  · exact (hball hw).le.trans (le_add_of_nonneg_right (mul_nonneg n.cast_nonneg dist_nonneg))
  · replace hw : δ ≤ dist w z := not_lt.1 hw
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : S < N * δ := by rwa [div_lt_iff₀ hδ] at hN
    have h2 : (N : ℝ) * δ ≤ n * dist z w := by
      rw [dist_comm]; exact mul_le_mul hNn hw hδ.le n.cast_nonneg
    have h3 : a' ≤ S := hag.le.trans (hS z)
    linarith [hg w]

end infConv

end KineticRiesz.Impl.LaneE.X5a
