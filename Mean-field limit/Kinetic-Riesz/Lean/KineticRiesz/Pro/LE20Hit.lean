module

public import KineticRiesz.Pro.LE20Mass
public import KineticRiesz.Impl.LaneZ.LemEst.FlowMeas
public import KineticRiesz.Impl.LaneP.LemEst.LE10f
public import KineticRiesz.Impl.LaneT.LemEst.VelGrid

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

noncomputable section

variable {d n q : ℕ} {s : ℝ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
  {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {t : ℝ}

@[expose] def le20Hit (q : ℕ) (hq : 2 * q ≤ d) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i j : Fin n)
    (t Tst b u : ℝ) (z z' : Phase d) : ℝ≥0∞ :=
  if gridDist q hq (Ψ i t (max t (min (t + u) Tst)) z).1 (Ψ j t (max t (min (t + u) Tst)) z').1 ≤ 2*b
  then 1 else 0

theorem le20Hit_meas (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (ht : t ∈ Icc (0 : ℝ) Tst)
    (i j : Fin n) (b : ℝ) :
    Measurable (fun p : ℝ × Phase d × Phase d => le20Hit q hq Ψ i j t Tst b p.1 p.2.1 p.2.2) := by
  have hi := (KineticRiesz.Impl.LaneZ.LemEst.measurable_flow_uncurry hΨ i ht).fst.comp
    (by fun_prop : Measurable (fun p : ℝ × Phase d × Phase d => (p.1, p.2.1)))
  have hj := (KineticRiesz.Impl.LaneZ.LemEst.measurable_flow_uncurry hΨ j ht).fst.comp
    (by fun_prop : Measurable (fun p : ℝ × Phase d × Phase d => (p.1, p.2.2)))
  have hD := (continuous_gridDist q hq).measurable.comp (hi.prodMk hj)
  exact Measurable.ite (measurableSet_le hD measurable_const) measurable_const measurable_const

theorem le20_hit (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    {R Rr C14 a b u : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (i j : Fin n)
    (hR : 0 ≤ R) (hRr : 0 ≤ Rr) (hC14 : 0 ≤ C14) (ha : 0 ≤ a)
    (hap : a < ((d-q : ℕ) : ℝ)) (hb : 0 < b) (hu : 0 < u)
    (htu : t + u ≤ Tst) (hρ : 2*b + 4*R*u ≤ 1)
    {K : Set (Pos d)} (hr : ∀ x ∈ K, ∀ l, planeRadius q hq l x ≤ Rr)
    (hS : ∀ l, ∀ τ ∈ Icc (0 : ℝ) Tst, ∀ z, compDens f₀ Ψ l τ z ≠ 0 → z.1 ∈ K ∧ ‖z‖ ≤ R)
    (hvel : ∀ x ∈ K, ∀ p : Pos d, (∀ l, planeRadius q hq l p ≤ Rr) →
      volume {v : Pos d | v ∈ closedBall (0 : Pos d) R ∧
        gridDist q hq (Ψ i t (t+u) (x,v)).1 p ≤ 2*b} ≤
        ENNReal.ofReal (C14 * kerMin ((d-q : ℕ) : ℝ) (u/b))) :
    (∫⁻ z', ∫⁻ z, le20Weight q hq a (compDens f₀ Ψ i t) (compDens f₀ Ψ j t) z z' *
      le20Hit q hq Ψ i j t Tst b u z z') ≤
        ENNReal.ofReal (le20Cost ((d-q : ℕ) : ℝ) a R (le20Vol d R) C14 (le20A d q Rr)
          (le20Theta a ((d-q : ℕ) : ℝ)) b u) := by
  have hU : t + u ∈ Icc (0 : ℝ) Tst := ⟨add_nonneg ht.1 hu.le, htu⟩
  have hcl : max t (min (t+u) Tst) = t + u := by rw [min_eq_left htu, max_eq_right (by linarith)]
  have htr : ∀ l, ∀ z, 0 < compDens f₀ Ψ l t z → ∀ τ ∈ Icc t (t + u),
      (Ψ l t τ z).1 ∈ K ∧ ‖Ψ l t τ z‖ ≤ R := by
    intro l z hz τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) Tst := ⟨ht.1.trans hτ.1, hτ.2.trans htu⟩
    apply hS l τ hτ'
    rw [compDens_transport hΨ l ht hτ' z]
    exact hz.ne'
  have hdisp : ∀ l, ∀ z, 0 < compDens f₀ Ψ l t z → ‖(Ψ l t (t+u) z).1 - z.1‖ ≤ R * u :=
    fun l z hz => norm_pos_sub_le hΨ l ht z hu.le htu
      (fun τ hτ => (norm_snd_le _).trans (htr l z hz τ hτ).2)
  unfold le20Cost
  rw [mul_assoc (le20Vol d R)]
  apply le20_ball
  intro z' hz'
  have hg' : 0 < compDens f₀ Ψ j t z' := by
    by_contra h
    apply hz'
    simp [le20Weight, h]
  obtain ⟨hK', hR'⟩ := hS j t ht z' hg'.ne'
  refine ⟨hR', ?_⟩
  let S := {z : Phase d | 0 < compDens f₀ Ψ i t z}
  have hs : ∀ z ∈ S, z.1 ∈ K ∧ ‖z.2‖ ≤ R := by
    intro z hz
    obtain ⟨hKz, hRz⟩ := hS i t ht z (ne_of_gt hz)
    exact ⟨hKz, (norm_snd_le z).trans hRz⟩
  have hloc : ∀ z ∈ S, gridDist q hq (Ψ i t (t+u) z).1 (Ψ j t (t+u) z').1 ≤ 2*b →
      gridDist q hq z.1 z'.1 ≤ 2*b + 4*R*u := by
    intro z hz hD
    refine (gridDist_loc q hq z.1 z'.1 (Ψ i t (t+u) z).1 (Ψ j t (t+u) z').1).trans ?_
    linarith [hdisp i z hz, hdisp j z' hg']
  have hr' := hr _ (htr j z' hg' (t + u) ⟨by linarith, le_rfl⟩).1
  refine le_trans ?_ (slice_core q hq S K R hs (fun z => (Ψ i t (t+u) z).1)
    (fun z => (Ψ j t (t+u) z).1) (b := b) ha hap (by positivity) hρ
    (mul_nonneg hC14 (kerMin_nonneg _ _)) hRr z' (hr _ hK') hloc ?_)
  · apply lintegral_mono
    intro z
    simp only [le20Weight, hg', and_true, le20Hit, hcl, Set.indicator, mem_ofPred_eq, S]
    by_cases hz : 0 < compDens f₀ Ψ i t z <;> by_cases hD : gridDist q hq (Ψ i t (t+u) z).1 (Ψ j t (t+u) z').1 ≤ 2*b <;> simp [hz, hD]
  · intro x hx
    refine le_trans (measure_mono ?_) (hvel x hx _ hr')
    exact fun v hv => ⟨mem_closedBall_zero_iff.mpr hv.1, hv.2⟩

end

end KineticRiesz.Impl.LaneP.LemEst
