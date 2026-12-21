module
public import KineticRiesz.Ext.KRRec.Track
public import KineticRiesz.Ext.KRReview.Ball
public import KineticRiesz.LaneG.FailureContScale
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure
variable {K : ℕ} {τ : Fin n → ℝ}

@[expose] def cost (d N K : ℕ) (ℓ : ℝ) :=
  (Fintype.card (Codes N d K) : ℝ) * (10/ℓ) ^ (N*(2*d))

lemma cost_nonneg (hℓ : 0 < ℓ) : 0 ≤ cost d N K ℓ := by unfold cost; positivity

lemma vol_ball (x y : Config d N) (r : ℝ) (hℓ : 0 < ℓ) :
    volume (ball y (10/ℓ*r)) = ENNReal.ofReal ((10/ℓ) ^ (N*(2*d))) * volume (ball x r) := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have : (volume : Measure (Config d N)).IsAddHaarMeasure := by
    rw [volume_pi]
    exact Measure.pi.isAddHaarMeasure _
  rw [Measure.addHaar_ball_mul_of_pos volume y (show 0 < 10/ℓ by positivity), 
    Measure.addHaar_ball_center volume x]
  congr 3
  change Module.finrank ℝ (Fin N → Phase d) = _
  simp [Module.finrank_pi_fintype,two_mul]

/-- Quantitative recovery for arbitrary parameter sets at fixed offsets.
Code fibers need no measurability since only outer measure subadditivity is used. -/
lemma ball_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (hd : 0 < d)
    (sys : System s lam ℓ h c S n K)
    {Z : α → Config d (2*n)} {B : ℝ} (hB : 0 ≤ B)
    (hz : ∀ U, MeasurableSet U → μ (Z ⁻¹' U) ≤ ENNReal.ofReal B * volume U)
    {A : Set α} (X : α → ℝ → Config d (2*n))
    (hx : ∀ w ∈ A, Track s lam ℓ h c S τ (X w) ∧ frozen τ (X w) = Z w)
    (x : Config d (2*n)) {r : ℝ} (hr : 0 < r) :
    μ {w | w ∈ A ∧ X w (-h) ∈ ball x r} ≤
      ENNReal.ofReal (cost d (2*n) K ℓ * B) * volume (ball x r) := by
  let T := {w | w ∈ A ∧ X w (-h) ∈ ball x r}
  let q := 2*r/ℓ
  have hℓ := sys.hℓ
  have hq : 0 < q := by unfold q; positivity
  let f : α → Codes (2*n) d K := fun w => marks s lam ℓ h c S q τ (X w) K
  let E := fun l => T ∩ f ⁻¹' {l}
  have hf (l : Codes (2*n) d K) : μ (E l) ≤ ENNReal.ofReal B *
      (ENNReal.ofReal ((10/ℓ)^((2*n)*(2*d))) * volume (ball x r)) := by
    rcases (E l).eq_empty_or_nonempty with h | ⟨v,hv⟩
    · simp [h]
    have hsub : E l ⊆ Z ⁻¹' ball (Z v) (10/ℓ*r) := by
      intro w hw
      obtain ⟨h1, h2⟩ := hx w hw.1.1
      obtain ⟨h3, h4⟩ := hx v hv.1.1
      have he : f w = f v := Eq.trans hw.2 (Eq.symm hv.2)
      have ha : ‖X w (-h) - X v (-h)‖ ≤ q * ℓ := by
        rw [← dist_eq_norm, show q*ℓ=2*r from div_mul_cancel₀ _ hℓ.ne',two_mul r]
        exact (dist_triangle _ x _).trans (add_le_add
          (mem_ball.mp hw.1.2).le (by rw [dist_comm]; exact (mem_ball.mp hv.1.2).le))
      rw [mem_preimage,mem_ball,dist_eq_norm,← h2,← h4]
      refine (recover hd hq sys h1 h3 ha he).trans_lt ?_
      unfold q
      field_simp
      <;> norm_num
    exact (measure_mono hsub).trans ((hz _ measurableSet_ball).trans_eq
      (by rw [vol_ball x _ _ hℓ]))
  calc μ T ≤ μ (⋃ l, E l) := measure_mono (fun w hw => mem_iUnion.mpr ⟨f w, hw,rfl⟩)
    _ ≤ ∑ l, μ (E l) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _l : Codes (2*n) d K, ENNReal.ofReal B *
        (ENNReal.ofReal ((10/ℓ)^((2*n)*(2*d))) * volume (ball x r)) :=
          Finset.sum_le_sum fun l _ => hf l
    _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cost,ENNReal.ofReal_mul
          (by positivity),ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        ac_rfl

end KineticRiesz.Pro.Round.Recovery



