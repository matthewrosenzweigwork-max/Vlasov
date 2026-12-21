module
public import KineticRiesz.Pro.PrManyEnergyRow

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology Metric
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal

variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
  {μ h : Phase d → ℝ} {c s θ : ℝ}

/-- The actual inputs to the physical energy error for every realized noise.
It is enough to know the positive-order own-grid estimate: at s=0 this is
applied to the half-power with the unchanged grid parameters. -/
theorem trimmed_actual_energy_inputs (v : ProcedureRow hq μ θ N side)
    (hb : BumpWith q hq c h μ) (ha : 0 < massKept μ (trimScale n))
    {R δ E W M : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E) (hW : 0 ≤ W)
    (hbump : ∀ z : Phase d, μ z ≠ 0 → ‖z‖ ≤ R ∧ ∀ j, δ ≤ planeRadius q hq j z.1)
    (hs0 : 0 ≤ s) (hM : (R+1)^2/2 ≤ M)
    (hω : ∀ i, gridWeight N side i ≤ W)
    (hown :
      ∀ ξ : DataSp d q n side, NoiseOK θ ξ.2.1 ξ.2.2 →
        (∀ i j, δ ≤ planeRadius q hq j (ξ.1 i).1) →
        ∀ i (a : GridIdx (side i)), (N:ℝ)⁻¹ * ∑ b : GridIdx (side i),
        rieszPotential (if s = 0 then 1/2 else s)
          ((arrayMap hq ξ ⟨i,a⟩).1-(arrayMap hq ξ ⟨i,b⟩).1) ≤ E) :
    ∀ U : Config d N, v.f U ≠ 0 →
      ∀ᵐ Z ∂prodLaw (trimmed μ (trimScale n)) n,
        (∀ i (a : GridIdx (side i)),
          |(1/2:ℝ)*‖(vertexOf (hq := hq) v.e U i a (Z i)).2‖^2| ≤ M) ∧
        ((N:ℝ)⁻¹ * ((N:ℝ)⁻¹ * ∑ i : Fin n, ∑ a : GridIdx (side i), ∑ b : GridIdx (side i),
          |rieszPotential s ((vertexOf (hq := hq) v.e U i a (Z i)).1-
            (vertexOf (hq := hq) v.e U i b (Z i)).1)|) ≤ E+W*(2*(R+1))) := by
  intro U hU
  have hn0 : 0 < n := (v.e ⟨0,v.positiveN⟩).1.pos
  have hu : 0 < trimScale n := by
    unfold trimScale; exact pow_pos (inv_pos.2 (by exact_mod_cast hn0)) 2
  have ht : 0 < jitScale n θ := by unfold jitScale; positivity
  have ht1 : 2*jitScale n θ ≤ 1 := by
    unfold jitScale
    have h := Real.exp_le_one_iff.mpr
      (neg_nonpos.2 (Real.rpow_nonneg (Nat.cast_nonneg n) θ))
    linarith
  have hpad : pad (Module.finrank ℝ (Config d N)) ≤ 1 := by
    unfold pad
    rw [div_le_iff₀ (by positivity)]
    simp
  have hg : gauge v.e U ≤ Real.exp (-(n:ℝ)^θ) := by
    refine (v.noise.2.2.2.2.1 U hU).le.trans ?_
    unfold jitScale
    nlinarith only [mul_le_mul_of_nonneg_right hpad (by positivity : 0 ≤ Real.exp (-(n:ℝ)^θ))]
  filter_upwards [trim_support_bound hb hu ha hbump (n := n)] with Z hZ
  have hz (i : Fin n) (a : GridIdx (side i)) :
      ‖vertexOf (hq := hq) v.e U i a (Z i)‖ ≤ R+1 :=
    (jitter_vertex_norm v.e U v.positiveSide v.noise ht hU i a (Z i) (hZ i).1).trans
      (add_le_add_right ht1 R)
  let ξ := latent v.e (Z,U)
  have hξ : NoiseOK θ ξ.2.1 ξ.2.2 := gauge_noise v.e U hg
  have hm : ∀ i (a : GridIdx (side i)),
      arrayMap hq ξ ⟨i,a⟩ = vertexOf (hq := hq) v.e U i a (Z i) := by intro i a; rfl
  refine ⟨fun i a => ?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans (hz i a)) 2
    linarith
  · simp_rw [←hm]
    have hD (i : Fin n) (a b : GridIdx (side i)) :
        ‖(arrayMap hq ξ ⟨i,a⟩).1-(arrayMap hq ξ ⟨i,b⟩).1‖ ≤ 2*(R+1) := by
      simp only [hm]
      exact (norm_sub_le _ _).trans (by linarith [((norm_fst_le _).trans (hz i a)),
        ((norm_fst_le _).trans (hz i b))])
    refine (own_physical_abs v.e v.positiveN hs0 ξ hE hω hD
      (hown ξ hξ (fun i j => (hZ i).2 j))).trans (add_le_add le_rfl ?_)
    apply mul_le_mul_of_nonneg_left _ hW
    split_ifs <;> linarith [le_max_left (2*(R+1)) 0, le_max_right (2*(R+1)) 0,
      max_eq_left (show (0:ℝ) ≤ 2*(R+1) by linarith)]

end KineticRiesz.Pro.PrMany
