module
public import KineticRiesz.Ext.KRTraj.Calc
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K ℓ h R : ℝ} {τ : J → ℝ}


theorem solve (hh : 0 ≤ h) (hK : 0 ≤ K) (hl : 0 < ℓ) (hR : 0 ≤ R)
    (F : ℝ → (J → E) → J → E)
    (hc : ∀ x : ℝ → J → E, Continuous x →
      (∀ t ∈ Icc (-h) h, ∀ j, ‖x t j‖ ≤ R * scale K ℓ (t-τ j)) →
      ∀ j, ContinuousOn (fun t => F t (x t) j) (Icc (-h) h))
    (h0 : ∀ t ∈ Icc (-h) h, ∀ j, ‖F t 0 j‖ ≤ R / 2)
    (hL : ∀ t ∈ Icc (-h) h, ∀ x y : J → E,
      (∀ j, ‖x j‖ ≤ R * scale K ℓ (t-τ j)) →
      (∀ j, ‖y j‖ ≤ R * scale K ℓ (t-τ j)) →
      ∀ D : ℝ, 0 ≤ D → (∀ j, ‖x j - y j‖ ≤ D * scale K ℓ (t-τ j)) →
      ∀ j, ‖F t x j - F t y j‖ ≤ wgt K ℓ (t-τ j) * (D/2)) :
    ∃ Y : Curve h J E, ‖Y‖ ≤ R ∧ ∀ j, ∀ t ∈ Icc (-h) h,
      acc hh K ℓ τ Y j t = F t (fun k => xc hh K ℓ τ Y k t) j := by
  let S : Set (Curve h J E) := closedBall 0 R
  let X (Y : Curve h J E) (t : ℝ) (j : J) := xc hh K ℓ τ Y j t
  have normY : ∀ Y ∈ S, ‖Y‖ ≤ R := fun Y hY => by simpa [S] using hY
  have hX : ∀ Y ∈ S, ∀ t j, ‖X Y t j‖ ≤ R * scale K ℓ (t-τ j) :=
    fun Y hY t j => (xc_bound hh hK hl τ Y j t).trans
      (mul_le_mul_of_nonneg_right (normY Y hY) (scale_nonneg _ _ _))
  have hcont : ∀ Y ∈ S, ∀ j, Continuous (fun t : ↥(Icc (-h) h) =>
      (wgt K ℓ (t.val-τ j))⁻¹ • F t (X Y t) j) := by
    intro Y hY j
    have hC : Continuous (X Y) := continuous_pi fun k => xc_cont hh K hl τ Y k
    have hF := continuousOn_iff_continuous_restrict.mp (hc (X Y) hC (fun t _ => hX Y hY t) j)
    apply Continuous.smul _ hF
    exact ((wgt_cont hl).comp (continuous_subtype_val.sub continuous_const)).inv₀
      (fun t => (zero_lt_one.trans_le (wgt_one hK _)).ne')

  let B (Y : S) : Curve h J E := fun j => ⟨_, hcont Y Y.2 j⟩
  have hB : ∀ Y : S, B Y ∈ S := by
    intro Y
    suffices ‖B Y‖ ≤ R by simpa [S]
    refine (pi_norm_le_iff_of_nonneg hR).mpr fun j => ((B Y j).norm_le hR).mpr fun t => ?_
    change ‖(wgt K ℓ (t.val-τ j))⁻¹ • F t (X Y t) j‖ ≤ R
    have hw := wgt_one (ℓ := ℓ) hK (t.val-τ j)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by linarith)]
    have hL' := hL t t.2 (X Y t) 0 (hX Y Y.2 t)
      (fun k => by simp; exact mul_nonneg hR (scale_nonneg _ _ _)) R hR
      (fun k => by simpa using hX Y Y.2 t k) j
    linarith [norm_le_norm_sub_add (F t (X Y t) j) (F t 0 j), h0 t t.2 j,
      mul_le_mul_of_nonneg_right hw hR]
  let B' (Y : S) : S := ⟨B Y, hB Y⟩
  have hcon : ContractingWith (1/2) B' := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Y Z => ?_⟩
    change dist (B Y) (B Z) ≤ _ * dist (Y : Curve h J E) Z
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    have hn := norm_nonneg ((Y : Curve h J E) - Z)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
      (((B Y - B Z) j).norm_le (by positivity)).mpr fun t => ?_
    change ‖(wgt K ℓ (t.val-τ j))⁻¹ • F t (X Y t) j -
      (wgt K ℓ (t.val-τ j))⁻¹ • F t (X Z t) j‖ ≤ _
    have hw := wgt_one (ℓ := ℓ) hK (t.val-τ j)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by linarith)]
    convert hL t t.2 (X Y t) (X Z t) (hX Y Y.2 t) (hX Z Z.2 t) _ hn
      (fun k => xc_diff hh hK hl τ Y Z k t) j using 1
    ring
  haveI : IsClosed S := isClosed_closedBall
  haveI : CompleteSpace S := inferInstance
  let z : S := ⟨0, by simp [S,hR]⟩
  obtain ⟨y, hy, _⟩ := hcon.exists_fixedPoint z (edist_ne_top _ _)
  refine ⟨y, normY y y.2, fun j t ht => ?_⟩
  have hyeq : B y = y := congrArg Subtype.val hy
  rw [acc, projIcc_of_mem _ ht, ← hyeq]
  change wgt K ℓ (t-τ j) • (wgt K ℓ (t-τ j))⁻¹ • F t (X y t) j = _
  rw [smul_inv_smul₀ (zero_lt_one.trans_le (wgt_one hK _)).ne', hyeq]

