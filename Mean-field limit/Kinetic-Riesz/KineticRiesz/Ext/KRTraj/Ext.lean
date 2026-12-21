module
public import KineticRiesz.Ext.KRTraj.Tube
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {d n : ℕ} {s lam h B R η c K ℓ A L : ℝ} {τ : Fin n → ℝ} {g : ℝ → Config d (2*n)}
local notation "J" => Fin (2*n)
local notation "P" => Pos d
local notation "Z" => Config d (2*n)
local notation "χ" => lam / (2*n : ℕ)

variable (H : Params d n s lam h B R η c K ℓ A L)
    (G : Free s lam h B R c ℓ τ g)
    {t u : ℝ} {X Y : Config d (2*n)}


include H in
theorem pack (hX : Tube h B R c ℓ τ t X) (j : J) {r : ℝ} (hr : η ≤ r) :
    ∑ k ∈ Finset.univ.filter (fun k => grpOf k ≠ grpOf j), ‖(X j).1 - (X k).1‖ ^ (-(s+r)) ≤
      2 * packK d (s+η) R * B ^ (-((d:ℝ) + (r-η))) := by
  simpa only [show s + η + (r-η) = s + r by ring] using
    pack_row (add_pos_of_pos_of_nonneg H.hs H.het) H.hd H.hB H.hR (sub_nonneg.mpr hr)
      X j hX.hb hX.hext

include H in
theorem ext_bound (hX : Tube h B R c ℓ τ t X) (j : J) :
    ‖(lam / (2*n : ℕ)) • extForce s X j‖ ≤ A := by
  have hχ : 0 ≤ lam / (2*n : ℕ) := div_nonneg H.hlam.le (by positivity)
  rw [norm_smul, Real.norm_of_nonneg hχ]
  refine le_trans ?_ H.hb1
  apply mul_le_mul_of_nonneg_left _ hχ
  refine le_trans ?_ (pack H hX j H.het1)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hne : (X j).1 - (X k).1 ≠ 0 := sub_ne_zero.mpr
    (cf H hX j k (fun e => (Finset.mem_filter.mp hk).2 (by rw [e])))
  exact (p2_norm_rieszForce_eq s hne).le

include H in
theorem ext_transfer {τ' : Fin n → ℝ} (hX : Tube h B R c ℓ τ t X) (hY : Tube h B R c ℓ τ' u Y)
    {D : ℝ} (hD : 0 ≤ D) (hxy : ∀ k, ‖(X k).1 - (Y k).1‖ ≤ D) (j : J) :
    ‖(lam / (2*n : ℕ)) • (extForce s X j - extForce s Y j)‖ ≤ L * D := by
  let T : Finset J := Finset.univ.filter (fun k => grpOf k ≠ grpOf j)
  let P2 (X : Z) (k : J) := ‖(X j).1 - (X k).1‖ ^ (-(s+2))
  let C := 2 * packK d (s+η) R * B ^ (-((d:ℝ) + (2-η)))
  have hχ : 0 ≤ lam / (2*n : ℕ) := div_nonneg H.hlam.le (by positivity)
  have hs := H.hs
  rw [norm_smul, Real.norm_of_nonneg hχ]
  calc
    _ ≤ (lam / (2*n : ℕ)) * ∑ k ∈ T, (s + 3) * (2*D) * (P2 X k + P2 Y k) := by
      apply mul_le_mul_of_nonneg_left _ hχ
      unfold extForce
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hjk : j ≠ k := fun e => (Finset.mem_filter.mp hk).2 (by rw [e])
      refine (rieszForce_sub_le hs.le (sub_ne_zero.mpr (cf H hX j k hjk))
        (sub_ne_zero.mpr (cf H hY j k hjk))).trans ?_
      have hx : 0 ≤ P2 X k := by unfold P2; positivity
      have hy : 0 ≤ P2 Y k := by unfold P2; positivity
      apply mul_le_mul_of_nonneg_right _ (add_nonneg hx hy)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (by linarith [hxy j,hxy k])

    _ ≤ (lam / (2*n : ℕ)) * ((s+3)*(2*D)*(C+C)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ hχ
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht : η ≤ 2 := by linarith [H.het1]
      exact add_le_add (pack H hX j ht) (pack H hY j ht)
    _ = (lam / (2*n : ℕ)) * (s + 3) * 4 * C * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right H.hb2 hD

include H in
theorem ext_diff (hX : Tube h B R c ℓ τ t X) (hY : Tube h B R c ℓ τ u Y)
    {D : ℝ} (hD : 0 ≤ D) (hxy : ∀ k, ‖(X k).1 - (Y k).1‖ ≤ D) (j : J) :
    ‖(lam / (2*n : ℕ)) • (extForce s X j - extForce s Y j)‖ ≤ L * D :=
  ext_transfer H hX hY hD hxy j

include H in
theorem weight_int (u : ℝ) :
    Mint s lam 2 (2*n) (2*c*(ℓ+|u|)) * scale K ℓ u + 1 / 4 ≤ wgt K ℓ u / 2 := by
  have h := mul_le_mul_of_nonneg_right (H.barrier u) (Real.exp_pos (barrierPhi K ℓ u)).le
  unfold scale wgt
  linarith [Real.one_le_exp (barrierPhi_nonneg H.hK (τ₀ := ℓ) u)]

