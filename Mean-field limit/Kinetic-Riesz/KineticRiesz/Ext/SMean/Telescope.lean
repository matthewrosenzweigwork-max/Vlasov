module
public import KineticRiesz.Ext.SMean.Smooth
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.SF
open KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {ρ : Phase d → ℝ}
  {Kl : ℕ → Pos d → Pos d}

def short (K : Pos d → Pos d) (χ : Pos d → ℝ) (n : ℕ) (y : Pos d) :=
  χ ((2:ℝ)^n • y) • K y

theorem short_integrable (hχ : IsRadialCutoff χ)
    (hi : ∀ x, Integrable (fun p : Phase d => ρ p • K (x-p.1)))
    (n : ℕ) (x : Pos d) : Integrable (fun p : Phase d => ρ p • short K χ n (x-p.1)) := by
  have hm : AEStronglyMeasurable (fun p : Phase d => χ ((2:ℝ)^n • (x-p.1))) volume :=
    (hχ.1.continuous.comp (by fun_prop)).aestronglyMeasurable
  have he : (fun p : Phase d => ρ p • short K χ n (x-p.1)) =
      fun p => χ ((2:ℝ)^n • (x-p.1)) • (ρ p • K (x-p.1)) := by
    funext p
    exact smul_comm _ _ _
  rw [he]
  refine (hi x).norm.mono' (hm.smul (hi x).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  have hc := radialCutoff_mem_Icc (to_sec2 hχ) ((2:ℝ)^n • (x-p.1))
  rw [abs_of_nonneg hc.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hc.2

theorem drift_sub {A B : Pos d → Pos d} (x y : Phase d)
    (hA : ∀ x, Integrable (fun p : Phase d => ρ p • A (x-p.1)))
    (hB : ∀ x, Integrable (fun p : Phase d => ρ p • B (x-p.1))) :
    drift (fun p => A p - B p) ρ x y = drift A ρ x y - drift B ρ x y := by
  simp only [drift,vlasovForce,smul_sub,integral_sub (hA _) (hB _)]
  abel

theorem drift_telescope (hχ : IsRadialCutoff χ)
    (hi : ∀ x, Integrable (fun p : Phase d => ρ p • K (x-p.1)))
    (Kl : ℕ → Pos d → Pos d) {n m : ℕ} (hn : n ≤ m) (x y : Phase d) :
    drift K ρ x y - drift (Kl n) ρ x y =
      (drift (truncated K χ n) ρ x y - drift (Kl n) ρ x y) +
      ∑ j ∈ Finset.Ico n m, drift (dyadicPiece K χ ((1/2:ℝ)^j)) ρ x y +
      drift (short K χ m) ρ x y := by
  have h := short_integrable hχ hi
  induction m,hn using Nat.le_induction with
  | base =>
    have ht : truncated K χ n = fun z => K z - short K χ n z := by
      funext z
      simp [truncated,short,sub_smul]
    rw [ht,drift_sub x y hi (h n),Finset.Ico_self,Finset.sum_empty]
    abel
  | succ m hm ih =>
    have he : dyadicPiece K χ ((1/2:ℝ)^m) =
        fun z => short K χ m z - short K χ (m+1) z := by
      funext z
      simp only [dyadicPiece,short,sub_smul,div_eq_mul_inv,one_mul,inv_pow,inv_inv,pow_succ']
    rw [Finset.sum_Ico_succ_top hm,he,drift_sub x y (h m) (h (m+1)),ih]
    abel
#print axioms drift_telescope
end KineticRiesz.Pro.Tagged
