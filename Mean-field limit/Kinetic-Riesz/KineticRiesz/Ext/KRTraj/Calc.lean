module
public import KineticRiesz.Ext.KRTraj.Weight
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K ℓ h R : ℝ} {τ : J → ℝ}


abbrev Curve (h : ℝ) (J E : Type) [NormedAddCommGroup E] := J → C(↥(Icc (-h) h), E)

def acc (hh : 0 ≤ h) (K ℓ : ℝ) (τ : J → ℝ) (Y : Curve h J E) (j : J) (t : ℝ) : E :=
  wgt K ℓ (t-τ j) • Y j (projIcc _ _ (neg_le_self hh) t)

def vc (hh : 0 ≤ h) (K ℓ : ℝ) (τ : J → ℝ) (Y : Curve h J E) (j : J) : ℝ → E :=
  prim (τ j) (acc hh K ℓ τ Y j)

def xc (hh : 0 ≤ h) (K ℓ : ℝ) (τ : J → ℝ) (Y : Curve h J E) (j : J) : ℝ → E :=
  prim (τ j) (vc hh K ℓ τ Y j)

def scale (K ℓ u : ℝ) := u ^ 2 * Real.exp (barrierPhi K ℓ u)

theorem scale_nonneg (K ℓ u : ℝ) : 0 ≤ scale K ℓ u := by unfold scale; positivity

theorem acc_cont (hh : 0 ≤ h) (K : ℝ) (hl : 0 < ℓ) (τ : J → ℝ) (Y : Curve h J E) (j : J) :
    Continuous (acc hh K ℓ τ Y j) :=
  ((wgt_cont hl).comp (continuous_id'.sub continuous_const)).smul
    ((Y j).continuous.comp continuous_projIcc)

theorem vc_cont (hh : 0 ≤ h) (K : ℝ) (hl : 0 < ℓ) (τ : J → ℝ) (Y : Curve h J E) (j : J) :
    Continuous (vc hh K ℓ τ Y j) := prim_cont _ (acc_cont hh K hl τ Y j)

theorem xc_cont (hh : 0 ≤ h) (K : ℝ) (hl : 0 < ℓ) (τ : J → ℝ) (Y : Curve h J E) (j : J) :
    Continuous (xc hh K ℓ τ Y j) := prim_cont _ (vc_cont hh K hl τ Y j)

theorem acc_bound (hh : 0 ≤ h) (hK : 0 ≤ K) (ℓ : ℝ) (τ : J → ℝ) (Y : Curve h J E) (j : J) (u : ℝ) :
    ‖acc hh K ℓ τ Y j u‖ ≤ ‖Y‖ * wgt K ℓ (u-τ j) := by
  have hw : 0 ≤ wgt K ℓ (u-τ j) := zero_le_one.trans (wgt_one hK _)
  rw [acc, norm_smul, Real.norm_of_nonneg hw, mul_comm]
  exact mul_le_mul_of_nonneg_right (((Y j).norm_coe_le_norm _).trans (norm_le_pi_norm Y j)) hw

theorem vc_bound (hh : 0 ≤ h) (hK : 0 ≤ K) (hl : 0 < ℓ) (τ : J → ℝ) (Y : Curve h J E) (j : J) (t : ℝ) :
    ‖vc hh K ℓ τ Y j t‖ ≤ ‖Y‖ * (|t-τ j| * Real.exp (barrierPhi K ℓ (t-τ j))) :=
  prim_bound hK hl (norm_nonneg _) (acc_bound hh hK ℓ τ Y j) t

theorem xc_bound (hh : 0 ≤ h) (hK : 0 ≤ K) (hl : 0 < ℓ) (τ : J → ℝ) (Y : Curve h J E) (j : J) (t : ℝ) :
    ‖xc hh K ℓ τ Y j t‖ ≤ ‖Y‖ * scale K ℓ (t-τ j) :=
  prim_bound2 hK hl (norm_nonneg _) (acc_bound hh hK ℓ τ Y j) t

theorem xc_diff (hh : 0 ≤ h) (hK : 0 ≤ K) (hl : 0 < ℓ) (τ : J → ℝ) (Y Z : Curve h J E) (j : J) (t : ℝ) :
    ‖xc hh K ℓ τ Y j t - xc hh K ℓ τ Z j t‖ ≤ ‖Y-Z‖ * scale K ℓ (t-τ j) := by
  have hv : vc hh K ℓ τ Y j - vc hh K ℓ τ Z j = vc hh K ℓ τ (Y-Z) j := by
    unfold vc
    rw [prim_sub (acc_cont hh K hl τ Y j) (acc_cont hh K hl τ Z j)]
    congr 1
    funext u
    simp [acc, smul_sub]
  change ‖(prim (τ j) (vc hh K ℓ τ Y j) - prim (τ j) (vc hh K ℓ τ Z j)) t‖ ≤ _
  rw [prim_sub (vc_cont hh K hl τ Y j) (vc_cont hh K hl τ Z j), hv]
  exact xc_bound hh hK hl τ (Y-Z) j t

