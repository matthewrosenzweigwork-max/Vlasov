module
public import KineticRiesz.Pro.MainCFixedAJ

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

variable {e a' c₀ c₁ c₂ κ p ξ γ s h₀ : ℝ} {Cp : ℝ → ℝ}

/-- The positive part tail parameter uses a logarithmic dependence on the fixed radius. -/
noncomputable def clipQ (E r m : ℝ) := 12*m - (2*E+2)*Real.log r

theorem clipQ_ge {E m : ℝ} (hE : 0 ≤ E) (hm : 1 ≤ m)
    (hr : 0 < r) (hr1 : r ≤ 1) : 1 ≤ clipQ E r m := by
  unfold clipQ
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*E+2 by positivity) (Real.log_nonpos hr.le hr1)]

theorem clipQ_event (hξ : 0 < ξ) {E A L : ℝ} (hE : 0 ≤ E) (hA : 0 < A) (hL : 0 < L) :
    ∃ i₀ : ℕ, ∀ n ≥ i₀, ∀ m : ℝ, 1 ≤ m →
    let r := (2:ℝ)^(-(n:ℝ))
    A * (L*r^(2*ξ)) * clipQ E r m ≤ m * r^ξ/2 := by
  have h1 : Tendsto (fun x : ℝ => x^ξ) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuousAt_id (x := (0:ℝ))).rpow_const (Or.inr hξ.le)).tendsto
    simpa only [id_eq,Real.zero_rpow hξ.ne'] using h.mono_left (nhdsWithin_le_nhds
      (s := Ioi (0:ℝ)))
  have h2 := tendsto_log_mul_rpow_nhdsGT_zero hξ
  have hlim : Tendsto (fun r => A*L*(12*r^ξ-(2*E+2)*(Real.log r*r^ξ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((h1.const_mul 12).sub (h2.const_mul (2*E+2))).const_mul (A*L)
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨i,h⟩ := exists_dyadic_lt (lt_min hδ one_pos)
  refine ⟨i,?_⟩
  intro n hn m hm r
  have hr : 0 < r := by unfold r; positivity
  have hrl := lt_min_iff.mp (h n hn)
  have hsub' : A*L*(12*r^ξ-(2*E+2)*(Real.log r*r^ξ)) < 1/2 := hsub ⟨hr,hrl.1⟩
  have hq : clipQ E r m ≤ m * clipQ E r 1 := by
    unfold clipQ
    have hlog := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*E+2 by positivity)
      (Real.log_nonpos hr.le hrl.2.le)
    nlinarith
  calc
    _ ≤ A * (L*r^(2*ξ)) * (m * clipQ E r 1) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = m * r^ξ * (A*L*(12*r^ξ-(2*E+2)*(Real.log r*r^ξ))) := by
      rw [show 2*ξ = ξ+ξ by ring,Real.rpow_add hr]
      unfold clipQ
      ring
    _ ≤ _ := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hsub'.le (by positivity)

theorem clipQ_exp (hr : 0 < r) (E m : ℝ) :
    Real.exp (-(clipQ E r m)) = Real.exp (-12*m) * r^(2*E+2) := by
  rw [clipQ,Real.rpow_def_of_pos hr,← Real.exp_add]
  congr 1
  ring

#print axioms clipQ_event
end KineticRiesz.Pro.MainC
