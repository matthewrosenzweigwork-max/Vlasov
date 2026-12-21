module
public import KineticRiesz.Ext.KRFar.Single
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open FarField
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k m N : ℕ} {T : ℝ≥0} {K A : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {ψ : Phase d → ℝ} {R C : ℝ}


/-- Removal of the spatial-velocity cutoff for a fixed smooth force approximation,
simultaneously in every tagged coordinate and every component of the velocity record. -/
theorem far_tail (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {χ : Pos d → ℝ} {Kl : ℕ → Pos d → Pos d}
    (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl)
    (j k : ℕ) (tν : Fin m → ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop, prodLaw f₀ (k+n) {x | ε ≤ dist
      (fun i : Fin k => JCutN K (Kl j) ψ R f T tν x (Fin.castAdd n i))
      (fun i => JN K (Kl j) f T tν x (Fin.castAdd n i))} ≤ δ := by
  intro ε hε δ hδ
  have ha : Measurable (Kl j) := (hl j).1.continuous.measurable
  obtain ⟨C,hb⟩ := (hl j).2.1 0
  have hc : ∀ x, ‖Kl j x‖ ≤ C := fun x => by simpa using hb x
  let γ := δ / ((k:ℝ≥0∞)+1)
  have hg : 0 < γ := ENNReal.div_pos hδ.ne' (by simp)
  have htop : Tendsto (fun n => k+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id
  filter_upwards [eventually_all.mpr fun i : Fin k =>
    single hd hK2 hs hKb hr hw hf hT0 hT hsol ha hc hψ i.val tν (half_pos hε) hg] with R hR
  filter_upwards [eventually_all.mpr fun i => htop.eventually (hR i)] with n hn
  let B (i : Fin k) := {x : Config d (k+n) | ε/2 ≤ dist
    (JCutN K (Kl j) ψ R f T tν x (Fin.castAdd n i)) (JN K (Kl j) f T tν x (Fin.castAdd n i))}
  refine (measure_mono (t := ⋃ i, B i) ?_).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  · intro x hx
    by_contra hnot
    exact (not_lt.mpr hx) (lt_of_le_of_lt
      ((dist_pi_le_iff (half_pos hε).le).mpr fun i =>
        (lt_of_not_ge (fun h => hnot (mem_iUnion.mpr ⟨i,h⟩))).le)
      (half_lt_self hε))
  · refine (Finset.sum_le_sum (fun i _ => show prodLaw f₀ (k+n) (B i) ≤ γ from
      hn i (Fin.castAdd n i).isLt)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_left (show (k:ℝ≥0∞) ≤ k+1 from le_self_add) γ).trans ?_
    rw [mul_comm]
    exact (ENNReal.div_mul_cancel (by simp) (by simp)).le

#check far_tail
#print axioms far_tail
end KineticRiesz.Pro.Tagged
