module
public import KineticRiesz.Pro.MainCBLip
public import KineticRiesz.Impl.LaneC.PairFlow

/-! The endpoint velocity, with an additive constant for the uniformly
bounded acceleration on each fixed scale, controls the motion of the pair. -/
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

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b lam R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}

open KineticRiesz.Impl.LaneC.PairFlow

theorem pairPath_displacement {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    {l u F : ℝ} (hP : IsPairPath K χ f N R l t P)
    (hF : ∀ s ∈ Icc l t, ∀ X, ‖pairForce K χ f N R s X‖ ≤ F)
    (hF0 : 0 ≤ F) (hδ : t - l ≤ 1) (z : Phase d × Phase d) (hu : u ∈ Icc l t) :
    ‖P z u - z‖ ≤ (‖(z.1.2, z.2.2)‖ + F) * (t-u) := by
  let V := ‖(z.1.2,z.2.2)‖ + F
  have ht : t ∈ Icc l t := ⟨hu.1.trans hu.2, le_rfl⟩
  have hf' : ∀ s ∈ Icc l t,
      ‖KineticRiesz.Impl.LaneC.LemPairAux.pairField K χ f N R s (P z s)‖ ≤ V := by
    intro s hs
    have hvel : ‖velPair P z s‖ ≤ V := by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := velPair P z) (f' := fun x => pairForce K χ f N R x (posPair P z x))
        (C := F) (fun x hx => (pairPath_posvel hP z x hx).2)
        (fun x hx => hF x hx _) (convex_Icc l t) ht hs
      have hnorm : ‖velPair P z t‖ = ‖(z.1.2,z.2.2)‖ := by simp [velPair, (hP z).1]
      have hle : ‖s-t‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        linarith [hs.1]
      have hsub := hmv.trans (mul_le_of_le_one_right hF0 hle)
      rw [← sub_add_cancel (velPair P z s) (velPair P z t)]
      exact (norm_add_le _ _).trans ((add_le_add hsub hnorm.le).trans_eq (add_comm _ _))
    have hfa := (hF s hs (posPair P z s)).trans (le_add_of_nonneg_left (norm_nonneg (z.1.2,z.2.2)))
    exact norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨(norm_fst_le (velPair P z s)).trans hvel, (norm_fst_le (pairForce K χ f N R s (posPair P z s))).trans hfa⟩,
       norm_prod_le_iff.mpr ⟨(norm_snd_le (velPair P z s)).trans hvel, (norm_snd_le (pairForce K χ f N R s (posPair P z s))).trans hfa⟩⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (isPairPath_hasDeriv_pairField hP z) hf' (convex_Icc l t) ht hu
  rw [(hP z).1, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)] at hmv
  exact hmv

#print axioms pairPath_displacement
end KineticRiesz.Pro.MainC
