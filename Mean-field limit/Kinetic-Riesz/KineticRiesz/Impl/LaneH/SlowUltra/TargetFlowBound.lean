module
public import KineticRiesz.Impl.LaneH.Packet.MomentId
public import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH.Packet
open scoped ContDiff ENNReal NNReal
variable {d : ℕ}

/-- On the known classical window, the actual position and velocity grow
at most affinely in the initial phase norm, and the field is uniformly bounded. -/
theorem smooth_flow_affine {s B : ℝ} (hs : 0 < s) (hsd : s < d) (hB : 0 < B)
    {g : Phase d → ℝ} {F : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hF : IsSmoothRieszSol s 1 g 0 B F) (hΦ : IsSmoothCharFlow s 1 F 0 B Φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) B, ∀ z : Phase d,
      ‖(Φ t z).1‖ ≤ C*(1+‖z‖) ∧ ‖(Φ t z).2‖ ≤ C*(1+‖z‖) ∧
        ‖rieszFieldSmooth s (F t) (Φ t z).1‖ ≤ C := by
  obtain ⟨_,M,_,hM,_,hzero,hder⟩ := flowPackage (Or.inl ⟨hs,hsd⟩) hB hF hΦ
  have ht0 : 0 ∈ Icc (0:ℝ) B := ⟨le_rfl,hB.le⟩
  have hM0 : 0 ≤ (M:ℝ) := M.coe_nonneg
  let C := 1+B+(M:ℝ)*(1+B+B^2)
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [mul_nonneg hM0 hB.le, mul_nonneg hM0 (sq_nonneg B)]
  have hDC (z : Phase d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) B) :
      HasDerivWithinAt (fun u => (Φ u z).1) (Φ t z).2 (Icc 0 B) t ∧
      HasDerivWithinAt (fun u => (Φ u z).2) (rieszFieldSmooth s (F t) (Φ t z).1) (Icc 0 B) t := by
    have hx := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t (hder z t ht)
    have hv := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t (hder z t ht)
    change HasDerivWithinAt (fun u => (Φ u z).2) ((1:ℝ) • rieszFieldSmooth s (F t) (Φ t z).1) (Icc 0 B) t at hv
    exact ⟨hx,by simpa only [one_smul] using hv⟩
  have hvel (z : Phase d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) B) : ‖(Φ t z).2‖ ≤ ‖z‖+(M:ℝ)*B := by
    have hv := (convex_Icc (0:ℝ) B).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hDC z u hu).2) (fun u hu => by simpa only [one_smul] using hM u hu (Φ u z).1) ht0 ht
    change ‖(Φ t z).2-(Φ 0 z).2‖ ≤ _ at hv
    rw [hzero,sub_zero,Real.norm_of_nonneg ht.1] at hv
    calc
      _ = ‖((Φ t z).2-z.2)+z.2‖ := by rw [sub_add_cancel]
      _ ≤ ‖(Φ t z).2-z.2‖+‖z.2‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hv.trans (mul_le_mul_of_nonneg_left ht.2 hM0)) (norm_snd_le z) |>.trans_eq (add_comm _ _)
  refine ⟨C,hC,fun t ht z => ⟨?_,?_,?_⟩⟩
  · have hx := (convex_Icc (0:ℝ) B).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hDC z u hu).1) (fun u hu => hvel z u hu) ht0 ht
    change ‖(Φ t z).1-(Φ 0 z).1‖ ≤ _ at hx
    rw [hzero,sub_zero,Real.norm_of_nonneg ht.1] at hx
    have hxs := hx.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ ‖z‖+(M:ℝ)*B))
    have hxt := norm_add_le ((Φ t z).1-z.1) z.1
    rw [sub_add_cancel] at hxt
    have hY := (hxt.trans (add_le_add hxs (norm_fst_le z)))
    have hbr : 0 ≤ (C-(1+B))*‖z‖ := by
      apply mul_nonneg _ (norm_nonneg _)
      dsimp [C]; nlinarith [mul_nonneg hM0 hB.le,mul_nonneg hM0 (sq_nonneg B)]
    have hBl : (M:ℝ)*B^2 ≤ C := by dsimp [C]; nlinarith [mul_nonneg hM0 hB.le]
    nlinarith [hY,hbr,hBl]
  · have hb : (M:ℝ)*B ≤ C := by dsimp [C]; nlinarith [mul_nonneg hM0 (sq_nonneg B)]
    nlinarith [hvel z t ht, hb, mul_nonneg (sub_nonneg.mpr hC) (norm_nonneg z)]
  · have hb : (M:ℝ) ≤ C := by dsimp [C]; nlinarith [mul_nonneg hM0 hB.le,mul_nonneg hM0 (sq_nonneg B)]
    have h := hM t ht (Φ t z).1
    simpa only [one_smul] using h.trans hb

end KineticRiesz.Impl.LaneH.SlowUltra
