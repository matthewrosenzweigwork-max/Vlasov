module

public import KineticRiesz.Impl.LaneF.DyadicMeans
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# lem:est, LE-14 (part 1): geometric inputs for eq:gridtwo (l.4129-4161)

* `volume_image_le_of_lipschitzOn`, `volume_preimage_le_of_expanding`: a map that expands distances by a
  factor `c` on a set `B` pulls back volume with a factor `c^{-d}` (route of PRD-15: Hausdorff
  measure instead of the change of variables `v ↦ X(r;x,v)`).
* `volume_ball_gridDist_le`: `vol{y : |y - x| ≤ r', D(y,x') ≤ ρ} ≤ C r'^q ρ^p` when the plane radii of
  `x` are `≥ δ` and `r' ≤ δ/4` ("each angle ranges over an arc of length O(r) away from the axes and the
  p remaining coordinates range over a ball of radius 2b").
-/

set_option autoImplicit false

public section

open MeasureTheory Set

namespace KineticRiesz.Impl.LaneF

open KineticRiesz KineticRiesz.LaneF

section Expanding

variable {d : ℕ}

theorem volume_image_le_of_lipschitzOn {K : NNReal} {f : Pos d → Pos d} {s : Set (Pos d)}
    (hf : LipschitzOnWith K f s) : volume (f '' s) ≤ (K : ENNReal) ^ d * volume s := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.euclideanHausdorffMeasure_def,
    Measure.smul_apply, Measure.smul_apply]
  have h := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d)
  rw [ENNReal.rpow_natCast] at h
  calc _ ≤ Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] •
        ((K : ENNReal) ^ d * μH[(d : ℝ)] s) := by
        rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]; gcongr
    _ = _ := by rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]; ring

/-- If `‖g v - g w‖ ≥ c ‖v - w‖` on `B`, then `vol{v ∈ B : g v ∈ S} ≤ c^{-d} vol S`. -/
theorem volume_preimage_le_of_expanding {g : Pos d → Pos d} {B S : Set (Pos d)} {c : ℝ} (hc : 0 < c)
    (hg : ∀ v ∈ B, ∀ w ∈ B, c * ‖v - w‖ ≤ ‖g v - g w‖) :
    volume {v | v ∈ B ∧ g v ∈ S} ≤ ENNReal.ofReal (c⁻¹ ^ d) * volume S := by
  classical
  set T := {v | v ∈ B ∧ g v ∈ S}
  have hinj : InjOn g B := by
    intro v hv w hw h
    have := hg v hv w hw
    rw [h, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_mul_le_mul_left (by simpa using this) hc))
  by_cases hB : B.Nonempty
  · have : Nonempty (Pos d) := ⟨hB.some⟩
    set ginv := Function.invFunOn g B
    have hleft : ∀ v ∈ B, ginv (g v) = v := fun v hv => hinj.leftInvOn_invFunOn hv
    have hT : T = ginv '' (g '' T) := by
      ext v; constructor
      · intro hv; exact ⟨g v, ⟨v, hv, rfl⟩, hleft v hv.1⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rw [hleft w hw.1]; exact hw
    have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) ginv (g '' T) := by
      refine LipschitzOnWith.of_dist_le_mul (fun a ha a' ha' => ?_)
      obtain ⟨v, hv, rfl⟩ := ha
      obtain ⟨w, hw, rfl⟩ := ha'
      rw [hleft v hv.1, hleft w hw.1, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_pos.2 hc).le,
        le_inv_mul_iff₀ hc]
      exact hg v hv.1 w hw.1
    rw [hT]
    refine (volume_image_le_of_lipschitzOn hlip).trans ?_
    have hsub : g '' T ⊆ S := by rintro _ ⟨v, hv, rfl⟩; exact hv.2
    refine mul_le_mul' (le_of_eq ?_) (measure_mono hsub)
    rw [ENNReal.ofReal_pow (inv_pos.2 hc).le]
    rfl
  · rw [not_nonempty_iff_eq_empty] at hB
    have : T = ∅ := by ext v; simp [T, hB]
    rw [this, measure_empty]; exact zero_le

end Expanding

/-! ### Annulus ∩ box in a plane: area `O(r' ρ)` away from the origin -/

section Planar

theorem abs_sub_le_of_sq (η0 M w w' : ℝ) (hη0 : 0 < η0) (hw : η0 ≤ |w|) (hw' : η0 ≤ |w'|)
    (hs : 0 ≤ w ↔ 0 ≤ w') (hM : |w ^ 2 - w' ^ 2| ≤ M) : |w - w'| ≤ M / (2 * η0) := by
  have hsum : 2 * η0 ≤ |w + w'| := by
    rcases le_or_gt 0 w with h | h
    · have h' := hs.1 h
      rw [abs_of_nonneg h] at hw; rw [abs_of_nonneg h'] at hw'
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h' : w' < 0 := lt_of_not_ge (fun h'' => absurd (hs.2 h'') (not_le.2 h))
      rw [abs_of_neg h] at hw; rw [abs_of_neg h'] at hw'
      rw [abs_of_neg (by linarith)]; linarith
  rw [le_div_iff₀ (by positivity)]
  calc |w - w'| * (2 * η0) ≤ |w - w'| * |w + w'| := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |w ^ 2 - w' ^ 2| := by rw [← abs_mul]; ring_nf
    _ ≤ M := hM

/-- The slice `{w : |w| ≥ η0, | √(t²+w²) - R₀ | ≤ ρ}` has length `≤ 4ρ(R₀+ρ)/η0`. -/
theorem volume_slice_le (t R₀ ρ η0 : ℝ) (hη0 : 0 < η0) (hρ : 0 ≤ ρ) (hR₀ : 0 ≤ R₀) :
    volume {w : ℝ | η0 ≤ |w| ∧ |Real.sqrt (t ^ 2 + w ^ 2) - R₀| ≤ ρ} ≤
      ENNReal.ofReal (4 * ρ * (R₀ + ρ) / η0) := by
  set S := {w : ℝ | η0 ≤ |w| ∧ |Real.sqrt (t ^ 2 + w ^ 2) - R₀| ≤ ρ}
  have hsq : ∀ w ∈ S, ∀ w' ∈ S, |w ^ 2 - w' ^ 2| ≤ 4 * ρ * (R₀ + ρ) := by
    intro w hw w' hw'
    set a := Real.sqrt (t ^ 2 + w ^ 2)
    set a' := Real.sqrt (t ^ 2 + w' ^ 2)
    have ha : a ^ 2 = t ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
    have ha' : a' ^ 2 = t ^ 2 + w' ^ 2 := Real.sq_sqrt (by positivity)
    have h0 : 0 ≤ a := Real.sqrt_nonneg _
    have h0' : 0 ≤ a' := Real.sqrt_nonneg _
    obtain ⟨h1, h2⟩ := abs_le.1 hw.2
    obtain ⟨h1', h2'⟩ := abs_le.1 hw'.2
    have : w ^ 2 - w' ^ 2 = (a - a') * (a + a') := by nlinarith
    rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + a')]
    have hd : |a - a'| ≤ 2 * ρ := abs_le.2 ⟨by linarith, by linarith⟩
    calc |a - a'| * (a + a') ≤ (2 * ρ) * (2 * (R₀ + ρ)) :=
          mul_le_mul hd (by linarith) (by linarith) (by linarith)
      _ = 4 * ρ * (R₀ + ρ) := by ring
  have hpart : ∀ P : Set ℝ, P ⊆ S → (∀ w ∈ P, ∀ w' ∈ P, (0 ≤ w ↔ 0 ≤ w')) →
      volume P ≤ ENNReal.ofReal (4 * ρ * (R₀ + ρ) / (2 * η0)) := by
    intro P hPS hPs
    refine (Real.volume_le_diam P).trans (Metric.ediam_le (fun w hw w' hw' => ?_))
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_of_sq η0 _ w w' hη0 (hPS hw).1 (hPS hw').1
      (hPs w hw w' hw') (hsq w (hPS hw) w' (hPS hw')))
  have hsplit : S ⊆ (S ∩ {w | 0 ≤ w}) ∪ (S ∩ {w | w < 0}) := by
    intro w hw
    rcases le_or_gt 0 w with h | h
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ?_)
  have e1 := hpart (S ∩ {w | 0 ≤ w}) inter_subset_left (fun w hw w' hw' => ⟨fun _ => hw'.2, fun _ => hw.2⟩)
  have e2 := hpart (S ∩ {w | w < 0}) inter_subset_left (fun w hw w' hw' =>
    ⟨fun h => absurd hw.2 (not_lt.2 h), fun h => absurd hw'.2 (not_lt.2 h)⟩)
  have hR : 0 ≤ 4 * ρ * (R₀ + ρ) / (2 * η0) := by positivity
  calc _ ≤ ENNReal.ofReal (4 * ρ * (R₀ + ρ) / (2 * η0)) + ENNReal.ofReal (4 * ρ * (R₀ + ρ) / (2 * η0)) :=
        add_le_add e1 e2
    _ = ENNReal.ofReal (4 * ρ * (R₀ + ρ) / (2 * η0) + 4 * ρ * (R₀ + ρ) / (2 * η0)) :=
        (ENNReal.ofReal_add hR hR).symm
    _ = _ := by congr 1; field_simp; ring

/-- The planar set `{u : | |u| - R₀ | ≤ ρ, |u₁ - c₁| ≤ r', |u₂ - c₂| ≤ r'}`. -/
@[expose] def annulusBox (R₀ ρ r' c₁ c₂ : ℝ) : Set (ℝ × ℝ) :=
  {u | |Real.sqrt (u.1 ^ 2 + u.2 ^ 2) - R₀| ≤ ρ ∧ |u.1 - c₁| ≤ r' ∧ |u.2 - c₂| ≤ r'}

theorem measurableSet_annulusBox (R₀ ρ r' c₁ c₂ : ℝ) : MeasurableSet (annulusBox R₀ ρ r' c₁ c₂) := by
  have h1 : Continuous fun u : ℝ × ℝ => |Real.sqrt (u.1 ^ 2 + u.2 ^ 2) - R₀| := by fun_prop
  have h2 : Continuous fun u : ℝ × ℝ => |u.1 - c₁| := by fun_prop
  have h3 : Continuous fun u : ℝ × ℝ => |u.2 - c₂| := by fun_prop
  exact ((isClosed_le h1 continuous_const).inter
    ((isClosed_le h2 continuous_const).inter (isClosed_le h3 continuous_const))).measurableSet

theorem volume_annulusBox_le_of_snd (R₀ ρ r' c₁ c₂ η0 : ℝ) (hη0 : 0 < η0) (hρ : 0 ≤ ρ) (hR₀ : 0 ≤ R₀)
    (hc : r' + η0 ≤ |c₂|) :
    volume (annulusBox R₀ ρ r' c₁ c₂) ≤ ENNReal.ofReal (2 * r' * (4 * ρ * (R₀ + ρ) / η0)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_annulusBox R₀ ρ r' c₁ c₂)]
  have hpt : ∀ u₁ : ℝ, volume (Prod.mk u₁ ⁻¹' annulusBox R₀ ρ r' c₁ c₂) ≤
      (Icc (c₁ - r') (c₁ + r')).indicator (fun _ => ENNReal.ofReal (4 * ρ * (R₀ + ρ) / η0)) u₁ := by
    intro u₁
    by_cases hu : u₁ ∈ Icc (c₁ - r') (c₁ + r')
    · rw [indicator_of_mem hu]
      refine (measure_mono (fun w hw => ?_)).trans (volume_slice_le u₁ R₀ ρ η0 hη0 hρ hR₀)
      simp only [annulusBox, mem_preimage, mem_ofPred_eq] at hw
      refine ⟨?_, hw.1⟩
      have := hw.2.2
      have h2 : |c₂| ≤ |w| + |w - c₂| := by
        calc |c₂| = |w - (w - c₂)| := by ring_nf
          _ ≤ |w| + |w - c₂| := abs_sub _ _
      linarith
    · rw [indicator_of_notMem hu]
      have : Prod.mk u₁ ⁻¹' annulusBox R₀ ρ r' c₁ c₂ = ∅ := by
        ext w
        simp only [annulusBox, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _ h
        exact absurd (show u₁ ∈ Icc (c₁ - r') (c₁ + r') from
          ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩) hu
      rw [this, measure_empty]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul
    (by positivity), mul_comm]
  apply le_of_eq; congr 1; ring

theorem annulusBox_swap (R₀ ρ r' c₁ c₂ : ℝ) :
    annulusBox R₀ ρ r' c₁ c₂ = Prod.swap ⁻¹' annulusBox R₀ ρ r' c₂ c₁ := by
  ext u
  simp only [annulusBox, mem_preimage, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (u.2 ^ 2)]
  tauto

/-- Annulus ∩ box away from the origin: area `≤ 32 r' ρ (R₀ + ρ) / |c|` when `r' ≤ |c|/4`. -/
theorem volume_annulusBox_le (R₀ ρ r' c₁ c₂ : ℝ) (hρ : 0 ≤ ρ) (hR₀ : 0 ≤ R₀)
    (hc : 0 < Real.sqrt (c₁ ^ 2 + c₂ ^ 2)) (hrc : r' ≤ Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / 4) :
    volume (annulusBox R₀ ρ r' c₁ c₂) ≤
      ENNReal.ofReal (2 * r' * (4 * ρ * (R₀ + ρ) / (Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / 4))) := by
  set m := Real.sqrt (c₁ ^ 2 + c₂ ^ 2)
  have hη0 : 0 < m / 4 := by positivity
  have hmax : m ≤ 2 * max |c₁| |c₂| := by
    have h1 : c₁ ^ 2 ≤ max |c₁| |c₂| ^ 2 := by
      rw [← sq_abs c₁]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have h2 : c₂ ^ 2 ≤ max |c₁| |c₂| ^ 2 := by
      rw [← sq_abs c₂]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    rw [show 2 * max |c₁| |c₂| = Real.sqrt ((2 * max |c₁| |c₂|) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rcases le_total |c₁| |c₂| with h | h
  · rw [max_eq_right h] at hmax
    exact volume_annulusBox_le_of_snd R₀ ρ r' c₁ c₂ (m / 4) hη0 hρ hR₀ (by linarith)
  · rw [max_eq_left h] at hmax
    rw [annulusBox_swap, Measure.volume_eq_prod, (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).measure_preimage (measurableSet_annulusBox _ _ _ _ _).nullMeasurableSet]
    rw [← Measure.volume_eq_prod]
    exact volume_annulusBox_le_of_snd R₀ ρ r' c₂ c₁ (m / 4) hη0 hρ hR₀ (by linarith)

end Planar

/-! ### Grid-distance ball intersected with a small Euclidean ball -/

section BallVolume

variable {d : ℕ}

theorem abs_ofLp_sub_le (y c : Pos d) (i : Fin d) : |y.ofLp i - c.ofLp i| ≤ ‖y - c‖ := by
  have := PiLp.norm_apply_le (y - c) i
  simpa [Real.norm_eq_abs] using this

/-- `vol{y : |y - c| ≤ r', D(y,x') ≤ ρ} ≤ C r'^q ρ^{d-q}` when the plane radii of `c` are `≥ δ`,
`r' ≤ δ/4`, `ρ ≤ 1` and the plane radii of `x'` are `≤ R`. -/
theorem volume_ball_gridDist_le (q : ℕ) (hq : 2 * q ≤ d) (c x' : Pos d) {R δ r' ρ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) (hc : ∀ j, δ ≤ planeRadius q hq j c)
    (hx' : ∀ j, planeRadius q hq j x' ≤ R) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr' : 0 ≤ r')
    (hr'δ : r' ≤ δ / 4) :
    volume {y : Pos d | ‖y - c‖ ≤ r' ∧ gridDist q hq y x' ≤ ρ} ≤
      ENNReal.ofReal ((32 * (R + 1) / δ) ^ q * 2 ^ (d - 2 * q) * r' ^ q * ρ ^ (d - q)) := by
  set A : Fin q → Set (ℝ × ℝ) := fun j => annulusBox (planeRadius q hq j x') ρ r'
    (c.ofLp ⟨2 * j.val, by omega⟩) (c.ofLp ⟨2 * j.val + 1, by omega⟩)
  set B : Fin (d - 2 * q) → Set ℝ := fun k =>
    Icc (x'.ofLp ⟨2 * q + k.val, by omega⟩ - ρ) (x'.ofLp ⟨2 * q + k.val, by omega⟩ + ρ)
  have hmeas : MeasurableSet (univ.pi A ×ˢ univ.pi B) :=
    (MeasurableSet.univ_pi (fun j => measurableSet_annulusBox _ _ _ _ _)).prod
      (MeasurableSet.univ_pi (fun k => measurableSet_Icc))
  have hsub : {y : Pos d | ‖y - c‖ ≤ r' ∧ gridDist q hq y x' ≤ ρ} ⊆
      planeCoord q hq ⁻¹' (univ.pi A ×ˢ univ.pi B) := by
    intro y hy
    obtain ⟨hyc, hy⟩ := hy
    have hD2 : gridDist q hq y x' ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (gridDist_nonneg q hq y x') hy 2
    rw [gridDist_sq] at hD2
    have hS1 := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin q))) =>
      sq_nonneg (planeRadius q hq j y - planeRadius q hq j x'))
    have hS2 := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ.filter (fun k : Fin d => 2 * q ≤ k.val)) =>
      sq_nonneg (y.ofLp k - x'.ofLp k))
    simp only [mem_preimage, mem_prod, mem_univ_pi]
    constructor
    · intro j
      rw [planeCoord_fst]
      have h1 := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin q))) =>
        sq_nonneg (planeRadius q hq j y - planeRadius q hq j x')) (Finset.mem_univ j)
      have h2 : (planeRadius q hq j y - planeRadius q hq j x') ^ 2 ≤ ρ ^ 2 := by nlinarith
      refine ⟨abs_le.2 (abs_le_of_sq_le_sq' h2 hρ), ?_, ?_⟩
      · exact (abs_ofLp_sub_le y c _).trans hyc
      · exact (abs_ofLp_sub_le y c _).trans hyc
    · intro k
      rw [planeCoord_snd]
      have hk : (⟨2 * q + k.val, by omega⟩ : Fin d) ∈ Finset.univ.filter (fun k : Fin d => 2 * q ≤ k.val) := by
        simp
      have h1 := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ.filter (fun k : Fin d => 2 * q ≤ k.val)) =>
        sq_nonneg (y.ofLp k - x'.ofLp k)) hk
      have h2 : (y.ofLp ⟨2 * q + k.val, by omega⟩ - x'.ofLp ⟨2 * q + k.val, by omega⟩) ^ 2 ≤ ρ ^ 2 := by
        nlinarith
      obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' h2 hρ
      simp only [B, mem_Icc]
      constructor <;> linarith
  refine (measure_mono hsub).trans ?_
  rw [(measurePreserving_planeCoord q hq).measure_preimage hmeas.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi]
  have hA : ∀ j, volume (A j) ≤ ENNReal.ofReal (32 * (R + 1) / δ * (r' * ρ)) := by
    intro j
    have hm : δ ≤ Real.sqrt (c.ofLp ⟨2 * j.val, by omega⟩ ^ 2 + c.ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2) :=
      hc j
    refine (volume_annulusBox_le _ ρ r' _ _ hρ (planeRadius_nonneg q hq j x') (by linarith)
      (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    set m := Real.sqrt (c.ofLp ⟨2 * j.val, by omega⟩ ^ 2 + c.ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2)
    have hm0 : 0 < m := by linarith
    have hR0 := hx' j
    have hR0' := planeRadius_nonneg q hq j x'
    rw [show 2 * r' * (4 * ρ * (planeRadius q hq j x' + ρ) / (m / 4)) =
      32 * (r' * ρ) * (planeRadius q hq j x' + ρ) / m by field_simp; ring]
    rw [div_le_iff₀ hm0]
    have e1 : 32 * (r' * ρ) * (planeRadius q hq j x' + ρ) ≤ 32 * (r' * ρ) * (R + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 32 * (R + 1) / δ * (r' * ρ) * δ ≤ 32 * (R + 1) / δ * (r' * ρ) * m :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have e3 : 32 * (R + 1) / δ * (r' * ρ) * δ = 32 * (r' * ρ) * (R + 1) := by field_simp
    linarith
  have hB : ∀ k, volume (B k) = ENNReal.ofReal (2 * ρ) := by
    intro k; simp only [B, Real.volume_Icc]; ring_nf
  calc (∏ j, volume (A j)) * ∏ k, volume (B k)
      ≤ (∏ _j : Fin q, ENNReal.ofReal (32 * (R + 1) / δ * (r' * ρ))) *
          ∏ _k : Fin (d - 2 * q), ENNReal.ofReal (2 * ρ) := by
        gcongr with j _ k _
        · exact hA j
        · exact (hB k).le
    _ = ENNReal.ofReal ((32 * (R + 1) / δ) ^ q * 2 ^ (d - 2 * q) * r' ^ q * ρ ^ (d - q)) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show d - q = q + (d - 2 * q) by omega, pow_add, mul_pow, mul_pow, mul_pow]
        ring

/-- The velocity step of eq:gridtwo (l.4148-4153): if `v ↦ g v = X(r;x,v)` expands distances by `r/2`
on the velocity ball and moves positions by at most `C_x r ≤ δ/4`, then
`vol{v ∈ B : D(g v, x') ≤ ρ} ≤ C r^{q-d} ρ^{d-q} = C (ρ/r)^p`. -/
theorem volume_vel_gridDist_le (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) {R δ RV Cx r ρ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) (hx : ∀ j, δ ≤ planeRadius q hq j x)
    (hx' : ∀ j, planeRadius q hq j x' ≤ R) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : 0 < r) (hCx : 0 ≤ Cx)
    (hCxr : Cx * r ≤ δ / 4) (g : Pos d → Pos d)
    (hexp : ∀ v ∈ Metric.closedBall (0 : Pos d) RV, ∀ w ∈ Metric.closedBall (0 : Pos d) RV,
      r / 2 * ‖v - w‖ ≤ ‖g v - g w‖)
    (hdisp : ∀ v ∈ Metric.closedBall (0 : Pos d) RV, ‖g v - x‖ ≤ Cx * r) :
    volume {v : Pos d | v ∈ Metric.closedBall (0 : Pos d) RV ∧ gridDist q hq (g v) x' ≤ ρ} ≤
      ENNReal.ofReal (2 ^ d * ((32 * (R + 1) / δ) ^ q * 2 ^ (d - 2 * q) * Cx ^ q) *
        ρ ^ (d - q) * r⁻¹ ^ (d - q)) := by
  set S := {y : Pos d | ‖y - x‖ ≤ Cx * r ∧ gridDist q hq y x' ≤ ρ}
  have hsub : {v : Pos d | v ∈ Metric.closedBall (0 : Pos d) RV ∧ gridDist q hq (g v) x' ≤ ρ} ⊆
      {v | v ∈ Metric.closedBall (0 : Pos d) RV ∧ g v ∈ S} :=
    fun v hv => ⟨hv.1, hdisp v hv.1, hv.2⟩
  refine (measure_mono hsub).trans ((volume_preimage_le_of_expanding (by positivity) hexp).trans ?_)
  have hS := volume_ball_gridDist_le q hq x x' hR hδ hx hx' hρ hρ1 (by positivity) hCxr
  refine (mul_le_mul' le_rfl hS).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : (r / 2)⁻¹ ^ d = 2 ^ d * (r⁻¹ ^ q * r⁻¹ ^ (d - q)) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega : q ≤ d), inv_div, div_eq_mul_inv, mul_pow]
  have e2 : r ^ q * r⁻¹ ^ q = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
  rw [e1, mul_pow Cx r]
  linear_combination (2 ^ d * ((32 * (R + 1) / δ) ^ q * 2 ^ (d - 2 * q)) * Cx ^ q * ρ ^ (d - q) *
    r⁻¹ ^ (d - q)) * e2

end BallVolume

end KineticRiesz.Impl.LaneF
