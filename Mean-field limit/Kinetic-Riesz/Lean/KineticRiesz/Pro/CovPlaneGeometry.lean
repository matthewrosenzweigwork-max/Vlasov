module
public import KineticRiesz.LaneG.FailurePairData
public import KineticRiesz.LaneG.FailureDisjoint
public import KineticRiesz.LaneG.FailureFcircGen
set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane
open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal Pointwise

variable {d : ℕ}

theorem coordMask_add (T : Finset (Fin d)) (x y : Pos d) :
    coordMask T (x + y) = coordMask T x + coordMask T y := by
  ext i
  simp only [coordMask_apply, PiLp.add_apply]
  split_ifs <;> simp

theorem coordMask_sub (T : Finset (Fin d)) (x y : Pos d) :
    coordMask T (x - y) = coordMask T x - coordMask T y := by
  ext i
  simp only [coordMask_apply, PiLp.sub_apply]
  split_ifs <;> simp

theorem coordMask_smul (T : Finset (Fin d)) (c : ℝ) (x : Pos d) :
    coordMask T (c • x) = c • coordMask T x := by
  ext i
  simp only [coordMask_apply, PiLp.smul_apply]
  split_ifs <;> simp

theorem coordMask_neg (T : Finset (Fin d)) (x : Pos d) :
    coordMask T (-x) = -coordMask T x := by
  ext i
  simp only [coordMask_apply, PiLp.neg_apply]
  split_ifs <;> simp

theorem continuous_coordMask (T : Finset (Fin d)) : Continuous (coordMask T) :=
  (show LipschitzWith 1 (coordMask T) from LipschitzWith.of_dist_le_mul fun x y => by
    simp only [dist_eq_norm, ← coordMask_sub, NNReal.coe_one, one_mul]
    exact norm_mask_le T (x - y)).continuous

theorem norm_planeS_mask_le (hd : 4 ≤ d) (x : Pos d) :
    ‖coordMask (planeE d) (planeS d x)‖ ≤ ‖coordMask (planeE d)ᶜ x‖ := by
  rw [mask_planeE_planeS hd, LinearIsometryEquiv.norm_map]
  apply norm_mask_le_of_subset
  intro i hi
  simp only [planeE, planeE', Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

theorem mask_triangle (T : Finset (Fin d)) (x : Pos d) :
    ‖x‖ ≤ ‖coordMask T x‖ + ‖coordMask Tᶜ x‖ := by
  have h : coordMask T x + coordMask Tᶜ x = x := by rw [coordMask_compl]; abel
  simpa only [h] using norm_add_le (coordMask T x) (coordMask Tᶜ x)

abbrev bandGroup (d : ℕ) : Set (Pos d ≃ₗᵢ[ℝ] Pos d) :=
  {R | ∀ x, coordMask (planeE d) (R x) = R (coordMask (planeE d) x)}

theorem tsupport_band_le {g : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g kap (planeBand d kap) (bandGroup d)) :
    ∀ x ∈ tsupport g, ‖coordMask (planeE d)ᶜ x‖ ≤ kap := by
  refine fun x hx => closure_minimal ?_ (isClosed_le (continuous_coordMask _).norm continuous_const) hx
  intro y hy
  exact (hcap.2.2.2.2.2.1 y (Function.mem_support.1 hy)).le

/-- Only the angular profile changes: all production scalar/radial normalizations are preserved. -/
@[expose] def data (hd : 4 ≤ d) (s : ℝ) (g : Pos d → ℝ) : FailData d :=
  { pairBundle d (by omega) s with g := g }

/-- Directions in the topological support retain a uniform projected-velocity gap after adding
the same two radial bumps as in the original source. -/
theorem plane_velocity_masks (hd : 4 ≤ d) (s : ℝ) {g : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g kap (planeBand d kap) (bandGroup d))
    {u : Pos d} (hu : u ∈ failUSupport (data hd s g) s) :
    15 / 16 ≤ ‖u‖ ∧ ‖coordMask (planeE d)ᶜ u‖ ≤ 1 / 8 := by
  have hd₂ : 2 ≤ d := by omega
  simp only [failUSupport, hd₂, ↓reduceIte, mem_ofPred_eq] at hu
  obtain ⟨p, hp, n, hn, hng, hu⟩ := hu
  have hpI : |p - 1| ≤ kap := by
    have h := tsupport_nbumpE_subset volume (1 : ℝ) kap_pos.le hp
    simpa only [Metric.mem_closedBall, Real.dist_eq] using h
  have hp' := abs_le.1 hpI
  have hp0 : 0 ≤ p := by norm_num [kap] at hp'; linarith [hp'.1]
  have hpn : p ≤ 2 := by norm_num [kap] at hp'; linarith [hp'.2]
  have hng' : ‖coordMask (planeE d)ᶜ n‖ ≤ kap := tsupport_band_le hcap n hng
  have hbound : p * ‖coordMask (planeE d)ᶜ n‖ ≤ 1 / 8 := by
    calc p * ‖coordMask (planeE d)ᶜ n‖ ≤ 2 * kap := mul_le_mul hpn hng' (norm_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num [kap]
  have hpl : 15 / 16 ≤ p := by norm_num [kap] at hp'; linarith [hp'.1]
  rcases hu with rfl | rfl
  · simpa [norm_smul, coordMask_smul, hn, Real.norm_of_nonneg hp0] using And.intro hpl hbound
  · simpa [norm_smul, coordMask_smul, coordMask_neg, hn, Real.norm_of_nonneg hp0] using And.intro hpl hbound

theorem plane_free_pos_masks (hd : 4 ≤ d) (s : ℝ) {g : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g kap (planeBand d kap) (bandGroup d))
    {C P u : Pos d} (hC : ‖C‖ ≤ kap) (hP : ‖P‖ ≤ kap)
    (hu : u ∈ failUSupport (data hd s g) s) :
    11 / 16 ≤ ‖coordMask (planeE d) (C + P + u)‖ ∧
    ‖coordMask (planeE d)ᶜ (C + P + u)‖ ≤ 1 / 4 := by
  obtain ⟨huN, huC⟩ := plane_velocity_masks hd s hcap hu
  have hCP (T : Finset (Fin d)) : ‖coordMask T (C + P)‖ ≤ 1 / 8 := by
    calc ‖coordMask T (C + P)‖ ≤ ‖C + P‖ := norm_mask_le _ _
      _ ≤ ‖C‖ + ‖P‖ := norm_add_le _ _
      _ ≤ 1 / 8 := by norm_num [kap] at hC hP; linarith
  have hM := mask_triangle (planeE d) u
  have hsum := norm_add_le (coordMask (planeE d) (C + P + u)) (-coordMask (planeE d) (C + P))
  have eq : coordMask (planeE d) (C + P + u) + -coordMask (planeE d) (C + P) =
      coordMask (planeE d) u := by rw [coordMask_add]; abel
  rw [eq, norm_neg] at hsum
  refine ⟨by linarith [hCP (planeE d)], ?_⟩
  rw [coordMask_add]
  exact (norm_add_le _ _).trans (by linarith [hCP (planeE d)ᶜ])

theorem plane_support_disjoint (hd : 4 ≤ d) (s : ℝ) (hs : 0 < s ∧ s < d) {g : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g kap (planeBand d kap) (bandGroup d)) :
    ∀ z ∈ tsupport (failF (data hd s g) s), ∀ z' ∈ tsupport (failF (data hd s g) s),
      z.1 + z.2 ≠ planeS d (z'.1 + z'.2) := by
  have hd₂ : 2 ≤ d := by omega
  let δ := data hd s g
  obtain ⟨-, -, -, -, -, hC, -, hP, -, -, hpair, -⟩ :=
    isFailData_pairBundle hd₂ (s := s) (Or.inl hs)
  obtain ⟨-, -, -, hπs, hπ0, -⟩ := hpair hd₂
  have hpt : tsupport (failF δ s) ⊆ failSuppSet δ :=
    tsupport_failF_subset hd₂ hC hP hπs hπ0
  intro z hz z' hz' he
  obtain ⟨hz1, P, hp, u, hu, hez⟩ := hpt hz
  obtain ⟨hz1', P', hp', u', hu', hez'⟩ := hpt hz'
  rw [Metric.mem_closedBall, dist_zero_right] at hz1 hz1' hp hp'
  have hsmall z P u (hz : ‖z‖ ≤ kap) (hp : ‖P‖ ≤ kap)
      (hu : u ∈ failUPlus δ ∪ -failUPlus δ) :=
    plane_free_pos_masks hd s hcap hz hp (failUPlus_subset hd₂ δ s hu)
  have h1 := (hsmall z.1 P u hz1 hp hu).1
  have h2 := (hsmall z'.1 P' u' hz1' hp' hu').2
  have h3 := (norm_planeS_mask_le hd (z'.1 + P' + u')).trans h2
  have ez : z.1 + z.2 = z.1 + P + u := by rw [← hez]; abel_nf
  have ez' : z'.1 + z'.2 = z'.1 + P' + u' := by rw [← hez']; abel_nf
  rw [ez, ez'] at he
  rw [← he] at h3
  linarith

/-- The exact angular seed chosen in the manuscript yields a smooth compactly supported
probability density with the required orthogonal invariance and separated free-flight support. -/
theorem plane_witness_data (hd : 4 ≤ d) {s : ℝ} (hs : 0 < s ∧ s < d) :
    ∃ g : Pos d → ℝ,
      IsSec5CapData (planeS d) g kap (planeBand d kap) (bandGroup d) ∧
      let fc := failF (data hd s g) s
      IsCcProbDensity fc ∧
      (∀ A ∈ bandGroup d, ∀ x v : Pos d, fc (A x, A v) = fc (x, v)) ∧
      ∀ z ∈ tsupport fc, ∀ z' ∈ tsupport fc, z.1 + z.2 ≠ planeS d (z'.1 + z'.2) := by
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨g, hcap⟩ := exists_planeCapData hd kap kap_pos (by norm_num [kap])
  refine ⟨g, hcap, ?_, ?_, plane_support_disjoint hd s hs hcap⟩
  · obtain ⟨-, -, hCsm, hPsm, hCp, hC0, hPp, hP0, hC1, hP1, hpair, -⟩ :=
      isFailData_pairBundle hd₂ (s := s) (Or.inl hs)
    obtain ⟨hπs, hπ0, hπ1, hπcs, hπsupp, -⟩ := hpair hd₂
    rw [failF_of_two_le _ _ hd₂]
    exact isCcProbDensity_fcircDens (by omega) hCsm hPsm hCp hC0 hPp hP0 hC1 hP1
      hπs.continuous hπcs hπ0 (fun r hr => hπsupp (subset_tsupport _ (Function.mem_support.2 hr))) hπ1
      hcap.2.2.2.1.continuous hcap.2.2.2.2.1 hcap.2.2.2.2.2.2.1
  · intro A hA x v
    rw [failF_of_two_le _ _ hd₂]
    exact fcirc_invariant hcap _ _ _ A hA (x, v)

end KineticRiesz.Pro.CovPlane
