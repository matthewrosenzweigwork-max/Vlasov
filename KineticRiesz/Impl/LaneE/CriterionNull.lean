module

public import KineticRiesz.Impl.LaneE.CriterionChain
public import KineticRiesz.Impl.LaneE.CriterionTField
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# prop:criterion, #nullbreakdown: bounded breakdown is Lebesgue-null (l.974-993, Lebesgue form)

For a truncated flow `Y = X^R` on `[0,h]`, a trajectory that leaves the `2/R`-separated region while staying in
the `M`-box spends time `≥ 1/(MR)` in the close-pair set `closeSet M (4/R)`, or starts there.
Volume preservation and Markov give `vol ≤ (1 + h M R) · vol(closeSet M (4/R)) ≤ C R^{1-d}`. With `d ≥ 2`, the
set of configurations that break down for every `R` while staying in the `M`-box is null (source: "Here we used
`d ≥ 2`"). No bound on `ρ_t` is used. Consumers: #stopping and #interval.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology Metric Module
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneE.Criterion

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase

variable {d N : ℕ}

theorem piFinSuccAbove_fst {n : ℕ} (i : Fin (n + 1)) (W : Config d (n + 1)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase d) i W).1 = W i := rfl

theorem piFinSuccAbove_snd {n : ℕ} (i : Fin (n + 1)) (W : Config d (n + 1)) (k : Fin n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase d) i W).2 k = W (i.succAbove k) :=
  rfl

/-- Volume of a box-bounded configuration set with one close pair `(i,j)`: `≤ K δ^d`. -/
theorem exists_volume_pair_le (M : ℝ) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ δ : ℝ, 0 ≤ δ → ∀ i j : Fin N, i ≠ j →
      (volume : Measure (Config d N)) {W | (∀ k, ‖W k‖ ≤ M) ∧ ‖(W i).1 - (W j).1‖ ≤ δ} ≤
        K * ENNReal.ofReal (δ ^ d) := by
  rcases N with _ | n
  · exact ⟨0, ENNReal.zero_lt_top, fun δ _ i => i.elim0⟩
  set B : Set (Phase d) := closedBall 0 M
  have hKb : (Measure.pi fun _ : Fin n => (volume : Measure (Phase d))) (univ.pi fun _ => B) < ∞ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => measure_closedBall_lt_top
  set Kb : ℝ≥0∞ := (Measure.pi fun _ : Fin n => (volume : Measure (Phase d))) (univ.pi fun _ => B)
  set K : ℝ≥0∞ := Kb * ((volume : Measure (Pos d)) (ball 0 1) * volume (closedBall (0 : Pos d) M))
  have hK : K < ∞ := ENNReal.mul_lt_top hKb (ENNReal.mul_lt_top measure_ball_lt_top measure_closedBall_lt_top)
  refine ⟨K, hK, fun δ hδ i j hij => ?_⟩
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure (Phase d))) i
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase d) i
  set T : Set (Phase d × (Fin n → Phase d)) :=
    {p | ‖p.1.2‖ ≤ M ∧ (∀ k, ‖p.2 k‖ ≤ M) ∧ ‖p.1.1 - (p.2 j').1‖ ≤ δ}
  have hsub : {W : Config d (n + 1) | (∀ k, ‖W k‖ ≤ M) ∧ ‖(W i).1 - (W (i.succAbove j')).1‖ ≤ δ} ⊆
      e ⁻¹' T := by
    intro W ⟨hW, hδW⟩
    refine ⟨?_, fun k => ?_, ?_⟩
    · rw [piFinSuccAbove_fst]; exact (norm_snd_le _).trans (hW i)
    · rw [piFinSuccAbove_snd]; exact hW _
    · rw [piFinSuccAbove_fst, piFinSuccAbove_snd]; exact hδW
  have hTc : IsClosed T := by
    have hTeq : T = {p : Phase d × (Fin n → Phase d) | ‖p.1.2‖ ≤ M} ∩
        ((⋂ k, {p : Phase d × (Fin n → Phase d) | ‖p.2 k‖ ≤ M}) ∩
          {p : Phase d × (Fin n → Phase d) | ‖p.1.1 - (p.2 j').1‖ ≤ δ}) := by
      ext p; simp only [T, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [hTeq]
    exact (isClosed_le (f := fun p : Phase d × (Fin n → Phase d) => ‖p.1.2‖) (by fun_prop)
      continuous_const).inter
      ((isClosed_iInter fun k => isClosed_le (f := fun p : Phase d × (Fin n → Phase d) => ‖p.2 k‖)
        (by fun_prop) continuous_const).inter
        (isClosed_le (f := fun p : Phase d × (Fin n → Phase d) => ‖p.1.1 - (p.2 j').1‖)
          (by fun_prop) continuous_const))
  have hTm : MeasurableSet T := hTc.measurableSet
  refine (measure_mono hsub).trans ?_
  rw [show (volume : Measure (Config d (n + 1))) =
      Measure.pi (fun _ : Fin (n + 1) => (volume : Measure (Phase d))) from rfl,
    hmp.measure_preimage_equiv, Measure.prod_apply_symm hTm]
  have hslice : ∀ y : Fin n → Phase d, (volume : Measure (Phase d)) ((fun x => (x, y)) ⁻¹' T) ≤
      (univ.pi fun _ => B).indicator (fun _ => (volume : Measure (Pos d)) (closedBall (y j').1 δ) *
        volume (closedBall (0 : Pos d) M)) y := by
    intro y
    by_cases hy : y ∈ univ.pi fun _ => B
    · rw [indicator_of_mem hy]
      have : (fun x => (x, y)) ⁻¹' T ⊆ closedBall (y j').1 δ ×ˢ closedBall (0 : Pos d) M := by
        intro x ⟨h1, _, h3⟩
        exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact h3,
          by rw [mem_closedBall, dist_zero_right]; exact h1⟩
      refine (measure_mono this).trans (le_of_eq ?_)
      rw [Measure.volume_eq_prod, Measure.prod_prod]
    · rw [indicator_of_notMem hy, nonpos_iff_eq_zero]
      convert measure_empty (μ := (volume : Measure (Phase d)))
      ext x
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      rintro ⟨_, h2, _⟩
      exact hy fun k _ => by rw [mem_closedBall, dist_zero_right]; exact h2 k
  have hball : ∀ x : Pos d, (volume : Measure (Pos d)) (closedBall x δ) =
      ENNReal.ofReal (δ ^ d) * volume (ball (0 : Pos d) 1) := fun x => by
    rw [Measure.addHaar_closedBall _ x hδ, finrank_euclideanSpace_fin]
  calc ∫⁻ y, (volume : Measure (Phase d)) ((fun x => (x, y)) ⁻¹' T) ∂(Measure.pi fun _ => volume)
      ≤ ∫⁻ y, (univ.pi fun _ => B).indicator (fun _ => ENNReal.ofReal (δ ^ d) *
          ((volume : Measure (Pos d)) (ball 0 1) * volume (closedBall (0 : Pos d) M))) y
          ∂(Measure.pi fun _ : Fin n => (volume : Measure (Phase d))) := by
        refine lintegral_mono fun y => (hslice y).trans (le_of_eq ?_)
        simp only [indicator, hball, mul_assoc]
    _ = K * ENNReal.ofReal (δ ^ d) := by
        rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ => measurableSet_closedBall)]
        simp only [K, Kb]; ring


/-- Close-pair set inside the `M`-box. -/
def closeSet (M δ : ℝ) : Set (Config d N) :=
  {W | (∀ k, ‖W k‖ ≤ M) ∧ ∃ i j, i ≠ j ∧ ‖(W i).1 - (W j).1‖ ≤ δ}

theorem isClosed_closeSet (M δ : ℝ) : IsClosed (closeSet (d := d) (N := N) M δ) := by
  have : closeSet (d := d) (N := N) M δ = (⋂ k, {W : Config d N | ‖W k‖ ≤ M}) ∩
      ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {W : Config d N | ‖(W i).1 - (W j).1‖ ≤ δ} := by
    ext W; simp only [closeSet, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_iUnion, exists_prop]
  rw [this]
  exact (isClosed_iInter fun k => isClosed_le (f := fun W : Config d N => ‖W k‖) (by fun_prop)
    continuous_const).inter (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ => isClosed_le
        (f := fun W : Config d N => ‖(W i).1 - (W j).1‖) (by fun_prop) continuous_const)

theorem exists_volume_closeSet_le (M : ℝ) : ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ δ : ℝ, 0 ≤ δ →
    (volume : Measure (Config d N)) (closeSet M δ) ≤ K * ENNReal.ofReal (δ ^ d) := by
  obtain ⟨K, hK, hKle⟩ := exists_volume_pair_le (d := d) (N := N) M
  refine ⟨(Fintype.card (Fin N × Fin N) : ℝ≥0∞) * K,
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hK, fun δ hδ => ?_⟩
  have hsub : closeSet (d := d) (N := N) M δ ⊆ ⋃ p : Fin N × Fin N,
      {W : Config d N | (∀ k, ‖W k‖ ≤ M) ∧ p.1 ≠ p.2 ∧ ‖(W p.1).1 - (W p.2).1‖ ≤ δ} := by
    rintro W ⟨hW, i, j, hij, hδ'⟩; exact mem_iUnion.2 ⟨(i, j), hW, hij, hδ'⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ p : Fin N × Fin N, (volume : Measure (Config d N))
        {W : Config d N | (∀ k, ‖W k‖ ≤ M) ∧ p.1 ≠ p.2 ∧ ‖(W p.1).1 - (W p.2).1‖ ≤ δ}
      ≤ ∑ _p : Fin N × Fin N, K * ENNReal.ofReal (δ ^ d) := Finset.sum_le_sum fun p _ => by
        by_cases hp : p.1 = p.2
        · have : {W : Config d N | (∀ k, ‖W k‖ ≤ M) ∧ p.1 ≠ p.2 ∧
              ‖(W p.1).1 - (W p.2).1‖ ≤ δ} = ∅ := by
            ext W; simp only [mem_setOf_eq, hp, ne_eq, not_true_eq_false, false_and, and_false,
              mem_empty_iff_false]
          rw [this, measure_empty]; exact zero_le
        · refine le_trans (measure_mono ?_) (hKle δ hδ p.1 p.2 hp)
          intro W hW
          exact ⟨hW.1, hW.2.2⟩
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Geometric core of #nullbreakdown: an exit from the `2/R`-separated region inside the `M`-box costs
occupation time `≥ 1/(MR)` in `closeSet M (4/R)`, unless the start is already there. -/
theorem exit_occupation {c R M h : ℝ} (hR : 0 < R) (hM : 0 < M) {K : Pos d → Pos d}
    {Y : ℝ → Config d N → Config d N} {Z : Config d N} (hY0 : Y 0 Z = Z)
    (hYd : ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun u => Y u Z) (pairField c (truncK R K) (Y t Z))
      (Icc 0 h) t)
    (hexit : ∃ t ∈ Icc 0 h, ¬ IsSep R (Y t Z))
    (hbnd : ∀ t ∈ Icc 0 h, (∀ s ∈ Ico 0 t, IsSep R (Y s Z)) → ‖Y t Z‖ ≤ M) :
    Z ∈ closeSet M (4 / R) ∨ ENNReal.ofReal (1 / (M * R)) ≤
      ∫⁻ t in Icc 0 h, (closeSet (d := d) (N := N) M (4 / R)).indicator 1 (Y t Z) := by
  classical
  have hYc : ContinuousOn (fun u => Y u Z) (Icc 0 h) := fun t ht => (hYd t ht).continuousWithinAt
  set G : Set (Config d N) := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {W : Config d N | R * ‖(W i).1 - (W j).1‖ ≤ 2}
  have hGc : IsClosed G := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => isClosed_le
      (f := fun W : Config d N => R * ‖(W i).1 - (W j).1‖) (by fun_prop) continuous_const
  set F : Set ℝ := Icc 0 h ∩ (fun s => Y s Z) ⁻¹' G
  have hFcl : IsClosed F := hYc.preimage_isClosed_of_isClosed isClosed_Icc hGc
  obtain ⟨t₀, ht₀, hns⟩ := hexit
  have ht₀F : t₀ ∈ F := by
    refine ⟨ht₀, ?_⟩
    simp only [IsSep, not_forall, not_le] at hns
    obtain ⟨i, j, hij, hlt⟩ := hns
    simp only [G, mem_preimage, mem_iUnion]
    exact ⟨i, j, hij, hlt.le⟩
  have hFbdd : BddBelow F := ⟨0, fun x hx => hx.1.1⟩
  have hs₁ := hFcl.csInf_mem ⟨t₀, ht₀F⟩ hFbdd
  set s₁ := sInf F
  have hsep : ∀ s ∈ Ico 0 s₁, IsSep R (Y s Z) := fun s hs i j hij => by
    by_contra hlt
    push_neg at hlt
    have hsF : s ∈ F := ⟨⟨hs.1, hs.2.le.trans hs₁.1.2⟩, by
      simp only [G, mem_preimage, mem_iUnion]; exact ⟨i, j, hij, hlt.le⟩⟩
    exact absurd (csInf_le hFbdd hsF) (not_le.2 hs.2)
  have hbnd' : ∀ t ∈ Icc 0 s₁, ‖Y t Z‖ ≤ M := fun t ht =>
    hbnd t ⟨ht.1, ht.2.trans hs₁.1.2⟩ fun s hs => hsep s ⟨hs.1, hs.2.trans_le ht.2⟩
  have hpair := hs₁.2
  simp only [G, mem_preimage, mem_iUnion] at hpair
  obtain ⟨i, j, hij, hij2⟩ := hpair
  set g : ℝ → Pos d := fun u => (Y u Z i).1 - (Y u Z j).1
  have hsub : Icc 0 s₁ ⊆ Icc 0 h := Icc_subset_Icc_right hs₁.1.2
  let Li : Config d N →L[ℝ] Pos d := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase d) i)
  let Lj : Config d N →L[ℝ] Pos d := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase d) j)
  have hgd : ∀ t ∈ Icc 0 s₁, HasDerivWithinAt g ((Y t Z i).2 - (Y t Z j).2) (Icc 0 s₁) t := by
    intro t ht
    have hd := (hYd t (hsub ht)).mono hsub
    have hi := Li.hasFDerivAt.comp_hasDerivWithinAt t hd
    have hj := Lj.hasFDerivAt.comp_hasDerivWithinAt t hd
    exact hi.sub hj
  have hgb : ∀ t ∈ Icc 0 s₁, ‖(Y t Z i).2 - (Y t Z j).2‖ ≤ 2 * M := fun t ht => by
    have hk : ∀ k, ‖(Y t Z k).2‖ ≤ M := fun k =>
      (norm_snd_le _).trans ((norm_le_pi_norm (Y t Z) k).trans (hbnd' t ht))
    calc ‖(Y t Z i).2 - (Y t Z j).2‖ ≤ ‖(Y t Z i).2‖ + ‖(Y t Z j).2‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hk i, hk j]
  have hlip : ∀ x ∈ Icc 0 s₁, ∀ y ∈ Icc 0 s₁, ‖g y - g x‖ ≤ 2 * M * ‖y - x‖ := fun x hx y hy =>
    (convex_Icc 0 s₁).norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgb hx hy
  set τ := 1 / (M * R)
  have hτ0 : 0 < τ := by positivity
  have hin : ∀ t, 0 ≤ t → s₁ - τ ≤ t → t ≤ s₁ → Y t Z ∈ closeSet M (4 / R) := by
    intro t h0 hlo hhi
    refine ⟨fun k => (norm_le_pi_norm _ k).trans (hbnd' t ⟨h0, hhi⟩), i, j, hij, ?_⟩
    have h1 : ‖g s₁‖ ≤ 2 / R := by rw [le_div_iff₀ hR, mul_comm]; exact hij2
    have h2 := hlip s₁ ⟨hs₁.1.1, le_rfl⟩ t ⟨h0, hhi⟩
    have h3 : ‖t - s₁‖ ≤ τ := by
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
    have h4 : 2 * M * τ = 2 / R := by simp only [τ]; field_simp
    have h5 : ‖g t‖ ≤ ‖g s₁‖ + ‖g t - g s₁‖ := by
      have := norm_add_le (g s₁) (g t - g s₁); rwa [add_sub_cancel] at this
    have h6 : 2 * M * ‖t - s₁‖ ≤ 2 * M * τ := mul_le_mul_of_nonneg_left h3 (by linarith)
    have h7 : 2 / R + 2 / R = 4 / R := by ring
    show ‖g t‖ ≤ 4 / R
    linarith
  by_cases hτ : τ ≤ s₁
  · right
    calc ENNReal.ofReal τ = ∫⁻ _t in Icc (s₁ - τ) s₁, (1 : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Icc, one_mul, sub_sub_cancel]
      _ ≤ ∫⁻ t in Icc (s₁ - τ) s₁, (closeSet (d := d) (N := N) M (4 / R)).indicator 1 (Y t Z) :=
          setLIntegral_mono' measurableSet_Icc fun t ht => by
            rw [indicator_of_mem (hin t (by linarith [ht.1]) ht.1 ht.2)]; rfl
      _ ≤ _ := lintegral_mono_set (Icc_subset_Icc (by linarith) hs₁.1.2)
  · left
    push_neg at hτ
    have := hin 0 le_rfl (by linarith) hs₁.1.1
    rwa [hY0] at this

/-- #nullbreakdown, one radius: volume of the bounded-exit set. -/
theorem volume_exitBnd_le {c R M h : ℝ} (hR : 0 < R) (hM : 0 < M) (hh : 0 ≤ h)
    {K : Pos d → Pos d} {Y : ℝ → Config d N → Config d N} (hY0 : ∀ Z, Y 0 Z = Z)
    (hYd : ∀ Z, ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun u => Y u Z)
      (pairField c (truncK R K) (Y t Z)) (Icc 0 h) t)
    (hYmp : ∀ t ∈ Icc 0 h, MeasurePreserving (Y t) volume volume)
    (hYj : ContinuousOn (fun p : ℝ × Config d N => Y p.1 p.2) (Icc 0 h ×ˢ univ)) :
    (volume : Measure (Config d N)) {Z | (∃ t ∈ Icc 0 h, ¬ IsSep R (Y t Z)) ∧
        ∀ t ∈ Icc 0 h, (∀ s ∈ Ico 0 t, IsSep R (Y s Z)) → ‖Y t Z‖ ≤ M} ≤
      (1 + ENNReal.ofReal (h * (M * R))) * volume (closeSet (d := d) (N := N) M (4 / R)) := by
  set C := closeSet (d := d) (N := N) M (4 / R)
  have hCm : MeasurableSet C := (isClosed_closeSet _ _).measurableSet
  set Ψ : ℝ × Config d N → Config d N := fun p => Y (projIcc 0 h hh p.1) p.2 with hΨdef
  have hΨc : Continuous Ψ := by
    have hg : Continuous fun p : ℝ × Config d N => (((projIcc 0 h hh p.1 : Icc 0 h) : ℝ), p.2) :=
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
    exact hYj.comp_continuous hg fun p => ⟨Subtype.mem _, mem_univ _⟩
  set Fn : ℝ × Config d N → ℝ≥0∞ := fun p => C.indicator 1 (Ψ p)
  have hFm : Measurable Fn := (measurable_one.indicator hCm).comp hΨc.measurable
  set G : Config d N → ℝ≥0∞ := fun Z => ∫⁻ t in Icc 0 h, Fn (t, Z)
  have hGm : Measurable G := hFm.lintegral_prod_left'
  have hGeq : ∀ Z, ∫⁻ t in Icc 0 h, C.indicator 1 (Y t Z) = G Z := fun Z =>
    setLIntegral_congr_fun measurableSet_Icc fun t ht => by
      simp only [Fn, hΨdef, projIcc_of_mem hh ht]
  set τ := 1 / (M * R)
  have hτ0 : 0 < τ := by positivity
  have hsubset : {Z : Config d N | (∃ t ∈ Icc 0 h, ¬ IsSep R (Y t Z)) ∧
      ∀ t ∈ Icc 0 h, (∀ s ∈ Ico 0 t, IsSep R (Y s Z)) → ‖Y t Z‖ ≤ M} ⊆
      C ∪ {Z | ENNReal.ofReal τ ≤ G Z} := by
    rintro Z ⟨hex, hb⟩
    rcases exit_occupation hR hM (hY0 Z) (hYd Z) hex hb with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by rw [mem_setOf_eq, ← hGeq]; exact h1)
  have hint : ∫⁻ Z, G Z = volume C * ENNReal.ofReal h := by
    simp only [G]
    rw [lintegral_lintegral_swap (f := fun (Z : Config d N) (t : ℝ) => Fn (t, Z))
      (by exact (hFm.comp measurable_swap).aemeasurable)]
    calc ∫⁻ t in Icc 0 h, ∫⁻ Z, Fn (t, Z) = ∫⁻ _t in Icc 0 h, volume C := by
          refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
          have : (fun Z => Fn (t, Z)) = (Y t ⁻¹' C).indicator 1 := by
            have hpt : ((projIcc 0 h hh t : Icc 0 h) : ℝ) = t := by rw [projIcc_of_mem hh ht]
            funext Z
            simp only [Fn, hΨdef, hpt]
            rfl
          rw [this, lintegral_indicator_one₀ (hCm.preimage
            (hYmp t ht).measurable).nullMeasurableSet, (hYmp t ht).measure_preimage
            hCm.nullMeasurableSet]
      _ = volume C * ENNReal.ofReal h := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero]
  have hmarkov := meas_ge_le_lintegral_div (μ := (volume : Measure (Config d N))) hGm.aemeasurable (ENNReal.ofReal_pos.2 hτ0).ne'
    ENNReal.ofReal_ne_top
  refine (measure_mono hsubset).trans ((measure_union_le _ _).trans ?_)
  rw [hint] at hmarkov
  have hτinv : ENNReal.ofReal τ = (ENNReal.ofReal (M * R))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
    simp only [τ, one_div]
  have hdiv : volume C * ENNReal.ofReal h / ENNReal.ofReal τ =
      volume C * ENNReal.ofReal h * ENNReal.ofReal (M * R) := by
    rw [hτinv, div_eq_mul_inv, inv_inv]
  rw [hdiv] at hmarkov
  calc volume C + volume {Z | ENNReal.ofReal τ ≤ G Z}
      ≤ volume C + volume C * ENNReal.ofReal h * ENNReal.ofReal (M * R) := by
        gcongr
    _ = (1 + ENNReal.ofReal (h * (M * R))) * volume C := by
        rw [ENNReal.ofReal_mul hh]; ring

/-- #nullbreakdown: with `d ≥ 2`, breakdown for every radius inside the `M`-box is Lebesgue-null. -/
theorem volume_breakdown_bounded_eq_zero (hd : 2 ≤ d) {c M h : ℝ} (hM : 0 < M) (hh : 0 ≤ h)
    {K : Pos d → Pos d} (Y : ℕ → ℝ → Config d N → Config d N) (hY0 : ∀ n Z, Y n 0 Z = Z)
    (hYd : ∀ n Z, ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun u => Y n u Z)
      (pairField c (truncK ((n : ℝ) + 1) K) (Y n t Z)) (Icc 0 h) t)
    (hYmp : ∀ n, ∀ t ∈ Icc 0 h, MeasurePreserving (Y n t) volume volume)
    (hYj : ∀ n, ContinuousOn (fun p : ℝ × Config d N => Y n p.1 p.2) (Icc 0 h ×ˢ univ)) :
    (volume : Measure (Config d N)) {Z | ∀ n : ℕ, (∃ t ∈ Icc 0 h, ¬ IsSep ((n : ℝ) + 1) (Y n t Z)) ∧
        ∀ t ∈ Icc 0 h, (∀ s ∈ Ico 0 t, IsSep ((n : ℝ) + 1) (Y n s Z)) → ‖Y n t Z‖ ≤ M} = 0 := by
  obtain ⟨K₀, hK₀, hK₀le⟩ := exists_volume_closeSet_le (d := d) (N := N) M
  set K' := K₀.toReal
  have hK' : K₀ = ENNReal.ofReal K' := (ENNReal.ofReal_toReal hK₀.ne).symm
  set A := (1 + h * M) * K' * 4 ^ d
  have hA : 0 ≤ A := by positivity
  have hbound : ∀ n : ℕ, (volume : Measure (Config d N)) {Z | ∀ n : ℕ,
      (∃ t ∈ Icc 0 h, ¬ IsSep ((n : ℝ) + 1) (Y n t Z)) ∧
        ∀ t ∈ Icc 0 h, (∀ s ∈ Ico 0 t, IsSep ((n : ℝ) + 1) (Y n s Z)) → ‖Y n t Z‖ ≤ M} ≤
      ENNReal.ofReal (A / ((n : ℝ) + 1)) := by
    intro n
    have hr : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
    have hr0 : (0 : ℝ) < (n : ℝ) + 1 := zero_lt_one.trans_le hr
    refine (measure_mono fun Z hZ => by simp only [mem_setOf_eq] at hZ ⊢; exact hZ n).trans ((volume_exitBnd_le hr0 hM hh (hY0 n) (hYd n)
      (hYmp n) (hYj n)).trans ?_)
    refine (mul_le_mul_right (hK₀le (4 / ((n : ℝ) + 1)) (by positivity)) _).trans ?_
    rw [hK', ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set r := (n : ℝ) + 1
    have hrd : r ^ 2 ≤ r ^ d := pow_le_pow_right₀ hr hd
    have hr2 : 0 < r ^ 2 := by positivity
    have hrdpos : 0 < r ^ d := by positivity
    have h1 : (1 + h * (M * r)) ≤ (1 + h * M) * r := by nlinarith [mul_nonneg hh hM.le]
    rw [div_pow]
    calc (1 + h * (M * r)) * (K' * (4 ^ d / r ^ d))
        = ((1 + h * (M * r)) * K' * 4 ^ d) / r ^ d := by ring
      _ ≤ (A * r) / r ^ d := by
          refine div_le_div_of_nonneg_right ?_ hrdpos.le
          simp only [A]
          have hK'0 : 0 ≤ K' := ENNReal.toReal_nonneg
          have h4 : (0 : ℝ) ≤ 4 ^ d := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hK'0 h4)]
      _ ≤ (A * r) / r ^ 2 := div_le_div_of_nonneg_left (by positivity) hr2 hrd
      _ = A / r := by field_simp
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (A / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_const_div_atTop_nhds_zero_nat A).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  exact le_antisymm (ge_of_tendsto' ht hbound) zero_le

end KineticRiesz.Impl.LaneE.Criterion
