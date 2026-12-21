module

public import KineticRiesz.LaneG.FailureLiouville

/-!
# th:failure, sub-chain (ii): assembly of interface I2

Forward exact map on `[0,h]` = E's `particlePath` (measurable by E's `measurable_particlePath`); on the
`n`-th separation set it equals E's truncated flow `X^{n+1}` (injective, volume preserving,
`exists_truncFlow`), whence injectivity and volume of images on the survival set. Backward times by
`velRev`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz.LaneG KineticRiesz.Impl.LaneE.Criterion
open scoped NNReal

variable {d N : ℕ}

/-- Forward exact map on `[0,h]` (E's particle path, clamped in time). -/
@[expose] def fwdMap (F : Config d N → Config d N) {h : ℝ} (hh : 0 ≤ h) (t : ℝ) (Z : Config d N) :
    Config d N :=
  particlePath F h Z (projIcc 0 h hh t)

/-- Forward facts for a kernel with E's bounds: on the survival set the forward map at a time
`τ ∈ [0,h]` is injective, measurable, and preserves the volume of measurable subsets. -/
theorem fwdMap_facts (c : ℝ) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {h : ℝ} (hh : 0 ≤ h) :
    MeasurableSet {Z : Config d N | SurvivesOn (pairField c K) h Z} ∧
    (∀ t, Measurable (fwdMap (pairField (N := N) c K) hh t)) ∧
    (∀ (Z : Config d N) z, IsCFSolution (pairField c K) h Z z → ∀ t ∈ Icc (0 : ℝ) h,
      fwdMap (pairField c K) hh t Z = z t) ∧
    ∀ τ ∈ Icc (0 : ℝ) h,
      InjOn (fwdMap (pairField c K) hh τ) {Z : Config d N | SurvivesOn (pairField c K) h Z} ∧
      ∀ B ⊆ {Z : Config d N | SurvivesOn (pairField c K) h Z}, MeasurableSet B →
        MeasurableSet (fwdMap (pairField c K) hh τ '' B) ∧
          volume (fwdMap (pairField c K) hh τ '' B) = volume B := by
  classical
  have hR1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have := n.cast_nonneg (α := ℝ); linarith
  have hRpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => zero_lt_one.trans_le (hR1 n)
  have hex := fun n : ℕ => exists_truncFlow (d := d) (N := N) c (hR1 n) hK2 hKb hs hh
  choose X hX using hex
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) h := ⟨le_rfl, hh⟩
  set Y : ℕ → ℝ → Config d N → Config d N := fun n => X n 0 with hYdef
  have hY0 : ∀ n Z, Y n 0 Z = Z := fun n => (hX n 0 h0).1
  have hYc : ∀ n Z, ContinuousOn (fun u => Y n u Z) (Icc 0 h) := fun n => (hX n 0 h0).2.1
  have hYd := fun n => (hX n 0 h0).2.2.1
  have hYt := fun n => (hX n 0 h0).2.2.2
  obtain ⟨hsol, -, hSmeas, hsurv_eq, hSf, -⟩ := measurable_particlePath_of_flows c hK2 hKb hs Y hY0 hYc
    hYd (fun n t ht => (hYt n t ht).1)
  have hpp := (measurable_particlePath (d := d) (N := N) c hK2 hKb hs hh).2
  have hLip : ∀ n : ℕ, ∃ L : ℝ≥0, LipschitzWith L (pairField (N := N) c (truncK ((n : ℝ) + 1) K)) :=
    fun n => by
      obtain ⟨L₀, hL₀⟩ := exists_lipschitz_truncK hK2 hKb hs (hR1 n)
      exact pairField_truncK_lipschitz c hL₀
  choose L hL using hLip
  have hagree : ∀ (Z : Config d N) z, IsCFSolution (pairField c K) h Z z → ∀ t ∈ Icc (0 : ℝ) h,
      fwdMap (pairField c K) hh t Z = z t := by
    intro Z z hz t ht
    simp only [fwdMap, projIcc_of_mem hh ht]
    exact particlePath_eq_of_isCFSolution c hK2 hKb hs hz ⟨t, ht⟩
  -- on `sepSet n` the forward map is `Y n`, and `sepSet` increases
  have hfY : ∀ n (Z : Config d N), Z ∈ sepSet Y h n → ∀ t ∈ Icc (0 : ℝ) h, fwdMap (pairField c K) hh t Z = Y n t Z :=
    fun n Z hZ t ht => hagree Z _ (hsol n Z hZ) t ht
  have hmono : ∀ n k (Z : Config d N), Z ∈ sepSet Y h n → n ≤ k → Z ∈ sepSet Y h k := by
    intro n k Z hZ hnk t ht
    have hz := hsol n Z hZ
    have hsepz : ∀ u ∈ Icc (0 : ℝ) h, IsSep ((k : ℝ) + 1) (Y n u Z) := fun u hu =>
      IsSep.mono (hRpos n).le (by have : (n : ℝ) ≤ k := (by exact_mod_cast hnk); linarith) (hZ u hu)
    have heq := flow_eqOn_of_isCFSolution c (hRpos k) (hL k) (hY0 k Z) (hYc k Z) (hYd k Z) hz hsepz
    have he := heq ht
    simp only at he
    rw [← he]; exact hsepz t ht
  have hcover : ∀ Z : Config d N, SurvivesOn (pairField c K) h Z → ∃ n, Z ∈ sepSet Y h n := by
    intro Z hZ
    have : Z ∈ ⋃ n, sepSet Y h n := hsurv_eq ▸ hZ
    exact mem_iUnion.1 this
  refine ⟨hSf, fun t => hpp _, hagree, fun τ hτ => ?_⟩
  have hinj : InjOn (fwdMap (pairField c K) hh τ) {Z : Config d N | SurvivesOn (pairField c K) h Z} := by
    intro Z hZ Z' hZ' he
    obtain ⟨n, hn⟩ := hcover Z hZ
    obtain ⟨m, hm⟩ := hcover Z' hZ'
    have hk := hmono n (max n m) Z hn (le_max_left _ _)
    have hk' := hmono m (max n m) Z' hm (le_max_right _ _)
    rw [hfY _ Z hk τ hτ, hfY _ Z' hk' τ hτ] at he
    exact (hYt (max n m) τ hτ).2.1 he
  refine ⟨hinj, fun B hB hBm => ?_⟩
  set Bn : ℕ → Set (Config d N) := fun n => B ∩ disjointed (sepSet Y h) n with hBn
  have hBn_m : ∀ n, MeasurableSet (Bn n) := fun n => hBm.inter (MeasurableSet.disjointed hSmeas n)
  have hBn_sub : ∀ n, Bn n ⊆ sepSet Y h n := fun n => inter_subset_right.trans (disjointed_subset _ n)
  have hBU : B = ⋃ n, Bn n := by
    rw [← inter_iUnion, iUnion_disjointed]
    refine (inter_eq_left.2 fun Z hZ => ?_).symm
    exact mem_iUnion.2 (hcover Z (hB hZ))
  have hdisjB : Pairwise (Function.onFun Disjoint Bn) := fun i j hij =>
    ((disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right)
  have himg : ∀ n, fwdMap (pairField c K) hh τ '' Bn n = Y n τ '' Bn n := fun n =>
    image_congr fun Z hZ => hfY n Z (hBn_sub n hZ) τ hτ
  have himg_m : ∀ n, MeasurableSet (Y n τ '' Bn n) := fun n =>
    (hBn_m n).image_of_continuousOn_injOn (hYt n τ hτ).1.continuousOn (hYt n τ hτ).2.1.injOn
  have himg_v : ∀ n, volume (Y n τ '' Bn n) = volume (Bn n) := fun n => by
    rw [← (hYt n τ hτ).2.2.measure_preimage (himg_m n).nullMeasurableSet,
      preimage_image_eq _ (hYt n τ hτ).2.1]
  have hUimg : fwdMap (pairField c K) hh τ '' B = ⋃ n, Y n τ '' Bn n := by
    conv_lhs => rw [hBU]
    rw [image_iUnion]
    exact iUnion_congr himg
  have hdisjI : Pairwise (Function.onFun Disjoint fun n => Y n τ '' Bn n) := by
    intro i j hij
    show Disjoint (Y i τ '' Bn i) (Y j τ '' Bn j)
    rw [← himg i, ← himg j]
    refine Set.disjoint_left.2 ?_
    rintro W ⟨Z, hZ, rfl⟩ ⟨Z', hZ', he⟩
    have hZB : Z ∈ B := hZ.1
    have hZ'B : Z' ∈ B := hZ'.1
    have := hinj (hB hZ'B) (hB hZB) he
    subst this
    exact Set.disjoint_left.1 (hdisjB hij) hZ hZ'
  refine ⟨hUimg ▸ MeasurableSet.iUnion himg_m, ?_⟩
  rw [hUimg, measure_iUnion hdisjI himg_m, hBU, measure_iUnion hdisjB hBn_m]
  exact tsum_congr himg_v

/-- **Interface I2** (sub-chain (ii)). -/
theorem failure_liouville_I2 (d N : ℕ) (s lam h : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (_hlam : 0 < lam) (hh : 0 ≤ h) :
    ∃ Φ : ℝ → Config d N → Config d N,
      MeasurableSet {Z : Config d N | ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h Z x} ∧
      (∀ t, Measurable (Φ t)) ∧
      (∀ Z x, IsCFSolutionIcc (odeField s lam) (-h) h Z x → ∀ t ∈ Icc (-h) h, Φ t Z = x t) ∧
      ∀ t ∈ Icc (-h) h,
        InjOn (Φ t) {Z | ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h Z x} ∧
        ∀ A ⊆ {Z : Config d N | ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h Z x}, MeasurableSet A →
          MeasurableSet (Φ t '' A) ∧ volume (Φ t '' A) = volume A := by
  classical
  have hs0 : 0 ≤ s := by rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1.le; exact h1.ge]
  obtain ⟨CK, -, hKb⟩ := kernelBounds_rieszForce (d := d) hs0
  have hK2 : ContDiffOn ℝ 2 (rieszForce (d := d) s) {0}ᶜ := contDiffOn_rieszForce s
  set c : ℝ := lam / N
  have hF : (odeField s lam : Config d N → Config d N) = pairField c (rieszForce s) := rfl
  obtain ⟨hSf, hfm, hagree, hfac⟩ := fwdMap_facts (N := N) c hK2 hKb hs0 hh
  set f := fwdMap (pairField (N := N) c (rieszForce s)) hh
  set Sf := {Z : Config d N | SurvivesOn (pairField c (rieszForce s)) h Z}
  have hG : {Z : Config d N | ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h Z x} =
      Sf ∩ velRev ⁻¹' Sf := by
    ext Z; rw [hF]; exact exists_isCFSolutionIcc_iff c _ hh Z
  have hvm : Measurable (velRev (d := d) (N := N)) := continuous_velRev.measurable
  refine ⟨fun t Z => if 0 ≤ t then f t Z else velRev (f (-t) (velRev Z)), ?_, fun t => ?_, ?_, ?_⟩
  · rw [hG]; exact hSf.inter (hvm hSf)
  · by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte]; exact hfm t
    · simp only [ht, ↓reduceIte]; exact hvm.comp ((hfm (-t)).comp hvm)
  · intro Z x hx t ht
    rw [hF] at hx
    have H := isCFSolution_of_Icc c _ hh hx
    by_cases h0 : 0 ≤ t
    · simp only [h0, ↓reduceIte]; exact hagree Z x H.1 t ⟨h0, ht.2⟩
    · simp only [h0, ↓reduceIte]
      rw [hagree _ _ H.2 (-t) ⟨by linarith, by linarith [ht.1]⟩, neg_neg, velRev_velRev]
  · intro t ht
    rw [hG]
    by_cases h0 : 0 ≤ t
    · have hτ : t ∈ Icc (0 : ℝ) h := ⟨h0, ht.2⟩
      obtain ⟨hinj, hvol⟩ := hfac t hτ
      simp only [h0, ↓reduceIte]
      exact ⟨hinj.mono inter_subset_left, fun A hA hAm => hvol A (hA.trans inter_subset_left) hAm⟩
    · have hτ : -t ∈ Icc (0 : ℝ) h := ⟨by linarith, by linarith [ht.1]⟩
      obtain ⟨hinj, hvol⟩ := hfac (-t) hτ
      simp only [h0, ↓reduceIte]
      refine ⟨fun Z hZ Z' hZ' he => ?_, fun A hA hAm => ?_⟩
      · have he' := congrArg velRev he
        simp only [velRev_velRev] at he'
        have := hinj hZ.2 hZ'.2 he'
        simpa [velRev_velRev] using congrArg velRev this
      · have hcomp : (fun Z => velRev (f (-t) (velRev Z))) '' A =
            velRev '' (f (-t) '' (velRev '' A)) := by
          rw [image_image, image_image]
        have hA' : velRev '' A ⊆ Sf := by
          rintro _ ⟨Z, hZ, rfl⟩; exact (hA hZ).2
        have hA'm : MeasurableSet (velRev '' A) := by rw [← velRev_preimage]; exact hvm hAm
        obtain ⟨hWm, hWv⟩ := hvol _ hA' hA'm
        rw [hcomp, ← velRev_preimage]
        refine ⟨hvm hWm, ?_⟩
        rw [measurePreserving_velRev.measure_preimage hWm.nullMeasurableSet, hWv, ← velRev_preimage,
          measurePreserving_velRev.measure_preimage hAm.nullMeasurableSet]

/-- **Interface I2**, byte-identical text of FAILURE_SPLIT.md / probes/SplitIfaces3.lean. -/
theorem failure_I2_iface (d N : ℕ) (s lam h : ℝ) :
  (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) → 0 < lam → 0 ≤ h →
  ∃ Φ : ℝ → Config d N → Config d N,
    MeasurableSet {Z : Config d N | ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h Z x} ∧
    (∀ t, Measurable (Φ t)) ∧
    (∀ Z x, IsCFSolutionIcc (odeField s lam) (-h) h Z x → ∀ t ∈ Icc (-h) h, Φ t Z = x t) ∧
    ∀ t ∈ Icc (-h) h,
      InjOn (Φ t) {Z | ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h Z x} ∧
      ∀ A ⊆ {Z : Config d N | ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h Z x}, MeasurableSet A →
        MeasurableSet (Φ t '' A) ∧ volume (Φ t '' A) = volume A :=
  fun hs hlam hh => failure_liouville_I2 d N s lam h hs hlam hh

end KineticRiesz.Impl.LaneG.Failure
