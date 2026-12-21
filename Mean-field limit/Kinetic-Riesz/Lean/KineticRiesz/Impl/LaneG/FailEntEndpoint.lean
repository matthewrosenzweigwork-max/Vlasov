module

public import KineticRiesz.Impl.LaneG.FailEntEquiv

/-!
# th:failure (iv), node Fiv2 (part d4-1): the endpoint law of a bounded central law

Source: sec:jointentropy l.6450-6455 ("Volume preservation transfers it to either endpoint ...
The two images have at most twice that volume").

For a law `μ ≤ K · volume` on a measurable set `S` (and null off `S`), and
`E = exactFlowAt (odeField s lam) (-h) h t` with `t ∈ [-h, h]`:

* `endSet s lam h t S = E '' (S ∩ sol) ∪ (S \ sol)` (`sol` = solvable on `[-h, h]`; `E` is the
  identity off `sol`, so no solvability assumption is needed);
* `map_exactFlowAt_le_endSet`: `endSet` is measurable, has volume at most `volume S`, carries
  `μ.map E`, and `μ.map E ≤ 2K · volume` on it;
* `card_filter_comp_mem_endSet_le`, `comp_blkPerm_mem_endSet_iff`: the permutation count (doubled)
  and invariance under moving whole groups pass from `S` to `endSet`.

Uses G's staged, proved `failure_I2_iface` (unconditional). Proof-internal helpers for
th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Finset KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d N : ℕ}

/-- The configurations solvable on `[-h, h]`. -/
@[expose] def solSet (d N : ℕ) (s lam h : ℝ) : Set (Config d N) :=
  {Z | ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h Z x}

/-- The endpoint support. -/
@[expose] def endSet (s lam h t : ℝ) (S : Set (Config d N)) : Set (Config d N) :=
  exactFlowAt (odeField s lam) (-h) h t '' (S ∩ solSet d N s lam h) ∪ (S \ solSet d N s lam h)

open Classical in
theorem exactFlowAt_eq_piecewise {s lam h : ℝ} {Φ : ℝ → Config d N → Config d N}
    (hagree : ∀ Z x, IsCFSolutionIcc (odeField s lam) (-h) h Z x → ∀ t ∈ Icc (-h) h, Φ t Z = x t)
    {t : ℝ} (ht : t ∈ Icc (-h) h) (Z : Config d N) :
    exactFlowAt (odeField s lam) (-h) h t Z = (solSet d N s lam h).piecewise (Φ t) id Z := by
  classical
  by_cases hZ : Z ∈ solSet d N s lam h
  · rw [piecewise_eq_of_mem _ _ _ hZ]
    exact (hagree _ _ (exactFlowAt_spec hZ) t ht).symm
  · rw [piecewise_eq_of_notMem _ _ _ hZ]
    have hZ' : ¬ ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h Z x := hZ
    simp only [exactFlowAt, hZ', ↓reduceDIte, id]

/-- Fiv2d4-1: the endpoint law. -/
theorem map_exactFlowAt_le_endSet {s lam h : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hlam : 0 < lam) (hh : 0 ≤ h) {t : ℝ} (ht : t ∈ Icc (-h) h) {μ : Measure (Config d N)}
    {S : Set (Config d N)} (hSm : MeasurableSet S) {K : ℝ}
    (hμ : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal K * volume (A ∩ S)) (hμS : μ Sᶜ = 0) :
    MeasurableSet (endSet s lam h t S) ∧ volume (endSet s lam h t S) ≤ volume S ∧
      (μ.map (exactFlowAt (odeField s lam) (-h) h t)) (endSet s lam h t S)ᶜ = 0 ∧
      ∀ A, MeasurableSet A → (μ.map (exactFlowAt (odeField s lam) (-h) h t)) A ≤
        ENNReal.ofReal (2 * K) * volume (A ∩ endSet s lam h t S) := by
  classical
  obtain ⟨Φ, hsolm, hΦm, hagree, hinj⟩ := failure_I2_iface d N s lam h hs hlam hh
  have hsolm' : MeasurableSet (solSet d N s lam h) := hsolm
  set E := exactFlowAt (odeField s lam) (-h) h t with hEdef
  have hEpw : E = (solSet d N s lam h).piecewise (Φ t) id :=
    funext (exactFlowAt_eq_piecewise hagree ht)
  have hEm : Measurable E := by rw [hEpw]; exact (hΦm t).piecewise hsolm' measurable_id
  have hEΦ : EqOn E (Φ t) (S ∩ solSet d N s lam h) := fun Z hZ => by
    rw [hEpw, piecewise_eq_of_mem _ _ _ hZ.2]
  have hS1 : S ∩ solSet d N s lam h ⊆ solSet d N s lam h := inter_subset_right
  have hS1m : MeasurableSet (S ∩ solSet d N s lam h) := hSm.inter hsolm'
  obtain ⟨hIm, hIv⟩ := (hinj t ht).2 _ hS1 hS1m
  have himg : E '' (S ∩ solSet d N s lam h) = Φ t '' (S ∩ solSet d N s lam h) := hEΦ.image_eq
  have hTm : MeasurableSet (endSet s lam h t S) := by
    unfold endSet; rw [← hEdef, himg]; exact hIm.union (hSm.diff hsolm')
  refine ⟨hTm, ?_, ?_, fun A hA => ?_⟩
  · unfold endSet
    rw [← hEdef, himg]
    calc volume (Φ t '' (S ∩ solSet d N s lam h) ∪ (S \ solSet d N s lam h))
        ≤ volume (Φ t '' (S ∩ solSet d N s lam h)) + volume (S \ solSet d N s lam h) :=
          measure_union_le _ _
      _ = volume S := by rw [hIv, measure_inter_add_sdiff _ hsolm']
  · rw [Measure.map_apply hEm hTm.compl]
    refine measure_mono_null (fun Z hZ => Set.mem_compl fun hZS => hZ ?_) hμS
    by_cases hZs : Z ∈ solSet d N s lam h
    · exact Or.inl ⟨Z, ⟨hZS, hZs⟩, rfl⟩
    · refine Or.inr ?_
      have : E Z = Z := by rw [hEpw, piecewise_eq_of_notMem _ _ _ hZs]; rfl
      rw [this]; exact ⟨hZS, hZs⟩
  · rw [Measure.map_apply hEm hA]
    have hK0 : ENNReal.ofReal (2 * K) = 2 * ENNReal.ofReal K := by
      by_cases hK : 0 ≤ K
      · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      · push Not at hK
        rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_of_nonpos hK.le, mul_zero]
    have hB1 : MeasurableSet (E ⁻¹' A ∩ (S ∩ solSet d N s lam h)) := (hEm hA).inter hS1m
    have h1 : μ (E ⁻¹' A ∩ (S ∩ solSet d N s lam h)) ≤
        ENNReal.ofReal K * volume (A ∩ endSet s lam h t S) := by
      refine (hμ _ hB1).trans (mul_le_mul' le_rfl ?_)
      have hsub : E ⁻¹' A ∩ (S ∩ solSet d N s lam h) ∩ S ⊆ S ∩ solSet d N s lam h :=
        fun Z hZ => hZ.1.2
      have hBm : MeasurableSet (E ⁻¹' A ∩ (S ∩ solSet d N s lam h) ∩ S) := hB1.inter hSm
      rw [← ((hinj t ht).2 _ (hsub.trans hS1) hBm).2]
      refine measure_mono ?_
      rintro _ ⟨Z, hZ, rfl⟩
      refine ⟨?_, Or.inl ⟨Z, hZ.1.2, hEΦ hZ.1.2⟩⟩
      rw [← hEΦ hZ.1.2]; exact hZ.1.1
    have h2 : μ (E ⁻¹' A ∩ (S \ solSet d N s lam h)) ≤
        ENNReal.ofReal K * volume (A ∩ endSet s lam h t S) := by
      have hEq : E ⁻¹' A ∩ (S \ solSet d N s lam h) = A ∩ (S \ solSet d N s lam h) := by
        have hid : ∀ Z, Z ∉ solSet d N s lam h → E Z = Z := fun Z hZs => by
          rw [hEpw, piecewise_eq_of_notMem _ _ _ hZs]; rfl
        ext Z
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by rwa [hid Z h2.2] at h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by rwa [hid Z h2.2], h2⟩
      rw [hEq]
      refine (hμ _ (hA.inter (hSm.diff hsolm'))).trans (mul_le_mul' le_rfl (measure_mono ?_))
      rintro Z ⟨⟨hZA, hZd⟩, -⟩
      exact ⟨hZA, Or.inr hZd⟩
    calc μ (E ⁻¹' A) = μ (E ⁻¹' A ∩ S) := (measure_inter_conull hμS).symm
      _ = μ (E ⁻¹' A ∩ (S ∩ solSet d N s lam h) ∪ E ⁻¹' A ∩ (S \ solSet d N s lam h)) := by
          rw [← Set.inter_union_distrib_left, Set.inter_union_sdiff]
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal K * volume (A ∩ endSet s lam h t S) +
          ENNReal.ofReal K * volume (A ∩ endSet s lam h t S) := add_le_add h1 h2
      _ = _ := by rw [hK0, two_mul, add_mul]

open Classical in
/-- The permutation count passes from `S` to `endSet` (doubled). -/
theorem card_filter_comp_mem_endSet_le {s lam h : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hlam : 0 < lam) (hh : 0 ≤ h) {t : ℝ} (ht : t ∈ Icc (-h) h) {S : Set (Config d N)} {G : ℕ}
    (hG : ∀ Y, #{σ : Equiv.Perm (Fin N) | Y ∘ σ ∈ S} ≤ G) (Z : Config d N) :
    #{σ : Equiv.Perm (Fin N) | Z ∘ σ ∈ endSet s lam h t S} ≤ 2 * G := by
  have hsub : ∀ (T : Set (Config d N)), T ⊆ S → ∀ Y,
      #{σ : Equiv.Perm (Fin N) | Y ∘ σ ∈ T} ≤ G := fun T hT Y =>
    (Finset.card_le_card (Finset.monotone_filter_right _ fun σ _ h => hT h)).trans (hG Y)
  have h1 := card_filter_comp_mem_image_le (exactFlowAt (odeField s lam) (-h) h t)
    (D := solSet d N s lam h) inter_subset_right
    (fun σ Y hY => (solvable_comp_perm_iff s lam (-h) h σ Y).2 hY)
    (injOn_exactFlowAt hs hlam hh ht)
    (fun σ Y _ => exactFlowAt_comp_perm hs hlam hh ht σ Y) (hsub _ inter_subset_left) Z
  have h2 := hsub (S \ solSet d N s lam h) Set.sdiff_subset Z
  calc #{σ : Equiv.Perm (Fin N) | Z ∘ σ ∈ endSet s lam h t S}
      ≤ #(({σ : Equiv.Perm (Fin N) | Z ∘ σ ∈
            exactFlowAt (odeField s lam) (-h) h t '' (S ∩ solSet d N s lam h)} :
              Finset (Equiv.Perm (Fin N))) ∪
          ({σ : Equiv.Perm (Fin N) | Z ∘ σ ∈ S \ solSet d N s lam h} :
              Finset (Equiv.Perm (Fin N)))) := by
        refine Finset.card_le_card fun σ hσ => ?_
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, endSet,
          Set.mem_union] at hσ ⊢
        exact hσ
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ G + G := add_le_add (by convert h1) (by convert h2)
    _ = 2 * G := (two_mul G).symm

/-- Invariance under moving whole groups passes from `S` to `endSet`. -/
theorem comp_blkPerm_mem_endSet_iff {m n : ℕ} {s lam h : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hlam : 0 < lam) (hh : 0 ≤ h) {t : ℝ}
    (ht : t ∈ Icc (-h) h) {S : Set (Config d (m * n))}
    (hS : ∀ (τ : Equiv.Perm (Fin n)) Y, Y ∘ blkPerm τ ∈ S ↔ Y ∈ S) (τ : Equiv.Perm (Fin n))
    (Z : Config d (m * n)) :
    Z ∘ blkPerm τ ∈ endSet s lam h t S ↔ Z ∈ endSet s lam h t S := by
  have hsol : ∀ (τ : Equiv.Perm (Fin n)) Y, Y ∘ blkPerm τ ∈ solSet d (m * n) s lam h ↔
      Y ∈ solSet d (m * n) s lam h := fun τ Y => solvable_comp_perm_iff s lam (-h) h _ Y
  have h1 := comp_blkPerm_mem_image_iff (exactFlowAt (odeField s lam) (-h) h t)
    (S := S ∩ solSet d (m * n) s lam h)
    (fun σ Y _ => exactFlowAt_comp_perm hs hlam hh ht σ Y)
    (fun τ Y => by simp only [mem_inter_iff, hS τ Y, hsol τ Y]) τ Z
  have h2 : Z ∘ blkPerm τ ∈ S \ solSet d (m * n) s lam h ↔ Z ∈ S \ solSet d (m * n) s lam h := by
    simp only [Set.mem_sdiff, hS τ Z, hsol τ Z]
  unfold endSet
  simp only [mem_union, h1, h2]

end KineticRiesz.Impl.LaneG.FailEnt
