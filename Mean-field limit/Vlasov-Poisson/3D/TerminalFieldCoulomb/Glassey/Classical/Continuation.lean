import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.LocalExistence

/-!
# Field-form solutions, gluing, and the continuation criterion

supporting estimate `g_local_existence` (continuation part, partial).

A *field-form solution on `[0, T]`* (`IsFieldSol c f₀ T E`) is a `C¹` spatial field `E` such that
`E = c (K * ρ_F)` on `[0, T]`, where `F = transportSol f₀ E` transports `f₀` along the
characteristics of `E`. By `IsC1SpaceField.linearVlasov`, `F` then has the frozen-class form on
`[0, T]` (`IsFieldSol.frozenForm`), and nothing has to be matched at junction times when two such
solutions are glued: the glued field is again `C¹` (`isC1SpaceField_glueField`).

* `IsFieldSol.glue`: a solution on `[0, T₁]` followed by a solution on `[0, T₂]` from the datum
  `F(T₁)` gives a solution on `[0, T₁ + T₂]`.
* `exists_fieldSol_of_apriori_of_fieldC1Lip` (**conditional helper**, consumes the UPDATE-3
  field-`C¹` shape `hF1` verbatim): *continuation criterion* — if every field-form solution on a
  sub-horizon `[0, T] ⊆ [0, N]` has support radius `≤ R` and Lipschitz constant `≤ L` (hypothesis
  `hap`, the a priori bounds that (4.36)–(4.51) and (4.25)/(4.34) are to supply), then a
  field-form solution on `[0, N]` exists. Neither `hF1` nor `hap` is discharged here.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal

open Classical in
/-- Transport of `f₀` along the characteristics of `E`: `F(t, z) = f₀((X, V)(0, t, z))`
(defined as `0` if `charField E` is not an `IsLipField`, which never happens below). -/
noncomputable def transportSol (f₀ : Phase → ℝ) (E : ℝ → Space → Space) : ℝ → Phase → ℝ :=
  if h : IsLipField (charField E) then fun t z => f₀ (h.flow t z 0) else fun _ _ => 0

theorem transportSol_eq {f₀ : Phase → ℝ} {E : ℝ → Space → Space} (h : IsLipField (charField E)) :
    transportSol f₀ E = fun t z => f₀ (h.flow t z 0) := by simp [transportSol, h]

/-- Field-form solution on `[0, T]`. -/
def IsFieldSol (c : ℝ) (f₀ : Phase → ℝ) (T : ℝ) (E : ℝ → Space → Space) : Prop :=
  (∃ DE : ℝ → Space → Space →L[ℝ] Space, IsC1SpaceField E DE) ∧
    ∀ t ∈ Icc 0 T, ∀ x, E t x = c • coulombField (transportSol f₀ E) t x

theorem coulombField_congr {f g : ℝ → Phase → ℝ} {t s : ℝ} (h : f t = g s) :
    coulombField f t = coulombField g s := by
  funext x
  simp only [coulombField, spatialDensity, h]

theorem IsFieldSol.mono {c : ℝ} {f₀ : Phase → ℝ} {T T' : ℝ} {E : ℝ → Space → Space}
    (h : IsFieldSol c f₀ T E) (hT : T' ≤ T) : IsFieldSol c f₀ T' E :=
  ⟨h.1, fun t ht x => h.2 t ⟨ht.1, ht.2.trans hT⟩ x⟩

/-- The frozen-class conjuncts on `[0, T]` for a field-form solution. -/
theorem IsFieldSol.frozenForm {c : ℝ} {f₀ : Phase → ℝ} {T : ℝ} {E : ℝ → Space → Space}
    (h : IsFieldSol c f₀ T E) (h0 : ContDiff ℝ 1 f₀) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => transportSol f₀ E p.1 p.2) (Ici 0 ×ˢ univ) ∧
      transportSol f₀ E 0 = f₀ ∧
      ∀ t ∈ Icc 0 T, ∀ x v,
        fderivWithin ℝ (fun p : ℝ × Phase => transportSol f₀ E p.1 p.2) (Ici 0 ×ˢ univ)
          (t, phase x v) (1, phase v (c • coulombField (transportSol f₀ E) t x)) = 0 := by
  obtain ⟨⟨DE, hE⟩, hEq⟩ := h
  obtain ⟨hC, hinit, heq⟩ := hE.linearVlasov h0
  rw [transportSol_eq hE.isC1Field.lip]
  refine ⟨hC, hinit, fun t ht x v => ?_⟩
  have := heq t ht.1 x v
  rw [hEq t ht x, transportSol_eq hE.isC1Field.lip] at this
  exact this

/-- Each time slice of a transported `C¹` datum is `C¹`. -/
theorem IsFieldSol.contDiff_slice {c : ℝ} {f₀ : Phase → ℝ} {T : ℝ} {E : ℝ → Space → Space}
    (h : IsFieldSol c f₀ T E) (h0 : ContDiff ℝ 1 f₀) (t : ℝ) :
    ContDiff ℝ 1 (transportSol f₀ E t) := by
  obtain ⟨⟨DE, hE⟩, -⟩ := h
  rw [transportSol_eq hE.isC1Field.lip]
  exact h0.comp ((hE.isC1Field.contDiff_flow_joint 0).comp
    (contDiff_const.prodMk contDiff_id))

/-! ### Gluing two fields at time `T₁` -/

/-- `E₁` up to time `T₁`, then `E₂` shifted by `T₁`. -/
noncomputable def glueField (T₁ : ℝ) (E₁ E₂ : ℝ → Space → Space) : ℝ → Space → Space :=
  fun t x => if t ≤ T₁ then E₁ t x else E₂ (t - T₁) x

/-- The corresponding derivative. -/
noncomputable def glueDeriv (T₁ : ℝ) (DE₁ DE₂ : ℝ → Space → Space →L[ℝ] Space) :
    ℝ → Space → Space →L[ℝ] Space :=
  fun t x => if t ≤ T₁ then DE₁ t x else DE₂ (t - T₁) x

variable {T₁ : ℝ} {E₁ E₂ : ℝ → Space → Space}

theorem glueField_of_le {t : ℝ} (h : t ≤ T₁) : glueField T₁ E₁ E₂ t = E₁ t :=
  funext fun _ => ite_eq_left h

theorem glueField_of_ge (hT : E₁ T₁ = E₂ 0) {t : ℝ} (h : T₁ ≤ t) :
    glueField T₁ E₁ E₂ t = E₂ (t - T₁) := by
  rcases h.lt_or_eq with h | rfl
  · exact funext fun _ => ite_eq_right (not_le.2 h)
  · rw [glueField_of_le le_rfl, sub_self, hT]

theorem isC1SpaceField_glueField {DE₁ DE₂ : ℝ → Space → Space →L[ℝ] Space}
    (hE₁ : IsC1SpaceField E₁ DE₁) (hE₂ : IsC1SpaceField E₂ DE₂) (hT : E₁ T₁ = E₂ 0) :
    IsC1SpaceField (glueField T₁ E₁ E₂) (glueDeriv T₁ DE₁ DE₂) := by
  have hsh : Continuous fun p : ℝ × Space => (p.1 - T₁, p.2) :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  refine ⟨⟨?_, fun T => ?_⟩, fun t x => ?_, ?_⟩
  · show Continuous fun p : ℝ × Space => if p.1 ≤ T₁ then E₁ p.1 p.2 else E₂ (p.1 - T₁) p.2
    refine Continuous.if_le hE₁.continuous (hE₂.continuous.comp hsh) continuous_fst
      continuous_const fun p hp => ?_
    show E₁ p.1 p.2 = E₂ (p.1 - T₁) p.2
    rw [hp, sub_self, hT]
  · obtain ⟨K₁, hK₁⟩ := hE₁.lipschitz T
    obtain ⟨K₂, hK₂⟩ := hE₂.lipschitz (T + |T₁|)
    refine ⟨max K₁ K₂, fun t ht => ?_⟩
    by_cases h : t ≤ T₁
    · rw [glueField_of_le h]
      exact (hK₁ t ht).weaken (le_max_left _ _)
    · rw [glueField_of_ge hT (le_of_not_ge h)]
      have h1 := neg_abs_le T₁
      have h2 := le_abs_self T₁
      exact (hK₂ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩).weaken (le_max_right _ _)
  · by_cases h : t ≤ T₁
    · rw [glueField_of_le h]
      show HasFDerivAt (E₁ t) (if t ≤ T₁ then DE₁ t x else DE₂ (t - T₁) x) x
      rw [ite_eq_left h]
      exact hE₁.hasFDerivAt t x
    · rw [glueField_of_ge hT (le_of_not_ge h)]
      show HasFDerivAt (E₂ (t - T₁)) (if t ≤ T₁ then DE₁ t x else DE₂ (t - T₁) x) x
      rw [ite_eq_right h]
      exact hE₂.hasFDerivAt _ x
  · show Continuous fun p : ℝ × Space => if p.1 ≤ T₁ then DE₁ p.1 p.2 else DE₂ (p.1 - T₁) p.2
    refine Continuous.if_le hE₁.continuous_deriv (hE₂.continuous_deriv.comp hsh) continuous_fst
      continuous_const fun p hp => ?_
    show DE₁ p.1 p.2 = DE₂ (p.1 - T₁) p.2
    rw [hp, sub_self]
    have h2 : HasFDerivAt (E₁ T₁) (DE₂ 0 p.2) p.2 := by
      rw [hT]; exact hE₂.hasFDerivAt 0 p.2
    exact (hE₁.hasFDerivAt T₁ p.2).unique h2

/-- Before the junction the glued flow is the first flow. -/
theorem flow_glue_of_le (hL : IsLipField (charField (glueField T₁ E₁ E₂)))
    (hL₁ : IsLipField (charField E₁)) {t s : ℝ} (ht : t ≤ T₁) (hs : s ≤ T₁) (z : Phase) :
    hL.flow t z s = hL₁.flow t z s := by
  have hmem : t ∈ Icc (min t s) (max t s) := ⟨min_le_left _ _, le_max_left _ _⟩
  refine (hL.eq_flow_of_Icc hmem (γ := hL₁.flow t z) (fun r hr => ?_) (hL₁.flow_self t z) s
    ⟨min_le_right _ _, le_max_right _ _⟩).symm
  have hr' : r ≤ T₁ := hr.2.trans (max_le ht hs)
  have e : charField (glueField T₁ E₁ E₂) r = charField E₁ r := by
    funext w; simp only [charField, glueField_of_le hr']
  rw [e]
  exact (hL₁.hasDerivAt_flow t z r).hasDerivWithinAt

/-- After the junction the glued flow is the shifted second flow. -/
theorem flow_glue_of_ge (hT : E₁ T₁ = E₂ 0) (hL : IsLipField (charField (glueField T₁ E₁ E₂)))
    (hL₂ : IsLipField (charField E₂)) {t s : ℝ} (ht : T₁ ≤ t) (hs : T₁ ≤ s) (z : Phase) :
    hL.flow t z s = hL₂.flow (t - T₁) z (s - T₁) := by
  have hmem : t ∈ Icc (min t s) (max t s) := ⟨min_le_left _ _, le_max_left _ _⟩
  refine (hL.eq_flow_of_Icc hmem (γ := fun r => hL₂.flow (t - T₁) z (r - T₁)) (fun r hr => ?_)
    (hL₂.flow_self _ z) s ⟨min_le_right _ _, le_max_right _ _⟩).symm
  have hr' : T₁ ≤ r := (le_min ht hs).trans hr.1
  have e : charField (glueField T₁ E₁ E₂) r = charField E₂ (r - T₁) := by
    funext w; simp only [charField, glueField_of_ge hT hr']
  rw [e]
  exact ((hL₂.hasDerivAt_flow (t - T₁) z (r - T₁)).comp_sub_const r T₁).hasDerivWithinAt

variable {c : ℝ} {f₀ : Phase → ℝ} {T₂ : ℝ}

/-- **Gluing.** A field-form solution on `[0, T₁]` followed by one on `[0, T₂]` from the datum
`F(T₁)` gives a field-form solution on `[0, T₁ + T₂]`, which equals the first before `T₁` and
the shifted second after `T₁`. -/
theorem IsFieldSol.glue (hT₁ : 0 ≤ T₁) (h₁ : IsFieldSol c f₀ T₁ E₁)
    (h₂ : IsFieldSol c (transportSol f₀ E₁ T₁) T₂ E₂) (hT₂ : 0 ≤ T₂) :
    IsFieldSol c f₀ (T₁ + T₂) (glueField T₁ E₁ E₂) ∧
      (∀ t ≤ T₁, transportSol f₀ (glueField T₁ E₁ E₂) t = transportSol f₀ E₁ t) ∧
      ∀ t, T₁ ≤ t → transportSol f₀ (glueField T₁ E₁ E₂) t =
        transportSol (transportSol f₀ E₁ T₁) E₂ (t - T₁) := by
  obtain ⟨⟨DE₁, hE₁⟩, hEq₁⟩ := h₁
  obtain ⟨⟨DE₂, hE₂⟩, hEq₂⟩ := h₂
  set L₁ := hE₁.isC1Field.lip
  set L₂ := hE₂.isC1Field.lip
  have hF₂0 : transportSol (transportSol f₀ E₁ T₁) E₂ 0 = transportSol f₀ E₁ T₁ := by
    rw [transportSol_eq L₂]
    funext z
    simp only [IsLipField.flow_self]
  have hT : E₁ T₁ = E₂ 0 := by
    funext x
    rw [hEq₁ T₁ ⟨hT₁, le_rfl⟩ x, hEq₂ 0 ⟨le_rfl, hT₂⟩ x, coulombField_congr hF₂0.symm]
  have hG := isC1SpaceField_glueField hE₁ hE₂ hT
  set L := hG.isC1Field.lip
  have hpre : ∀ t ≤ T₁, transportSol f₀ (glueField T₁ E₁ E₂) t = transportSol f₀ E₁ t := by
    intro t ht
    rw [transportSol_eq L, transportSol_eq L₁]
    funext z
    exact congrArg f₀ (flow_glue_of_le L L₁ ht hT₁ z)
  have hpost : ∀ t, T₁ ≤ t → transportSol f₀ (glueField T₁ E₁ E₂) t =
      transportSol (transportSol f₀ E₁ T₁) E₂ (t - T₁) := by
    intro t ht
    rw [transportSol_eq L, transportSol_eq L₂, transportSol_eq L₁]
    funext z
    show f₀ (L.flow t z 0) = f₀ (L₁.flow T₁ (L₂.flow (t - T₁) z 0) 0)
    rw [← L.flow_flow t z T₁ 0, flow_glue_of_le L L₁ le_rfl hT₁, flow_glue_of_ge hT L L₂ ht le_rfl,
      sub_self]
  refine ⟨⟨⟨_, hG⟩, fun t ht x => ?_⟩, hpre, hpost⟩
  by_cases h : t ≤ T₁
  · rw [glueField_of_le h, hEq₁ t ⟨ht.1, h⟩ x, coulombField_congr (hpre t h)]
  · have h' : T₁ ≤ t := le_of_not_ge h
    rw [glueField_of_ge hT h', hEq₂ (t - T₁) ⟨by linarith, by linarith [ht.2]⟩ x,
      coulombField_congr (hpost t h')]

/-- Local existence restated for field-form solutions (conditional through `hF1`). -/
theorem exists_isFieldSol_local_of_fieldC1Lip (c : ℝ)
    (hF1 : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
      ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
      ∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x,
          HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ))
    {R₀ M₀ L₀ : ℝ} (hR₀ : 0 ≤ R₀) (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀) :
    ∃ T > 0, ∀ f₀ : Phase → ℝ, IsDatum f₀ R₀ M₀ L₀ →
      ∃ E, IsFieldSol c f₀ T E ∧ IsLipBounded (transportSol f₀ E) T (2 * R₀ + 1) M₀ (2 * L₀) := by
  obtain ⟨T, hT, hloc⟩ := local_existence_of_fieldC1Lip c hF1 hR₀ hM₀ hL₀
  refine ⟨T, hT, fun f₀ hd => ?_⟩
  obtain ⟨E, DE, hE, hEq, hU⟩ := hloc f₀ hd
  rw [← transportSol_eq hE.isC1Field.lip] at hEq hU
  exact ⟨E, ⟨⟨DE, hE⟩, hEq⟩, hU⟩

/-- **Continuation criterion, conditional helper** (consumes `hF1`, the UPDATE-3 field-`C¹` shape,
verbatim, and the a priori bounds `hap`; discharges neither). If every field-form solution on a
sub-horizon of `[0, N]` keeps support radius `≤ R` and Lipschitz constant `≤ L`, a field-form
solution exists on `[0, N]` (with those bounds and sup `M₀`). -/
theorem exists_fieldSol_of_apriori_of_fieldC1Lip (c : ℝ)
    (hF1 : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
      ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
      ∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x,
          HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ))
    {f₀ : Phase → ℝ} {R₀ M₀ L₀ N R L : ℝ} (hd : IsDatum f₀ R₀ M₀ L₀) (hR₀ : 0 ≤ R₀)
    (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀) (hR : 0 ≤ R) (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hap : ∀ T ∈ Icc 0 N, ∀ E, IsFieldSol c f₀ T E → ∀ t ∈ Icc 0 T,
      (∀ x v, transportSol f₀ E t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R) ∧
      ∀ z z', |transportSol f₀ E t z - transportSol f₀ E t z'| ≤ L * ‖z - z'‖) :
    ∃ E, IsFieldSol c f₀ N E ∧ IsLipBounded (transportSol f₀ E) N R M₀ L := by
  obtain ⟨τ, hτ, hloc⟩ := exists_isFieldSol_local_of_fieldC1Lip c hF1 hR hM₀ hL
  obtain ⟨T₀, hT₀, hloc₀⟩ := exists_isFieldSol_local_of_fieldC1Lip c hF1 hR₀ hM₀ hL₀
  have hstep : ∀ k : ℕ, ∃ E, IsFieldSol c f₀ (min (k * τ) N) E := by
    intro k
    induction k with
    | zero =>
      obtain ⟨E, hE, -⟩ := hloc₀ f₀ hd
      have h0 : min ((0 : ℕ) * τ) N ≤ T₀ := by
        rw [Nat.cast_zero, zero_mul]
        exact (min_le_left _ _).trans hT₀.le
      exact ⟨E, hE.mono h0⟩
    | succ k ih =>
      obtain ⟨E, hE⟩ := ih
      by_cases hk : N ≤ k * τ
      · refine ⟨E, ?_⟩
        rw [min_eq_right hk, min_eq_right (hk.trans (by push_cast; linarith))] at *
        exact hE
      · push Not at hk
        rw [min_eq_left hk.le] at hE
        have hk0 : 0 ≤ (k : ℝ) * τ := by positivity
        obtain ⟨hsupp, hlip⟩ := hap (k * τ) ⟨hk0, hk.le⟩ E hE (k * τ) ⟨hk0, le_rfl⟩
        have hd' : IsDatum (transportSol f₀ E (k * τ)) R M₀ L := by
          refine ⟨hE.contDiff_slice hd.contDiff _, hsupp, fun z => ?_, hlip⟩
          obtain ⟨⟨DE, hE'⟩, -⟩ := hE
          rw [transportSol_eq hE'.isC1Field.lip]
          exact hd.bound _
        obtain ⟨E₂, hE₂, -⟩ := hloc _ hd'
        obtain ⟨hG, -, -⟩ := hE.glue hk0 hE₂ hτ.le
        refine ⟨_, hG.mono ((min_le_left _ _).trans (le_of_eq ?_))⟩
        push_cast; ring
  obtain ⟨k, hk⟩ := exists_nat_ge (N / τ)
  have hNk : N ≤ k * τ := by rwa [div_le_iff₀ hτ] at hk
  obtain ⟨E, hE⟩ := hstep k
  rw [min_eq_right hNk] at hE
  refine ⟨E, hE, fun t ht x v hne => (hap N ⟨hN, le_rfl⟩ E hE t ht).1 x v hne, fun t _ z => ?_, hL,
    fun t ht z z' => (hap N ⟨hN, le_rfl⟩ E hE t ht).2 z z'⟩
  obtain ⟨⟨DE, hE'⟩, -⟩ := hE
  rw [transportSol_eq hE'.isC1Field.lip]
  exact hd.bound _

end TerminalFieldCoulomb.Glassey
