import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.LipBounded

/-!
# The iteration (4.35) and its `C⁰` limit

supporting estimate `g_local_existence` (partial). `iterSeq c f₀ T n` is the sequence
`u₀ = f₀`, `u_{n+1}(t, z) = f₀((X, V)_n(0, t, z))` along the characteristics of
`clampField c u_n T` (`iterNext`). On a short interval `[0, T]`:

* `iterSeq_invariant_of_fieldC1Lip` (**conditional helper**): every iterate is `C¹` with support
  in `‖x‖, ‖v‖ ≤ Rs`, `|u_n| ≤ M₀`, `z`-Lipschitz constant `≤ Ls`. The `C¹` regularity of each
  iterate consumes the forwarded field-`C¹` shape for Lipschitz densities (`hF1`, UPDATE 3 of
  `ConsumedEstimates.md`, verbatim) at every step; it is NOT discharged here.
* `iterSeq_succ_le_of_fieldC1Lip`: if the contraction factor of `iterationStep_contraction` is
  `≤ 1/2`, then `|u_n - u_{n+1}| ≤ 4 M₀ / 2 / 2ⁿ` on `[0, T]`.
* `iterLim`: the pointwise limit; `iterSeq_sub_iterLim_le_of_fieldC1Lip` (rate `4 M₀ / 2ⁿ`) and
  `iterLim_isLipBounded_of_fieldC1Lip` (same support / sup / Lipschitz bounds).
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal

/-- Standing hypotheses on the datum: `C¹`, support in `‖x‖, ‖v‖ ≤ R₀`, `|f₀| ≤ M₀`,
Lipschitz constant `L₀`. -/
structure IsDatum (f₀ : Phase → ℝ) (R₀ M₀ L₀ : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 f₀
  support : ∀ x v, f₀ (phase x v) ≠ 0 → ‖x‖ ≤ R₀ ∧ ‖v‖ ≤ R₀
  bound : ∀ z, |f₀ z| ≤ M₀
  lip : ∀ z z', |f₀ z - f₀ z'| ≤ L₀ * ‖z - z'‖

open Classical in
/-- One iteration step: transport `f₀` along the characteristics of `clampField c u T`
(defined as `0` if that field is not an `IsLipField`, which never happens below). -/
noncomputable def iterNext (c : ℝ) (f₀ : Phase → ℝ) (T : ℝ) (u : ℝ → Phase → ℝ) :
    ℝ → Phase → ℝ :=
  if h : IsLipField (charField (clampField c u T)) then fun t z => f₀ (h.flow t z 0)
  else fun _ _ => 0

theorem iterNext_eq {c : ℝ} {f₀ : Phase → ℝ} {T : ℝ} {u : ℝ → Phase → ℝ}
    (h : IsLipField (charField (clampField c u T))) :
    iterNext c f₀ T u = fun t z => f₀ (h.flow t z 0) := by simp [iterNext, h]

/-- The iterates (4.35): `u₀ = f₀`, `u_{n+1} = iterNext c f₀ T u_n`. -/
noncomputable def iterSeq (c : ℝ) (f₀ : Phase → ℝ) (T : ℝ) : ℕ → ℝ → Phase → ℝ
  | 0 => fun _ => f₀
  | n + 1 => iterNext c f₀ T (iterSeq c f₀ T n)

theorem iterSeq_succ (c : ℝ) (f₀ : Phase → ℝ) (T : ℝ) (n : ℕ) :
    iterSeq c f₀ T (n + 1) = iterNext c f₀ T (iterSeq c f₀ T n) := rfl

/-- The pointwise limit of the iterates. -/
noncomputable def iterLim (c : ℝ) (f₀ : Phase → ℝ) (T : ℝ) : ℝ → Phase → ℝ :=
  fun t z => limUnder atTop fun n => iterSeq c f₀ T n t z

variable {c : ℝ} {f₀ : Phase → ℝ} {R₀ M₀ L₀ Rs Ls T : ℝ}

/-- **Conditional helper** (consumes `hF1`, the UPDATE-3 field-`C¹` shape, verbatim): the
iterates stay in the invariant set on `[0, T]`. -/
theorem iterSeq_invariant_of_fieldC1Lip
    (hF1 : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
      ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
      ∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x,
          HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ))
    (hd : IsDatum f₀ R₀ M₀ L₀) (hM₀0 : 0 ≤ M₀) (hL₀0 : 0 ≤ L₀) (hLs0 : 0 ≤ Ls)
    (hRs : R₀ ≤ Rs) (hLs : L₀ ≤ Ls) (hT : 0 ≤ T)
    (hTR : R₀ + T * (R₀ + iterFieldBound c M₀ Rs * T) ≤ Rs)
    (hTV : R₀ + iterFieldBound c M₀ Rs * T ≤ Rs)
    (hTL : L₀ * Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) ≤ Ls) (n : ℕ) :
    IsC1Bounded (iterSeq c f₀ T n) T Rs ∧ (∀ t ∈ Icc 0 T, ∀ z, |iterSeq c f₀ T n t z| ≤ M₀) ∧
      ∀ t ∈ Icc 0 T, ∀ z z', |iterSeq c f₀ T n t z - iterSeq c f₀ T n t z'| ≤ Ls * ‖z - z'‖ := by
  induction n with
  | zero =>
    refine ⟨⟨?_, fun t _ x v hne => ?_⟩, fun t _ z => hd.bound z, fun t _ z z' =>
      (hd.lip z z').trans (mul_le_mul_of_nonneg_right hLs (norm_nonneg _))⟩
    · exact (hd.contDiff.comp contDiff_snd).contDiffOn
    · have := hd.support x v hne
      exact ⟨this.1.trans hRs, this.2.trans hRs⟩
  | succ n ih =>
    obtain ⟨hu, huM, huL⟩ := ih
    obtain ⟨DE, hDE, hDEc⟩ := hu.fieldC1_of_fieldC1Lip hT hF1
    obtain ⟨h1, -, -, h4, h5⟩ := iterationStep_invariant_of_fieldC1 c hd.contDiff hM₀0 hL₀0 hLs0
      hd.support hd.bound hd.lip hT hTR hTV hTL hu huM huL hDE hDEc
    rw [iterSeq_succ,
      iterNext_eq (hu.isC1SpaceField_clampField_of_fieldC1 hT c hDE hDEc).isC1Field.lip]
    exact ⟨h1, h4, h5⟩

/-- Geometric decay of successive differences, if the contraction factor is `≤ 1/2`
(conditional through `hF1`, used for the invariant set). -/
theorem iterSeq_succ_le_of_fieldC1Lip
    (hF1 : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
      ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
      ∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x,
          HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ))
    (hd : IsDatum f₀ R₀ M₀ L₀) (hM₀0 : 0 ≤ M₀) (hL₀0 : 0 ≤ L₀) (hLs0 : 0 ≤ Ls)
    (hRs : R₀ ≤ Rs) (hLs : L₀ ≤ Ls) (hT : 0 ≤ T)
    (hTR : R₀ + T * (R₀ + iterFieldBound c M₀ Rs * T) ≤ Rs)
    (hTV : R₀ + iterFieldBound c M₀ Rs * T ≤ Rs)
    (hTL : L₀ * Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) ≤ Ls)
    (hθ : L₀ * (|c| * (cBallVol Rs * kernelConst (Rs + 1))) * T *
      Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) ≤ 1 / 2) (n : ℕ) :
    ∀ t ∈ Icc 0 T, ∀ z, |iterSeq c f₀ T n t z - iterSeq c f₀ T (n + 1) t z| ≤
      4 * M₀ / 2 / 2 ^ n := by
  have hinv := iterSeq_invariant_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL
  induction n with
  | zero =>
    intro t ht z
    have h1 := (hinv 0).2.1 t ht z
    have h2 := (hinv 1).2.1 t ht z
    calc _ ≤ |iterSeq c f₀ T 0 t z| + |iterSeq c f₀ T (0 + 1) t z| := abs_sub _ _
      _ ≤ M₀ + M₀ := add_le_add h1 h2
      _ = 4 * M₀ / 2 / 2 ^ 0 := by ring
  | succ n ih =>
    intro t ht z
    obtain ⟨hu₁, hu₁M, hu₁L⟩ := hinv n
    obtain ⟨hu₂, -, -⟩ := hinv (n + 1)
    have hη0 : 0 ≤ 4 * M₀ / 2 / 2 ^ n := by positivity
    have hc := iterationStep_contraction c hL₀0 hLs0 hd.lip hT hu₁ hu₂ hu₁M hu₁L hη0 ih t ht z
    have e₁ : iterSeq c f₀ T (n + 1) t z =
        f₀ ((hu₁.isLipSpaceField_clampField hT c).isLipField.flow t z 0) := by
      rw [iterSeq_succ, iterNext_eq (hu₁.isLipSpaceField_clampField hT c).isLipField]
    have e₂ : iterSeq c f₀ T (n + 1 + 1) t z =
        f₀ ((hu₂.isLipSpaceField_clampField hT c).isLipField.flow t z 0) := by
      rw [iterSeq_succ c f₀ T (n + 1), iterNext_eq (hu₂.isLipSpaceField_clampField hT c).isLipField]
    rw [e₁, e₂]
    refine hc.trans ?_
    set θ := L₀ * (|c| * (cBallVol Rs * kernelConst (Rs + 1))) * T *
      Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T)
    calc _ = θ * (4 * M₀ / 2 / 2 ^ n) := by simp only [θ]; ring
      _ ≤ 1 / 2 * (4 * M₀ / 2 / 2 ^ n) := mul_le_mul_of_nonneg_right hθ hη0
      _ = 4 * M₀ / 2 / 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- Convergence of the iterates on `[0, T]` with rate `4 M₀ / 2ⁿ` (conditional through `hF1`). -/
theorem iterSeq_tendsto_of_fieldC1Lip
    (hF1 : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
      ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
      ∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x,
          HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ))
    (hd : IsDatum f₀ R₀ M₀ L₀) (hM₀0 : 0 ≤ M₀) (hL₀0 : 0 ≤ L₀) (hLs0 : 0 ≤ Ls)
    (hRs : R₀ ≤ Rs) (hLs : L₀ ≤ Ls) (hT : 0 ≤ T)
    (hTR : R₀ + T * (R₀ + iterFieldBound c M₀ Rs * T) ≤ Rs)
    (hTV : R₀ + iterFieldBound c M₀ Rs * T ≤ Rs)
    (hTL : L₀ * Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) ≤ Ls)
    (hθ : L₀ * (|c| * (cBallVol Rs * kernelConst (Rs + 1))) * T *
      Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc 0 T)
    (z : Phase) :
    Tendsto (fun n => iterSeq c f₀ T n t z) atTop (𝓝 (iterLim c f₀ T t z)) ∧
      ∀ n, |iterSeq c f₀ T n t z - iterLim c f₀ T t z| ≤ 4 * M₀ / 2 ^ n := by
  have hs := iterSeq_succ_le_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ
  have hu₂ : ∀ n, dist (iterSeq c f₀ T n t z) (iterSeq c f₀ T (n + 1) t z) ≤
      4 * M₀ / 2 / 2 ^ n := fun n => by rw [Real.dist_eq]; exact hs n t ht z
  have htend := (cauchySeq_of_le_geometric_two hu₂).tendsto_limUnder
  refine ⟨htend, fun n => ?_⟩
  have := dist_le_of_le_geometric_two_of_tendsto hu₂ htend n
  rwa [Real.dist_eq] at this

/-- The limit keeps the support / sup / Lipschitz bounds (conditional through `hF1`). -/
theorem iterLim_isLipBounded_of_fieldC1Lip
    (hF1 : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
      ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
      ∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x,
          HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ))
    (hd : IsDatum f₀ R₀ M₀ L₀) (hM₀0 : 0 ≤ M₀) (hL₀0 : 0 ≤ L₀) (hLs0 : 0 ≤ Ls)
    (hRs : R₀ ≤ Rs) (hLs : L₀ ≤ Ls) (hT : 0 ≤ T)
    (hTR : R₀ + T * (R₀ + iterFieldBound c M₀ Rs * T) ≤ Rs)
    (hTV : R₀ + iterFieldBound c M₀ Rs * T ≤ Rs)
    (hTL : L₀ * Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) ≤ Ls)
    (hθ : L₀ * (|c| * (cBallVol Rs * kernelConst (Rs + 1))) * T *
      Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) ≤ 1 / 2) :
    IsLipBounded (iterLim c f₀ T) T Rs M₀ Ls := by
  have hinv := iterSeq_invariant_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL
  have hlim := fun {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) =>
    (iterSeq_tendsto_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ ht z).1
  refine ⟨fun t ht x v hne => ?_, fun t ht z => ?_, hLs0, fun t ht z z' => ?_⟩
  · by_contra hc
    have h0 : ∀ n, iterSeq c f₀ T n t (phase x v) = 0 := fun n => by
      by_contra h
      exact hc ((hinv n).1.support t ht x v h)
    apply hne
    refine tendsto_nhds_unique (hlim ht (phase x v)) ?_
    simp only [h0]
    exact tendsto_const_nhds
  · exact le_of_tendsto' (hlim ht z).abs fun n => (hinv n).2.1 t ht z
  · exact le_of_tendsto' ((hlim ht z).sub (hlim ht z')).abs fun n => (hinv n).2.2 t ht z z'

end TerminalFieldCoulomb.Glassey
