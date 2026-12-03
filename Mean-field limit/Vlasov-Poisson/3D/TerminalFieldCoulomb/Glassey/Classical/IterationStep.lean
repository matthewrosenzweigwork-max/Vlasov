import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.ClampBridge
import TerminalFieldCoulomb.Glassey.Classical.LinearVlasov

/-!
# One step of the iteration (4.35) and its short-time invariant set

supporting estimate `g_local_existence` (partial). Given an iterate `u` on `[0, T]` the next iterate is
the solution of the linear Vlasov equation with the field `c • (K * ρ_u)`:
`u'(t, z) = f₀((X, V)(0, t, z))` along the characteristics of `clampField c u T`.

`iterationStep_invariant_of_fieldC1`: if `u` has support in `‖x‖, ‖v‖ ≤ Rs`, `|u| ≤ M₀` and
`z`-Lipschitz constant `≤ Ls` on `[0, T]`, and `T` is so small that `R₀ + T (R₀ + ME T) ≤ Rs` and
`L₀ exp((1 + |c| LE) T) ≤ Ls` (constants below), then `u'` has the same three bounds and solves
the linear equation in the frozen form. Only the elementary kernel bounds of `Kernel.lean` are
used for the bounds. The `C¹` regularity of `u'` consumes the field-`C¹` fact for `u` (hypotheses
`hDE`, `hDEc`, exactly the forwarded shape), so the lemma is a conditional helper
(`_of_fieldC1`).

`exists_short_time`: such a `T > 0` exists whenever `0 ≤ R₀ < Rs`, `0 ≤ M₀`, `0 ≤ L₀`,
`2 L₀ ≤ Ls` and `0 ≤ Ls`.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric Function
open scoped NNReal

/-- Field sup bound constant for densities with support radius `Rs` and sup `M₀`. -/
noncomputable def iterFieldBound (c M₀ Rs : ℝ) : ℝ := |c| * (M₀ * cBallVol Rs) * kernelConst (Rs + 1)

/-- Field Lipschitz constant for densities with support radius `Rs` and Lipschitz constant `Ls`. -/
noncomputable def iterFieldLip (Ls Rs : ℝ) : ℝ := 2 * (Ls * cBallVol Rs) * kernelConst (Rs + 1)

theorem lipschitzWith_charField {E : ℝ → Space → Space} {s L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x x', ‖E s x - E s x'‖ ≤ L * ‖x - x'‖) :
    LipschitzWith (Real.toNNReal (1 + L)) (charField E s) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by linarith)]
  simp only [charField, phase_sub]
  have h1 := hL z.pos z'.pos
  rw [← pos_sub] at h1
  refine (norm_phase_le _ _).trans ?_
  have h2 := norm_vel_le (z - z')
  have h3 := norm_pos_le (z - z')
  rw [vel_sub] at h2
  nlinarith

variable {u : ℝ → Phase → ℝ} {T : ℝ}

theorem iterationStep_invariant_of_fieldC1 (c : ℝ) {f₀ : Phase → ℝ} (h0 : ContDiff ℝ 1 f₀)
    {R₀ M₀ L₀ Rs Ls : ℝ} (hM₀0 : 0 ≤ M₀) (hL₀0 : 0 ≤ L₀) (hLs0 : 0 ≤ Ls)
    (hsupp₀ : ∀ x v, f₀ (phase x v) ≠ 0 → ‖x‖ ≤ R₀ ∧ ‖v‖ ≤ R₀)
    (hM₀ : ∀ z, |f₀ z| ≤ M₀) (hL₀ : ∀ z z', |f₀ z - f₀ z'| ≤ L₀ * ‖z - z'‖)
    (hT : 0 ≤ T)
    (hTR : R₀ + T * (R₀ + iterFieldBound c M₀ Rs * T) ≤ Rs)
    (hTV : R₀ + iterFieldBound c M₀ Rs * T ≤ Rs)
    (hTL : L₀ * Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) ≤ Ls)
    (hu : IsC1Bounded u T Rs) (huM : ∀ t ∈ Icc 0 T, ∀ z, |u t z| ≤ M₀)
    (huL : ∀ t ∈ Icc 0 T, ∀ z z', |u t z - u t z'| ≤ Ls * ‖z - z'‖)
    {DE : ℝ → Space → Space →L[ℝ] Space}
    (hDE : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (coulombField u t) (DE t x) x)
    (hDEc : ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ)) :
    let hF := hu.isC1SpaceField_clampField_of_fieldC1 hT c hDE hDEc
    let u' : ℝ → Phase → ℝ := fun t z => f₀ (hF.isC1Field.lip.flow t z 0)
    IsC1Bounded u' T Rs ∧ u' 0 = f₀ ∧
      (∀ t ∈ Icc 0 T, ∀ x v, fderivWithin ℝ (fun p : ℝ × Phase => u' p.1 p.2) (Ici 0 ×ˢ univ)
        (t, phase x v) (1, phase v (c • coulombField u t x)) = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ z, |u' t z| ≤ M₀) ∧
      (∀ t ∈ Icc 0 T, ∀ z z', |u' t z - u' t z'| ≤ Ls * ‖z - z'‖) := by
  intro hF u'
  obtain ⟨hC, hinit, heq⟩ := hF.linearVlasov h0
  -- field bounds on `[0, T]`
  have hfield : ∀ t ∈ Icc 0 T, ∀ x, ‖c • coulombField u t x‖ ≤ iterFieldBound c M₀ Rs := by
    intro t ht x
    have := (field_bound (hu.continuous_density ht).aestronglyMeasurable (M := M₀ * cBallVol Rs)
      (R := Rs + 1) (hu.density_bound huM ht)
      (fun y hy => by linarith [hu.density_support ht hy]) x).2
    rw [norm_smul, Real.norm_eq_abs, iterFieldBound, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg c)
  have hLE0 : 0 ≤ iterFieldLip Ls Rs := by
    unfold iterFieldLip; have := cBallVol_nonneg Rs; have := kernelConst_nonneg (Rs + 1)
    positivity
  have hflip : ∀ s, ∀ x x', ‖clampField c u T s x - clampField c u T s x'‖ ≤
      |c| * iterFieldLip Ls Rs * ‖x - x'‖ := by
    intro s x x'
    have hs := clamp_mem hT s
    have := field_lipschitz (R := Rs + 1) (M := M₀ * cBallVol Rs) (Λ := Ls * cBallVol Rs)
      (hu.continuous_density hs).aestronglyMeasurable
      (hu.density_bound huM hs) (fun y hy => by linarith [hu.density_support hs hy])
      (mul_nonneg hLs0 (cBallVol_nonneg Rs)) (hu.density_lipschitz huL hs) x x'
    simp only [clampField, ← smul_sub, norm_smul, Real.norm_eq_abs]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    unfold coulombField at this ⊢
    calc _ ≤ _ := this
      _ = iterFieldLip Ls Rs * ‖x - x'‖ := by unfold iterFieldLip; ring
  have hKlip : ∀ s, LipschitzWith (Real.toNNReal (1 + |c| * iterFieldLip Ls Rs))
      (charField (clampField c u T) s) := fun s =>
    lipschitzWith_charField (mul_nonneg (abs_nonneg c) hLE0) (hflip s)
  -- support
  have hMb : 0 ≤ iterFieldBound c M₀ Rs := by
    unfold iterFieldBound; have := cBallVol_nonneg Rs; have := kernelConst_nonneg (Rs + 1)
    positivity
  have hsupp : ∀ t ∈ Icc 0 T, ∀ x v, u' t (phase x v) ≠ 0 → ‖x‖ ≤ Rs ∧ ‖v‖ ≤ Rs := by
    intro t ht x v hne
    obtain ⟨h1, h2⟩ := hF.linearVlasov_support hMb hsupp₀
      (fun s hs x => by rw [clampField_of_mem hs]; exact hfield s hs x) t ht x v hne
    have hR0 : 0 ≤ R₀ := (norm_nonneg _).trans
      (hsupp₀ (hF.isC1Field.lip.flow t (phase x v) 0).pos
        (hF.isC1Field.lip.flow t (phase x v) 0).vel hne).1
    have hB : iterFieldBound c M₀ Rs * t ≤ iterFieldBound c M₀ Rs * T :=
      mul_le_mul_of_nonneg_left ht.2 hMb
    have hB0 : 0 ≤ iterFieldBound c M₀ Rs * t := mul_nonneg hMb ht.1
    have hmono : t * (R₀ + iterFieldBound c M₀ Rs * t) ≤
        T * (R₀ + iterFieldBound c M₀ Rs * T) := by
      calc t * (R₀ + iterFieldBound c M₀ Rs * t) ≤ t * (R₀ + iterFieldBound c M₀ Rs * T) :=
            mul_le_mul_of_nonneg_left (by linarith) ht.1
        _ ≤ T * (R₀ + iterFieldBound c M₀ Rs * T) :=
            mul_le_mul_of_nonneg_right ht.2 (by nlinarith)
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨hC, hsupp⟩, hinit, fun t ht x v => ?_, fun t _ z => hM₀ _, fun t ht z z' => ?_⟩
  · have := heq t ht.1 x v
    rwa [clampField_of_mem ht] at this
  · have hd := hF.isC1Field.lip.dist_flow_le (t₀ := t) (t := 0) (fun s _ => hKlip s) z z'
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), zero_sub, abs_neg,
      abs_of_nonneg ht.1] at hd
    have hexp : Real.exp ((1 + |c| * iterFieldLip Ls Rs) * t) ≤
        Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    calc |u' t z - u' t z'| ≤ L₀ * ‖hF.isC1Field.lip.flow t z 0 - hF.isC1Field.lip.flow t z' 0‖ :=
          hL₀ _ _
      _ ≤ L₀ * (‖z - z'‖ * Real.exp ((1 + |c| * iterFieldLip Ls Rs) * t)) :=
          mul_le_mul_of_nonneg_left hd hL₀0
      _ ≤ L₀ * (‖z - z'‖ * Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T)) := by gcongr
      _ = L₀ * Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) * ‖z - z'‖ := by ring
      _ ≤ Ls * ‖z - z'‖ := mul_le_mul_of_nonneg_right hTL (norm_nonneg _)

/-- A uniform short time on which the step bounds hold. -/
theorem exists_short_time (c : ℝ) {R₀ M₀ L₀ Rs Ls : ℝ} (hR₀ : 0 ≤ R₀) (hRs : R₀ < Rs)
    (hM₀0 : 0 ≤ M₀) (hL₀0 : 0 ≤ L₀) (hL : 2 * L₀ ≤ Ls) (hLs0 : 0 ≤ Ls) :
    ∃ T₁ > 0, ∀ T ∈ Icc 0 T₁,
      R₀ + T * (R₀ + iterFieldBound c M₀ Rs * T) ≤ Rs ∧
      R₀ + iterFieldBound c M₀ Rs * T ≤ Rs ∧
      L₀ * Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) ≤ Ls := by
  set ME := iterFieldBound c M₀ Rs
  have hME : 0 ≤ ME := by
    unfold ME iterFieldBound; have := cBallVol_nonneg Rs; have := kernelConst_nonneg (Rs + 1)
    positivity
  set K := 1 + |c| * iterFieldLip Ls Rs
  have hK : 0 < K := by
    have : 0 ≤ iterFieldLip Ls Rs := by
      unfold iterFieldLip; have := cBallVol_nonneg Rs; have := kernelConst_nonneg (Rs + 1)
      positivity
    positivity
  set q := (Rs - R₀) / (R₀ + ME + 1)
  have hq0 : 0 < q := div_pos (by linarith) (by positivity)
  have hq : q * (R₀ + ME + 1) = Rs - R₀ := div_mul_cancel₀ _ (by positivity)
  refine ⟨min 1 (min q (Real.log 2 / K)), by positivity, fun T hT => ?_⟩
  have hT1 : T ≤ 1 := hT.2.trans (min_le_left _ _)
  have hTq : T ≤ q := hT.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTK : T ≤ Real.log 2 / K := hT.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT0 := hT.1
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ME * T ≤ ME := by nlinarith
    have h2 : T * (R₀ + ME * T) ≤ T * (R₀ + ME + 1) := by nlinarith
    have h3 : T * (R₀ + ME + 1) ≤ q * (R₀ + ME + 1) :=
      mul_le_mul_of_nonneg_right hTq (by positivity)
    linarith
  · have h3 : T * (R₀ + ME + 1) ≤ q * (R₀ + ME + 1) :=
      mul_le_mul_of_nonneg_right hTq (by positivity)
    nlinarith
  · have hKT : K * T ≤ Real.log 2 := by rwa [le_div_iff₀ hK, mul_comm] at hTK
    have : Real.exp (K * T) ≤ 2 := by
      calc Real.exp (K * T) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hKT
        _ = 2 := Real.exp_log (by norm_num)
    nlinarith

/-- Explicit Lipschitz constant of the characteristic field of an iterate. -/
theorem lipschitzWith_charField_clampField (c : ℝ) {M₀ Rs Ls : ℝ} (hLs0 : 0 ≤ Ls) (hT : 0 ≤ T)
    (hu : IsC1Bounded u T Rs) (huM : ∀ t ∈ Icc 0 T, ∀ z, |u t z| ≤ M₀)
    (huL : ∀ t ∈ Icc 0 T, ∀ z z', |u t z - u t z'| ≤ Ls * ‖z - z'‖) (s : ℝ) :
    LipschitzWith (Real.toNNReal (1 + |c| * iterFieldLip Ls Rs))
      (charField (clampField c u T) s) := by
  have hLE0 : 0 ≤ iterFieldLip Ls Rs := by
    unfold iterFieldLip; have := cBallVol_nonneg Rs; have := kernelConst_nonneg (Rs + 1)
    positivity
  refine lipschitzWith_charField (mul_nonneg (abs_nonneg c) hLE0) fun x x' => ?_
  have hs := clamp_mem hT s
  have := field_lipschitz (R := Rs + 1) (M := M₀ * cBallVol Rs) (Λ := Ls * cBallVol Rs)
    (hu.continuous_density hs).aestronglyMeasurable
    (hu.density_bound huM hs) (fun y hy => by linarith [hu.density_support hs hy])
    (mul_nonneg hLs0 (cBallVol_nonneg Rs)) (hu.density_lipschitz huL hs) x x'
  simp only [clampField, ← smul_sub, norm_smul, Real.norm_eq_abs]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  unfold coulombField at this ⊢
  calc _ ≤ _ := this
    _ = iterFieldLip Ls Rs * ‖x - x'‖ := by unfold iterFieldLip; ring

/-- **Contraction estimate for the iteration** (no field-`C¹` input needed): the next iterates of
two inputs differ by at most `L₀ |c| C₁ η T exp(K T)` if the inputs differ by at most `η`. -/
theorem iterationStep_contraction (c : ℝ) {f₀ : Phase → ℝ} {L₀ M₀ Rs Ls : ℝ}
    (hL₀0 : 0 ≤ L₀) (hLs0 : 0 ≤ Ls) (hL₀ : ∀ z z', |f₀ z - f₀ z'| ≤ L₀ * ‖z - z'‖)
    (hT : 0 ≤ T) {u₁ u₂ : ℝ → Phase → ℝ} (hu₁ : IsC1Bounded u₁ T Rs) (hu₂ : IsC1Bounded u₂ T Rs)
    (hu₁M : ∀ t ∈ Icc 0 T, ∀ z, |u₁ t z| ≤ M₀)
    (hu₁L : ∀ t ∈ Icc 0 T, ∀ z z', |u₁ t z - u₁ t z'| ≤ Ls * ‖z - z'‖)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : ∀ t ∈ Icc 0 T, ∀ z, |u₁ t z - u₂ t z| ≤ η) :
    ∀ t ∈ Icc 0 T, ∀ z,
      |f₀ ((hu₁.isLipSpaceField_clampField hT c).isLipField.flow t z 0) -
        f₀ ((hu₂.isLipSpaceField_clampField hT c).isLipField.flow t z 0)| ≤
      L₀ * (|c| * (cBallVol Rs * kernelConst (Rs + 1)) * η) * T *
        Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) := by
  intro t ht z
  set b₁ := (hu₁.isLipSpaceField_clampField hT c).isLipField
  set b₂ := (hu₂.isLipSpaceField_clampField hT c).isLipField
  set C₁ := cBallVol Rs * kernelConst (Rs + 1) with hC₁
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (cBallVol_nonneg Rs) (kernelConst_nonneg _)
  set K := 1 + |c| * iterFieldLip Ls Rs with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ iterFieldLip Ls Rs := by
      unfold iterFieldLip; have := cBallVol_nonneg Rs; have := kernelConst_nonneg (Rs + 1)
      positivity
    positivity
  have hKlip := lipschitzWith_charField_clampField c hLs0 hT hu₁ hu₁M hu₁L
  have ht0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have htt : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
  have hgr := norm_le_gronwallBound_Icc (γ := fun s => b₁.flow t z s - b₂.flow t z s)
    (γ' := fun s => charField (clampField c u₁ T) s (b₁.flow t z s) -
      charField (clampField c u₂ T) s (b₂.flow t z s))
    (δ := 0) (K := K) (ε := |c| * C₁ * η) htt
    (fun s _ => ((b₁.hasDerivAt_flow t z s).sub (b₂.hasDerivAt_flow t z s)).hasDerivWithinAt)
    (by simp)
    (fun s hs => by
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have e : charField (clampField c u₁ T) s (b₁.flow t z s) -
            charField (clampField c u₂ T) s (b₂.flow t z s) =
          (charField (clampField c u₁ T) s (b₁.flow t z s) -
            charField (clampField c u₁ T) s (b₂.flow t z s)) +
          (charField (clampField c u₁ T) s (b₂.flow t z s) -
            charField (clampField c u₂ T) s (b₂.flow t z s)) := by abel
      rw [e]
      have h1 : ‖charField (clampField c u₁ T) s (b₁.flow t z s) -
          charField (clampField c u₁ T) s (b₂.flow t z s)‖ ≤
            K * ‖b₁.flow t z s - b₂.flow t z s‖ := by
        have := (hKlip s).dist_le_mul (b₁.flow t z s) (b₂.flow t z s)
        rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by linarith)] at this
      have h2 : ‖charField (clampField c u₁ T) s (b₂.flow t z s) -
          charField (clampField c u₂ T) s (b₂.flow t z s)‖ ≤ |c| * C₁ * η := by
        simp only [charField, phase_sub, sub_self, clampField_of_mem hs']
        have hz : ‖phase 0 (c • coulombField u₁ s (b₂.flow t z s).pos -
            c • coulombField u₂ s (b₂.flow t z s).pos)‖ =
            ‖c • coulombField u₁ s (b₂.flow t z s).pos -
              c • coulombField u₂ s (b₂.flow t z s).pos‖ :=
          WithLp.norm_toLp_snd (p := 2) (α := Space) (y := _)
        rw [hz, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
        have := field_diff_le hu₁ hu₂ hs' hs' (hη s hs') (b₂.flow t z s).pos
        calc _ ≤ η * cBallVol Rs * kernelConst (Rs + 1) := this
          _ = C₁ * η := by rw [hC₁]; ring
      exact (norm_add_le _ _).trans (add_le_add h1 h2)) 0 ht0
  have hb := gronwallBound_le_mul_exp (δ := 0) (x := |0 - t|)
    (mul_nonneg (mul_nonneg (abs_nonneg c) hC₁0) hη0) hK0
  rw [zero_sub, abs_neg, abs_of_nonneg ht.1, zero_add] at hb
  rw [zero_sub, abs_neg, abs_of_nonneg ht.1] at hgr
  have hw := hgr.trans hb
  have hexp : Real.exp (K * t) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK0)
  have hcη : 0 ≤ |c| * C₁ * η := mul_nonneg (mul_nonneg (abs_nonneg c) hC₁0) hη0
  calc _ ≤ L₀ * ‖b₁.flow t z 0 - b₂.flow t z 0‖ := hL₀ _ _
    _ ≤ L₀ * (|c| * C₁ * η * t * Real.exp (K * t)) := mul_le_mul_of_nonneg_left hw hL₀0
    _ ≤ L₀ * (|c| * C₁ * η * T * Real.exp (K * T)) := by
        gcongr
        exact ht.2
    _ = _ := by ring

end TerminalFieldCoulomb.Glassey
