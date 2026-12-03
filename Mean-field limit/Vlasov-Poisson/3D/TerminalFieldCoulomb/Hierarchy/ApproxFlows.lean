import Mathlib
import TerminalFieldCoulomb.Hierarchy.ApproxField

/-!
# Convergence of the prescribed flows and their first variations as `j → ∞` (supporting estimate
`approx_convergence`, third clause; manuscript the corresponding source passage)

Source (the corresponding source passage). "The prescribed flows and their first variations converge as well, since
`E_j, D_xE_j` converge uniformly and `D_xE` is uniformly continuous."

Formal content (pathwise, for a fixed continuous noise path `w`; the prescribed process is
`presFlow E w s z t`, and its first variation is the derivative in the initial point
`fderiv ℝ (fun z => presFlow E w s z t) z`, cf. `pres_first_variation`).
* `norm_presFlow_sub_le`: Grönwall, `|Ψ'_{s,t}(z) − Ψ_{s,t}(z)| ≤ η T e^{K T}` for
  `0 ≤ s ≤ t ≤ T` if `|E' − E| ≤ η` on `[0, T] × ℝ³` and `K` is a Lipschitz constant of the
  characteristic field of `E` on `[−T, T]`.
* `norm_fderiv_presFlow_sub_le`: the first variations differ by at most
  `θ e^{(1+B)T} T e^{(1+B)T}` if `|D_xE'(r, Y'_r) − D_xE(r, Y_r)| ≤ θ` along the two paths and
  `|D_xE|, |D_xE'| ≤ B` (Grönwall for the variational equations).
* `approx_flows_tendsto`: for `C¹` fields `E_j → E`, `D_xE_j → D_xE` uniformly on `[0, T] × ℝ³`,
  with `|D_xE_j|, |D_xE| ≤ B` and `D_xE` uniformly continuous in space uniformly on `[0, T]`, the
  flows and the first variations converge uniformly on `{(s, z, t) : 0 ≤ s ≤ t ≤ T}` (uniformly in
  the initial point `z ∈ ℝ⁶` and both times).
* `approx_prescribed_flows`: the instance `E = clampField 1 f T` (the VP field),
  `E_j = spaceMollify (ρ j) E` for any mollifier sequence.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric
open scoped NNReal
open TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Glassey

variable {E E' : ℝ → Space → Space} {DE DE' : ℝ → Space → Space →L[ℝ] Space} {w : ℝ → Space}

theorem shiftField_sub_field (s r : ℝ) (u : Phase) :
    shiftField E' w s r u - shiftField E w s r u = phase 0 (E' r u.pos - E r u.pos) := by
  simp only [shiftField, phase_sub, sub_self]

theorem shiftField_sub_point (s r : ℝ) (u v : Phase) :
    shiftField E w s r u - shiftField E w s r v = charField E r u - charField E r v := by
  rw [shiftField_eq, shiftField_eq, add_sub_add_right_eq_sub]

theorem presFlow_sub_presFlow (hE : IsLipSpaceField E) (hE' : IsLipSpaceField E')
    (hw : Continuous w) (s : ℝ) (z : Phase) (t : ℝ) :
    presFlow E' w s z t - presFlow E w s z t =
      (isLipField_shiftField hE' hw s).flow s z t - (isLipField_shiftField hE hw s).flow s z t := by
  rw [presFlow_eq hE' hw, presFlow_eq hE hw, add_sub_add_right_eq_sub]

/-- **Grönwall for the prescribed flows.** -/
theorem norm_presFlow_sub_le (hE : IsLipSpaceField E) (hE' : IsLipSpaceField E')
    (hw : Continuous w) {T : ℝ} {K : ℝ≥0} (hK : ∀ r ∈ Icc (-T) T, LipschitzWith K (charField E r))
    {η : ℝ} (hη : 0 ≤ η) (hclose : ∀ r ∈ Icc 0 T, ∀ x, ‖E' r x - E r x‖ ≤ η) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (z : Phase) :
    ‖presFlow E' w s z t - presFlow E w s z t‖ ≤ η * T * Real.exp (K * T) := by
  set ζ' := (isLipField_shiftField hE' hw s).flow s z
  set ζ := (isLipField_shiftField hE hw s).flow s z
  have hd : ∀ r ∈ Icc s t, HasDerivWithinAt (fun r => ζ' r - ζ r)
      (shiftField E' w s r (ζ' r) - shiftField E w s r (ζ r)) (Icc s t) r := fun r _ =>
    (((isLipField_shiftField hE' hw s).hasDerivAt_flow s z r).sub
      ((isLipField_shiftField hE hw s).hasDerivAt_flow s z r)).hasDerivWithinAt
  have hb : ∀ r ∈ Icc s t, ‖shiftField E' w s r (ζ' r) - shiftField E w s r (ζ r)‖ ≤
      K * ‖ζ' r - ζ r‖ + η := by
    intro r hr
    have hr0 : r ∈ Icc 0 T := ⟨hs.trans hr.1, hr.2.trans htT⟩
    have e : shiftField E' w s r (ζ' r) - shiftField E w s r (ζ r) =
        (shiftField E' w s r (ζ' r) - shiftField E w s r (ζ' r)) +
          (shiftField E w s r (ζ' r) - shiftField E w s r (ζ r)) := by abel
    rw [e, shiftField_sub_field, shiftField_sub_point]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖phase 0 (E' r (ζ' r).pos - E r (ζ' r).pos)‖ ≤ η :=
      (norm_phase_le _ _).trans (by rw [norm_zero, zero_add]; exact hclose r hr0 _)
    have h2 : ‖charField E r (ζ' r) - charField E r (ζ r)‖ ≤ K * ‖ζ' r - ζ r‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (hK r ⟨by linarith [hr0.1, hr0.2], hr0.2⟩).dist_le_mul _ _
    linarith
  have h0 : ‖ζ' s - ζ s‖ ≤ 0 := by simp [ζ', ζ]
  have hg := norm_le_gronwallBound_Icc (left_mem_Icc.2 hst) hd h0 hb t (right_mem_Icc.2 hst)
  rw [presFlow_sub_presFlow hE hE' hw]
  refine hg.trans ((gronwallBound_le_mul_exp hη K.2).trans ?_)
  have hts : |t - s| ≤ T := by rw [abs_of_nonneg (by linarith)]; linarith
  have hT0 : 0 ≤ T := hs.trans (hst.trans htT)
  rw [zero_add]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hts hη)
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts K.2)) (Real.exp_pos _).le (by positivity)

/-- `‖charDeriv D' r z' − charDeriv D r z‖ ≤ ‖D' r z'.pos − D r z.pos‖`. -/
theorem norm_charDeriv_sub_le (r : ℝ) (z z' : Phase) :
    ‖charDeriv DE' r z' - charDeriv DE r z‖ ≤ ‖DE' r z'.pos - DE r z.pos‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  rw [sub_apply, charDeriv_apply, charDeriv_apply, phase_sub, sub_self]
  refine (norm_phase_le _ _).trans ?_
  rw [norm_zero, zero_add, ← sub_apply]
  exact ((DE' r z'.pos - DE r z.pos).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_pos_le u) (norm_nonneg _))

/-- The first variation is the Jacobian of the shifted flow. -/
theorem fderiv_presFlow_eq (hE : IsC1SpaceField E DE) (hw : Continuous w) (s : ℝ) (z : Phase)
    (t : ℝ) :
    fderiv ℝ (fun z => presFlow E w s z t) z = (isC1Field_shiftField hE hw s).jac s z t := by
  have e : (fun z => presFlow E w s z t) =
      fun z => (isC1Field_shiftField hE hw s).lip.flow s z t + phase 0 (w t - w s) :=
    funext fun z => presFlow_eq hE.toIsLipSpaceField hw s z t
  rw [e]
  exact (((isC1Field_shiftField hE hw s).hasFDerivAt_flow s z t).add_const _).fderiv

theorem norm_jac_le (hE : IsC1SpaceField E DE) (hw : Continuous w) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) {s t : ℝ} (hst : s ≤ t) (z : Phase) :
    ∀ r ∈ Icc s t, ‖(isC1Field_shiftField hE hw s).jac s z r‖ ≤ Real.exp ((1 + B) * (r - s)) := by
  set hC := isC1Field_shiftField hE hw s
  intro r hr
  have := norm_le_gronwallBound_Icc (γ := hC.jac s z)
    (γ' := fun r => (charDeriv DE r (hC.lip.flow s z r)).comp (hC.jac s z r)) (δ := 1)
    (K := 1 + B) (ε := 0) (⟨le_rfl, hst⟩ : s ∈ Icc s t)
    (fun r _ => (hC.hasDerivAt_jac s z r).hasDerivWithinAt)
    (by rw [hC.jac_self s z]; exact ContinuousLinearMap.norm_id_le)
    (fun r _ => by
      rw [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_charDeriv_le hB hDE _ _) (norm_nonneg _)))
    r hr
  rwa [gronwallBound_ε0, one_mul, abs_of_nonneg (by linarith [hr.1])] at this

/-- **Grönwall for the first variations.** -/
theorem norm_fderiv_presFlow_sub_le (hE : IsC1SpaceField E DE) (hE' : IsC1SpaceField E' DE')
    (hw : Continuous w) {B : ℝ} (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B)
    (hDE' : ∀ r x, ‖DE' r x‖ ≤ B) {T θ : ℝ} (hθ : 0 ≤ θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) (z : Phase)
    (hclose : ∀ r ∈ Icc s t,
      ‖DE' r (presFlow E' w s z r).pos - DE r (presFlow E w s z r).pos‖ ≤ θ) :
    ‖fderiv ℝ (fun z => presFlow E' w s z t) z - fderiv ℝ (fun z => presFlow E w s z t) z‖ ≤
      θ * Real.exp ((1 + B) * T) * T * Real.exp ((1 + B) * T) := by
  set hC := isC1Field_shiftField hE hw s
  set hC' := isC1Field_shiftField hE' hw s
  rw [fderiv_presFlow_eq hE hw, fderiv_presFlow_eq hE' hw]
  set J := hC.jac s z
  set J' := hC'.jac s z
  set A : ℝ → Phase →L[ℝ] Phase := fun r => charDeriv DE r (hC.lip.flow s z r)
  set A' : ℝ → Phase →L[ℝ] Phase := fun r => charDeriv DE' r (hC'.lip.flow s z r)
  have hpos : ∀ r, (presFlow E w s z r).pos = (hC.lip.flow s z r).pos := fun r => by
    rw [presFlow_eq hE.toIsLipSpaceField hw]; exact add_zero _
  have hpos' : ∀ r, (presFlow E' w s z r).pos = (hC'.lip.flow s z r).pos := fun r => by
    rw [presFlow_eq hE'.toIsLipSpaceField hw]; exact add_zero _
  have hJb := norm_jac_le hE hw hB hDE hst z
  have hexp : 0 ≤ Real.exp ((1 + B) * T) := (Real.exp_pos _).le
  have hd : ∀ r ∈ Icc s t, HasDerivWithinAt (fun r => J' r - J r)
      ((A' r).comp (J' r) - (A r).comp (J r)) (Icc s t) r := fun r _ =>
    ((hC'.hasDerivAt_jac s z r).sub (hC.hasDerivAt_jac s z r)).hasDerivWithinAt
  have hb : ∀ r ∈ Icc s t, ‖(A' r).comp (J' r) - (A r).comp (J r)‖ ≤
      (1 + B) * ‖J' r - J r‖ + θ * Real.exp ((1 + B) * T) := by
    intro r hr
    have e : (A' r).comp (J' r) - (A r).comp (J r) =
        (A' r).comp (J' r - J r) + (A' r - A r).comp (J r) := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_charDeriv_le hB hDE' _ _) (norm_nonneg _))
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 : ‖A' r - A r‖ ≤ θ := by
        refine (norm_charDeriv_sub_le r _ _).trans ?_
        rw [← hpos, ← hpos']; exact hclose r hr
      have h2 : ‖J r‖ ≤ Real.exp ((1 + B) * T) :=
        (hJb r hr).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.2, hs])
          (by linarith)))
      exact mul_le_mul h1 h2 (norm_nonneg _) hθ
  have h0 : ‖J' s - J s‖ ≤ 0 := by simp [J', J]
  have hg := norm_le_gronwallBound_Icc (left_mem_Icc.2 hst) hd h0 hb t (right_mem_Icc.2 hst)
  refine hg.trans ((gronwallBound_le_mul_exp (by positivity) (by linarith)).trans ?_)
  have hts : |t - s| ≤ T := by rw [abs_of_nonneg (by linarith)]; linarith
  have hT0 : 0 ≤ T := hs.trans (hst.trans htT)
  rw [zero_add]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hts (by positivity))
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts (by linarith))) (Real.exp_pos _).le
    (by positivity)

/-- The time-ordered domain `0 ≤ s ≤ t ≤ T` (triples `(s, z, t)`). -/
def presDomain (T : ℝ) : Set (ℝ × Phase × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ q.2.2 ∧ q.2.2 ≤ T}

/-- **Uniform convergence of the prescribed flows and first variations** (the corresponding source passage). -/
theorem approx_flows_tendsto (hE : IsC1SpaceField E DE) {Ej : ℕ → ℝ → Space → Space}
    {DEj : ℕ → ℝ → Space → Space →L[ℝ] Space} (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j))
    (hw : Continuous w) {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B)
    (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 T ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε) :
    TendstoUniformlyOn (fun j (q : ℝ × Phase × ℝ) => presFlow (Ej j) w q.1 q.2.1 q.2.2)
        (fun q => presFlow E w q.1 q.2.1 q.2.2) atTop (presDomain T) ∧
      TendstoUniformlyOn
        (fun j (q : ℝ × Phase × ℝ) => fderiv ℝ (fun z => presFlow (Ej j) w q.1 z q.2.2) q.2.1)
        (fun q => fderiv ℝ (fun z => presFlow E w q.1 z q.2.2) q.2.1) atTop (presDomain T) := by
  obtain ⟨K, hK⟩ := hE.isLipField.lipschitz T
  set Q : ℝ := T * Real.exp (K * T) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hconvE hconvD
  -- eventually `|E_j − E| ≤ η` on `[0, T] × ℝ³` gives `|Ψ_j − Ψ| ≤ η Q`
  have hflow : ∀ η > 0, ∀ᶠ j in atTop, ∀ q ∈ presDomain T,
      ‖presFlow (Ej j) w q.1 q.2.1 q.2.2 - presFlow E w q.1 q.2.1 q.2.2‖ ≤ η * Q := by
    intro η hη
    filter_upwards [hconvE η hη] with j hj q hq
    have := norm_presFlow_sub_le hE.toIsLipSpaceField (hEj j).toIsLipSpaceField hw hK hη.le
      (fun r hr x => by
        have := (hj (r, x) ⟨hr, trivial⟩).le
        rwa [dist_eq_norm'] at this) hq.1 hq.2.1 hq.2.2 q.2.1
    rw [hQ, ← mul_assoc]; exact this
  -- the flow bound holds at every intermediate time
  have hflow' : ∀ η > 0, ∀ᶠ j in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z,
      ‖presFlow (Ej j) w s z t - presFlow E w s z t‖ ≤ η * Q := by
    intro η hη
    filter_upwards [hflow η hη] with j hj s t hs hst htT z
    exact hj (s, z, t) ⟨hs, hst, htT⟩
  refine ⟨?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hflow (ε / (2 * (Q + 1))) (by positivity)] with j hj q hq
    rw [dist_eq_norm']
    calc _ ≤ ε / (2 * (Q + 1)) * Q := hj q hq
      _ ≤ ε / (2 * (Q + 1)) * (Q + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set P : ℝ := Real.exp ((1 + B) * T) * T * Real.exp ((1 + B) * T) with hP
    have hP0 : 0 ≤ P := by positivity
    set θ : ℝ := ε / (2 * (P + 1)) with hθ
    have hθ0 : 0 < θ := by positivity
    obtain ⟨δ, hδ, hu⟩ := huc (θ / 2) (by positivity)
    filter_upwards [hconvD (θ / 2) (by positivity), hflow' (δ / (2 * (Q + 1))) (by positivity)]
      with j hjD hjF q hq
    have hclose : ∀ r ∈ Icc q.1 q.2.2, ‖DEj j r (presFlow (Ej j) w q.1 q.2.1 r).pos -
        DE r (presFlow E w q.1 q.2.1 r).pos‖ ≤ θ := by
      intro r hr
      have hr0 : r ∈ Icc 0 T := ⟨hq.1.trans hr.1, hr.2.trans hq.2.2⟩
      set p' := (presFlow (Ej j) w q.1 q.2.1 r).pos
      set p := (presFlow E w q.1 q.2.1 r).pos
      have hpp : dist p' p < δ := by
        rw [dist_eq_norm, ← pos_sub]
        refine (norm_pos_le _).trans_lt ((hjF q.1 r hq.1 hr.1 hr0.2 q.2.1).trans_lt ?_)
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      have h1 : ‖DEj j r p' - DE r p'‖ < θ / 2 := by
        have := hjD (r, p') ⟨hr0, trivial⟩
        rwa [dist_eq_norm'] at this
      have h2 := hu r hr0 p' p hpp
      calc _ = ‖(DEj j r p' - DE r p') + (DE r p' - DE r p)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ θ := by linarith
    have h := norm_fderiv_presFlow_sub_le hE (hEj j) hw hB hDE (hDEj j) hθ0.le hq.1 hq.2.1 hq.2.2
      q.2.1 hclose
    rw [dist_eq_norm']
    calc _ ≤ θ * Real.exp ((1 + B) * T) * T * Real.exp ((1 + B) * T) := h
      _ = θ * P := by rw [hP]; ring
      _ ≤ θ * (P + 1) := by gcongr; linarith
      _ = ε / 2 := by rw [hθ]; field_simp
      _ < ε := half_lt_self hε

/-- **Clause 3 of `approx_convergence`, instance** (the corresponding source passage): for the VP field `E = clampField 1 f T`
and its mollifications `E_j = spaceMollify (ρ j) E`, for every continuous noise path `w`, the
prescribed flows and their first variations converge uniformly on `0 ≤ s ≤ t ≤ T`, `z ∈ ℝ⁶`. -/
theorem approx_prescribed_flows {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {ρ : ℕ → Space → ℝ} (hρ : IsMollifierSeq ρ) (hw : Continuous w) :
    TendstoUniformlyOn
        (fun j (q : ℝ × Phase × ℝ) => presFlow (spaceMollify (ρ j) (clampField 1 f T)) w q.1 q.2.1 q.2.2)
        (fun q => presFlow (clampField 1 f T) w q.1 q.2.1 q.2.2) atTop (presDomain T) ∧
      TendstoUniformlyOn
        (fun j (q : ℝ × Phase × ℝ) =>
          fderiv ℝ (fun z => presFlow (spaceMollify (ρ j) (clampField 1 f T)) w q.1 z q.2.2) q.2.1)
        (fun q => fderiv ℝ (fun z => presFlow (clampField 1 f T) w q.1 z q.2.2) q.2.1) atTop
        (presDomain T) := by
  obtain ⟨DE, M, B, -, hB0, hDE, -, hDEb, -, huc, hmol⟩ := approx_field_convergence hT hf hfs
  obtain ⟨hj, hconvE, hconvD⟩ := hmol ρ hρ
  exact approx_flows_tendsto hDE (fun j => (hj j).1) hw hT hB0 hDEb (fun j => (hj j).2.2)
    hconvE.tendstoUniformlyOn hconvD.tendstoUniformlyOn
    (fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := huc ε hε
      exact ⟨δ, hδ, fun r _ => h r⟩)

end TerminalFieldCoulomb.Hierarchy
