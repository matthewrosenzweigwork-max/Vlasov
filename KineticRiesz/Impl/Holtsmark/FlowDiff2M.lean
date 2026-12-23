module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.Volterra
public import KineticRiesz.Impl.Holtsmark.VolterraCar
public import KineticRiesz.Impl.Holtsmark.FlowGronwall
public import KineticRiesz.Impl.Holtsmark.FlowDiffM
public import KineticRiesz.Impl.Holtsmark.LinearVolterra
public import KineticRiesz.Impl.Holtsmark.ReferencePathGeneric

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowDiff2M.lean, source sha256 447d142022c631ddf96553cf0dbaec4343e754e808bef4caa7ea8d3de139d0d9.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: C² dependence of ODE flows on the initial point

Second-order version of `FlowDiffM.lean`: the derivative `D` of the field is itself differentiable
in the state with derivative `D2` (jointly measurable, continuous in the state, bounded by `L2`).
The second variation `Ψ z t` solves a linear Volterra equation in `B →L (B →L B)`.
All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric
open scoped Interval

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B]

/-- Second spatial derivative data: `D2 s y` is the derivative of `D s` at `y`; jointly measurable
in `(s, y)`, continuous in `y`, bounded by `L2`. -/
structure IsC2DerivM (D : ℝ → B → B →L[ℝ] B) (D2 : ℝ → B → B →L[ℝ] (B →L[ℝ] B)) (L2 : ℝ) :
    Prop where
  hasDeriv : ∀ s y, HasFDerivAt (D s) (D2 s y) y
  meas : Measurable (fun p : ℝ × B => D2 p.1 p.2)
  cont_y : ∀ s, Continuous (D2 s)
  bound : ∀ s y, ‖D2 s y‖ ≤ L2

variable {H : ℝ → B → B} {D : ℝ → B → B →L[ℝ] B} {L : ℝ}
  {D2 : ℝ → B → B →L[ℝ] (B →L[ℝ] B)} {L2 : ℝ}

lemma IsC2DerivM.L2_nonneg (h2 : IsC2DerivM D D2 L2) : 0 ≤ L2 :=
  le_trans (norm_nonneg (D2 0 0)) (h2.bound 0 0)

lemma IsC2DerivM.lipschitz (h2 : IsC2DerivM D D2 L2) (s : ℝ) (y y' : B) :
    ‖D s y - D s y'‖ ≤ L2 * ‖y - y'‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := D s) (f' := D2 s)
    (s := univ) (C := L2) (fun x _ => (h2.hasDeriv s x).hasFDerivWithinAt)
    (fun x _ => h2.bound s x) convex_univ (mem_univ y') (mem_univ y)

lemma IsC2DerivM.meas_path (h2 : IsC2DerivM D D2 L2) {y : ℝ → B} (hy : Continuous y) :
    Measurable (fun s => D2 s (y s)) :=
  h2.meas.comp (measurable_id.prodMk hy.measurable)

lemma IsC2DerivM.norm_D2_sub_le (h2 : IsC2DerivM D D2 L2) (s : ℝ) (y y' : B) :
    ‖D2 s y - D2 s y'‖ ≤ L2 + L2 :=
  (norm_sub_le (D2 s y) (D2 s y')).trans (add_le_add (h2.bound s y) (h2.bound s y'))

lemma norm_D2_sub_nonneg (s : ℝ) (y y' : B) : 0 ≤ ‖D2 s y - D2 s y'‖ :=
  norm_nonneg (D2 s y - D2 s y')

/-- Dominated-convergence remainder: for `G s` differentiable with bounded derivative `G'`,
`h⁻¹ ∫₀ᵀ ‖G(u(z+h)) - G(u z) - G'(u z)(u(z+h) - u z)‖ → 0`, provided `u` depends Lipschitz-ly
on the initial point. -/
lemma dominated_remainder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ → B → F} {G' : ℝ → B → B →L[ℝ] F} {K c T : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hd : ∀ s y, HasFDerivAt (G s) (G' s y) y) (hb : ∀ s y, ‖G' s y‖ ≤ K)
    {u : B → ℝ → B} (z : B)
    (hlz : ∀ h : B, ∀ s ∈ Icc (0 : ℝ) T, ‖u (z + h) s - u z s‖ ≤ c * ‖h‖)
    (hmeas : ∀ h : B, Measurable
      (fun s => ‖G s (u (z + h) s) - G s (u z s) - G' s (u z s) (u (z + h) s - u z s)‖)) :
    Tendsto (fun h : B => ‖h‖⁻¹ *
      ∫ s in (0 : ℝ)..T, ‖G s (u (z + h) s) - G s (u z s) - G' s (u z s) (u (z + h) s - u z s)‖)
      (𝓝[≠] 0) (𝓝 0) := by
  set ρ : B → ℝ → F := fun h s =>
    G s (u (z + h) s) - G s (u z s) - G' s (u z s) (u (z + h) s - u z s) with hρdef
  have hmvt : ∀ s (y y' : B), ‖G s y - G s y'‖ ≤ K * ‖y - y'‖ := fun s y y' =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := G s) (f' := G' s)
      (s := univ) (C := K) (fun x _ => (hd s x).hasFDerivWithinAt)
      (fun x _ => hb s x) convex_univ (mem_univ y') (mem_univ y)
  have step2 : Tendsto (fun h : B => ∫ s in (0 : ℝ)..T, ‖h‖⁻¹ * ‖ρ h s‖) (𝓝[≠] 0) (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (a := 0) (b := T) (μ := volume) (l := 𝓝[≠] (0 : B))
      (F := fun h s => ‖h‖⁻¹ * ‖ρ h s‖) (f := fun _ => (0 : ℝ)) (fun _ => 2 * K * c)
      (Eventually.of_forall fun h => ((hmeas h).const_mul _).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with h hh
        refine Eventually.of_forall fun s hs => ?_
        rw [uIoc_of_le hT] at hs
        have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
        have hhpos : 0 < ‖h‖ := norm_pos_iff.2 hh
        have hk := hlz h s hs'
        have h1 : ‖G s (u (z + h) s) - G s (u z s)‖ ≤ K * (c * ‖h‖) :=
          (hmvt _ _ _).trans (mul_le_mul_of_nonneg_left hk hK)
        have h2 : ‖G' s (u z s) (u (z + h) s - u z s)‖ ≤ K * (c * ‖h‖) :=
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hb _ _) hk (norm_nonneg _) hK))
        have h3 : ‖ρ h s‖ ≤ 2 * K * c * ‖h‖ := by
          simp only [hρdef]
          calc _ ≤ ‖G s (u (z + h) s) - G s (u z s)‖ +
                ‖G' s (u z s) (u (z + h) s - u z s)‖ := norm_sub_le _ _
            _ ≤ K * (c * ‖h‖) + K * (c * ‖h‖) := add_le_add h1 h2
            _ = 2 * K * c * ‖h‖ := by ring
        rw [norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg (norm_nonneg _)]
        rw [inv_mul_le_iff₀ hhpos]
        linarith)
      intervalIntegrable_const
      (Eventually.of_forall fun s hs => by
        rw [uIoc_of_le hT] at hs
        have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
        have hk : Tendsto (fun h : B => u (z + h) s - u z s) (𝓝[≠] 0) (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun h => norm_nonneg _) (fun h => hlz h s hs') ?_
          simpa using ((tendsto_norm_zero (E := B)).mono_left nhdsWithin_le_nhds).const_mul c
        have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 (hd s (u z s))).comp_tendsto hk
        have hbo : (fun h : B => u (z + h) s - u z s) =O[𝓝[≠] (0 : B)] (fun h : B => h) :=
          Asymptotics.IsBigO.of_bound c (Eventually.of_forall fun h => by
            simpa [mul_comm] using hlz h s hs')
        have := (hlo.trans_isBigO hbo).norm_norm.tendsto_div_nhds_zero
        refine this.congr fun h => ?_
        simp only [Function.comp_def, hρdef, add_sub_cancel, div_eq_inv_mul])
    simpa using this
  refine step2.congr fun h => ?_
  exact intervalIntegral.integral_const_mul _ _

lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Lc : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s => Lc (f s)) volume a b :=
  intervalIntegrable_iff.2 (Lc.integrable_comp (intervalIntegrable_iff.1 hf))

/-- A family of operators is measurable if all its evaluations are (finite-dimensional source). -/
lemma measurable_clm_of_apply {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ F] {g : α → E →L[ℝ] F} (hg : ∀ x, Measurable fun a => g a x) :
    Measurable g := by
  let b := Module.finBasis ℝ E
  let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  have hrep : g = fun a => ∑ i, (c i).smulRight (g a (b i)) := by
    funext a
    ext x
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [c, map_smul]
  rw [hrep]
  refine Finset.measurable_sum _ (fun i _ => ?_)
  have : Continuous (fun v : F => (c i).smulRight v) :=
    (ContinuousLinearMap.smulRightL ℝ E F (c i)).continuous
  exact this.measurable.comp (hg (b i))

/-- Postcomposition by `Dm` as an operator on `B →L B`. -/
@[expose] noncomputable def pc (Dm : B →L[ℝ] B) : (B →L[ℝ] B) →L[ℝ] (B →L[ℝ] B) :=
  ContinuousLinearMap.compL ℝ B B B Dm

lemma pc_apply (Dm Q : B →L[ℝ] B) : pc Dm Q = Dm.comp Q := rfl

lemma norm_pc_le (Dm : B →L[ℝ] B) : ‖pc Dm‖ ≤ ‖Dm‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun Q => ?_
  rw [pc_apply]; exact ContinuousLinearMap.opNorm_comp_le _ _

lemma continuous_pc : Continuous (fun Dm : B →L[ℝ] B => pc Dm) :=
  (ContinuousLinearMap.compL ℝ B B B).continuous

/-- Source of the second-variation equation in direction `k`: `(E2 (Φ k)) ∘ Φ`. -/
@[expose] noncomputable def sv (Φ : B →L[ℝ] B) (E2 : B →L[ℝ] (B →L[ℝ] B)) (k : B) : B →L[ℝ] B :=
  (E2 (Φ k)).comp Φ

lemma norm_sv_le (Φ : B →L[ℝ] B) (E2 : B →L[ℝ] (B →L[ℝ] B)) {L2 c : ℝ}
    (hE : ‖E2‖ ≤ L2) (hΦ : ‖Φ‖ ≤ c) (k : B) : ‖sv Φ E2 k‖ ≤ L2 * c * c * ‖k‖ := by
  have hL2 : 0 ≤ L2 := le_trans (norm_nonneg E2) hE
  have hc : 0 ≤ c := le_trans (norm_nonneg Φ) hΦ
  unfold sv
  calc ‖(E2 (Φ k)).comp Φ‖ ≤ ‖E2 (Φ k)‖ * ‖Φ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖E2‖ * ‖Φ k‖) * ‖Φ‖ :=
        mul_le_mul_of_nonneg_right (E2.le_opNorm _) (norm_nonneg _)
    _ ≤ (L2 * (c * ‖k‖)) * c := by
        refine mul_le_mul (mul_le_mul hE ((Φ.le_opNorm k).trans
          (mul_le_mul_of_nonneg_right hΦ (norm_nonneg _))) (norm_nonneg _) hL2) hΦ
          (norm_nonneg _) (by positivity)
    _ = L2 * c * c * ‖k‖ := by ring

lemma sv_add (Φ : B →L[ℝ] B) (E2 : B →L[ℝ] (B →L[ℝ] B)) (k k' : B) :
    sv Φ E2 (k + k') = sv Φ E2 k + sv Φ E2 k' := by
  simp [sv, ContinuousLinearMap.add_comp]

lemma sv_smul (Φ : B →L[ℝ] B) (E2 : B →L[ℝ] (B →L[ℝ] B)) (a : ℝ) (k : B) :
    sv Φ E2 (a • k) = a • sv Φ E2 k := by
  simp [sv, ContinuousLinearMap.smul_comp]

/-- **Existence of the second variation.**  Along a continuous path `y`, with `Φ` a continuous
family of operators with `‖Φ s‖ ≤ c`, the second-variation equation
`Ψ t k = ∫₀ᵗ (D2 (y s) (Φ s k)) ∘ Φ s + (D (y s)) ∘ Ψ s k` has a continuous solution
`Ψ : ℝ → B →L (B →L B)`. -/
theorem IsC1FieldM.exists_second_variation (hF : IsC1FieldM H D L) (h2 : IsC2DerivM D D2 L2)
    {T : ℝ} (hT : 0 ≤ T) {y : ℝ → B} (hy : Continuous y) {Φ : ℝ → (B →L[ℝ] B)}
    (hΦc : Continuous Φ) {c : ℝ} (hΦb : ∀ s, ‖Φ s‖ ≤ c) :
    ∃ Ψ : ℝ → (B →L[ℝ] (B →L[ℝ] B)), Continuous Ψ ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ k : B,
      Ψ t k = ∫ s in (0 : ℝ)..t,
        ((D2 s (y s) (Φ s k)).comp (Φ s) + (D s (y s)).comp (Ψ s k)) := by
  have hL := hF.L_nonneg
  have hAm : Measurable (fun s => pc (D s (y s))) := continuous_pc.measurable.comp (hF.meas_D hy)
  have hAb : ∀ s, ‖pc (D s (y s))‖ ≤ L := fun s => (norm_pc_le _).trans (hF.bound _ _)
  have hSm : ∀ k : B, Measurable (fun s => sv (Φ s) (D2 s (y s)) k) := fun k =>
    measurable_clm_comp' (measurable_clm_apply_gen (h2.meas_path hy)
      ((hΦc.clm_apply continuous_const).measurable)) hΦc.measurable
  have hSb : ∀ k : B, ∀ s, ‖sv (Φ s) (D2 s (y s)) k‖ ≤ L2 * c * c * ‖k‖ := fun k s =>
    norm_sv_le _ _ (h2.bound _ _) (hΦb s) k
  have hex : ∀ k : B, ∃ Θ : ℝ → (B →L[ℝ] B), Continuous Θ ∧
      ∀ t ∈ Icc (0 : ℝ) T, Θ t = 0 +
        ∫ s in (0 : ℝ)..t, (sv (Φ s) (D2 s (y s)) k + pc (D s (y s)) (Θ s)) := fun k =>
    exists_linear_volterra hL hT 0 hAm hAb (hSm k) (hSb k)
  choose Θ hΘc hΘe using hex
  have hcomb : ∀ (a b : ℝ) (k k' k'' : B),
      (∀ s, sv (Φ s) (D2 s (y s)) k'' = a • sv (Φ s) (D2 s (y s)) k +
        b • sv (Φ s) (D2 s (y s)) k') →
      ∀ t ∈ Icc (0 : ℝ) T, Θ k'' t = a • Θ k t + b • Θ k' t := by
    intro a b k k' k'' hsum
    exact linear_volterra_comb hT hL hAm hAb (hSm k) (hSm k') (hSm k'') (hSb k) (hSb k')
      (hSb k'') (hΘc k) (hΘc k') (hΘc k'') (hΘe k) (hΘe k') (hΘe k'') hsum
  have hadd : ∀ k k' : B, ∀ t ∈ Icc (0 : ℝ) T, Θ (k + k') t = Θ k t + Θ k' t := by
    intro k k' t ht
    have := hcomb 1 1 k k' (k + k') (fun s => by simp [sv_add]) t ht
    simpa using this
  have hsmul : ∀ (a : ℝ) (k : B), ∀ t ∈ Icc (0 : ℝ) T, Θ (a • k) t = a • Θ k t := by
    intro a k t ht
    have := hcomb a 0 k k (a • k) (fun s => by simp [sv_smul]) t ht
    simpa using this
  let lin : ℝ → B →ₗ[ℝ] (B →L[ℝ] B) := fun t =>
    { toFun := fun k => Θ k (max 0 (min t T))
      map_add' := fun k k' => hadd k k' _ (clamp_mem hT t)
      map_smul' := fun a k => by simpa using hsmul a k _ (clamp_mem hT t) }
  refine ⟨fun t => LinearMap.toContinuousLinearMap (lin t), ?_, fun t ht k => ?_⟩
  · rw [continuous_clm_apply]
    intro k
    exact (hΘc k).comp (by fun_prop)
  · have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have e1 : (LinearMap.toContinuousLinearMap (lin t)) k = Θ k t := by
      simp [lin, clamp_eq ht]
    rw [e1, hΘe k t ht, zero_add]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have e2 : (LinearMap.toContinuousLinearMap (lin s)) k = Θ k s := by
      simp [lin, clamp_eq (hsub hs)]
    simp only [e2]
    rfl

/-- Integrability of the integrand of the second-variation equation. -/
lemma IsC1FieldM.sv_integrable (hF : IsC1FieldM H D L) (h2 : IsC2DerivM D D2 L2)
    {y : ℝ → B} (hy : Continuous y) {Φ : ℝ → (B →L[ℝ] B)} (hΦc : Continuous Φ) {c : ℝ}
    (hΦb : ∀ s, ‖Φ s‖ ≤ c) {Θ : ℝ → (B →L[ℝ] B)} (hΘ : Continuous Θ) (k : B) (a b : ℝ) :
    IntervalIntegrable (fun s => (D2 s (y s) (Φ s k)).comp (Φ s) + (D s (y s)).comp (Θ s))
      volume a b := by
  have hAm : Measurable (fun s => pc (D s (y s))) := continuous_pc.measurable.comp (hF.meas_D hy)
  have hAb : ∀ s, ‖pc (D s (y s))‖ ≤ L := fun s => (norm_pc_le _).trans (hF.bound _ _)
  have hSm : Measurable (fun s => sv (Φ s) (D2 s (y s)) k) :=
    measurable_clm_comp' (measurable_clm_apply_gen (h2.meas_path hy)
      ((hΦc.clm_apply continuous_const).measurable)) hΦc.measurable
  have hSb : ∀ s, ‖sv (Φ s) (D2 s (y s)) k‖ ≤ L2 * c * c * ‖k‖ := fun s =>
    norm_sv_le _ _ (h2.bound _ _) (hΦb s) k
  exact linear_integrand_integrable (A := fun s => pc (D s (y s)))
    (S := fun s => sv (Φ s) (D2 s (y s)) k) hAm hAb hSm hSb hΘ a b

lemma hasFDerivAt_of_remainder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : B → F} {f' : B →L[ℝ] F} {z : B}
    (hlo : Tendsto (fun h : B => ‖h‖⁻¹ * ‖f (z + h) - f z - f' h‖) (𝓝[≠] 0) (𝓝 0)) :
    HasFDerivAt f f' z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 := (tendsto_order.1 hlo).2 ε hε
  have h2 := (eventually_nhdsWithin_iff.1 h1)
  filter_upwards [h2] with h hh
  by_cases h0 : h = 0
  · subst h0
    simp
  · have := hh h0
    have hpos : 0 < ‖h‖ := norm_pos_iff.2 h0
    rw [inv_mul_lt_iff₀ hpos] at this
    simpa [mul_comm] using this.le

/-- **The first variation `Φ z t` is differentiable in `z`, with derivative the second variation
`Ψ z t`.** -/
theorem IsC1FieldM.hasFDerivAt_Phi (hF : IsC1FieldM H D L) (h2 : IsC2DerivM D D2 L2)
    {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, Continuous (u z) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {Φ : B → ℝ → (B →L[ℝ] B)} (hΦc : ∀ z, Continuous (Φ z))
    (hΦb : ∀ z s, ‖Φ z s‖ ≤ Real.exp (L * T))
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s))
    {Ψ : B → ℝ → (B →L[ℝ] (B →L[ℝ] B))} (hΨc : ∀ z, Continuous (Ψ z))
    (hΨ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, ∀ k : B, Ψ z t k = ∫ s in (0 : ℝ)..t,
      ((D2 s (u z s) (Φ z s k)).comp (Φ z s) + (D s (u z s)).comp (Ψ z s k)))
    (z : B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : HasFDerivAt (fun z' => Φ z' t) (Ψ z t) z := by
  have hL := hF.L_nonneg
  have hL2 := h2.L2_nonneg
  set c : ℝ := Real.exp (L * T) with hc
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hcle : ∀ s ∈ Icc (0 : ℝ) T, Real.exp (L * s) ≤ c := fun s hs =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hL)
  have hlz : ∀ h : B, ∀ s ∈ Icc (0 : ℝ) T, ‖u (z + h) s - u z s‖ ≤ c * ‖h‖ := by
    intro h s hs
    have := flow_lip_zM hF hu (z + h) z s hs
    simp only [add_sub_cancel_left] at this
    calc _ ≤ ‖h‖ * Real.exp (L * s) := this
      _ ≤ ‖h‖ * c := mul_le_mul_of_nonneg_left (hcle s hs) (norm_nonneg _)
      _ = c * ‖h‖ := mul_comm _ _
  obtain ⟨η, hη0, hηb, hη⟩ := hF.flow_remainder_unif hT hu hΦc hΦ z
  obtain ⟨ε, hε, hεb⟩ := hF.linearized_unif hT hu hΦc hΦb hΦ z
  have hε0 : ∀ z', 0 ≤ ε z' := fun z' =>
    (norm_nonneg _).trans (hεb z' 0 ⟨le_rfl, hT⟩)
  have hDm : ∀ w : B, Measurable (fun s => D s (u w s)) := fun w => hF.meas_D (hu w).1
  set ρ2 : B → ℝ → ℝ := fun h s =>
    ‖D s (u (z + h) s) - D s (u z s) - D2 s (u z s) (u (z + h) s - u z s)‖ with hρ2
  have hρ2m : ∀ h, Measurable (ρ2 h) := fun h =>
    (((hDm (z + h)).sub (hDm z)).sub (measurable_clm_apply_gen (h2.meas_path (hu z).1)
      (((hu (z + h)).1.sub (hu z).1).measurable))).norm
  have hρ2i' : ∀ h (a b : ℝ), IntervalIntegrable (ρ2 h) volume a b := by
    intro h a b
    refine intervalIntegrable_of_meas_le (φ := fun s => 2 * L + L2 * ‖u (z + h) s - u z s‖)
      (hρ2m h) (continuous_const.add (continuous_const.mul
        (((hu (z + h)).1.sub (hu z).1).norm))) (fun s => ?_) a b
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖D s (u (z + h) s) - D s (u z s)‖ ≤ L + L :=
      (norm_sub_le _ _).trans (add_le_add (hF.bound _ _) (hF.bound _ _))
    have h3 : ‖D2 s (u z s) (u (z + h) s - u z s)‖ ≤ L2 * ‖u (z + h) s - u z s‖ :=
      ((D2 s (u z s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h2.bound _ _) (norm_nonneg _))
    linarith
  have hdom := dominated_remainder (G := D) (G' := D2) (K := L2) (c := c) (T := T) hL2 hT
    h2.hasDeriv h2.bound (u := u) z hlz hρ2m
  have key : ∀ h : B, ‖Φ (z + h) t - Φ z t - Ψ z t h‖ ≤
      (c * (∫ s in (0 : ℝ)..T, ρ2 h s) +
        T * (L2 * c * η h + L2 * c * ‖h‖ * ε (z + h))) * c := by
    intro h
    set R : ℝ → (B →L[ℝ] B) := fun s => Φ (z + h) s - Φ z s - Ψ z s h with hR
    have hΨh : Continuous (fun s => Ψ z s h) := (hΨc z).clm_apply continuous_const
    have hRc : Continuous R := ((hΦc (z + h)).sub (hΦc z)).sub hΨh
    set κ : ℝ := L2 * c * η h + L2 * c * ‖h‖ * ε (z + h) with hκ
    have hκ0 : 0 ≤ κ := by
      have := hη0 h
      have := hε0 (z + h)
      positivity
    set σ : ℝ → ℝ := fun s => c * ρ2 h s + κ with hσ
    have hσi : ∀ a b : ℝ, IntervalIntegrable σ volume a b := by
      intro a b
      have : IntervalIntegrable (ρ2 h) volume a b := hρ2i' h a b
      exact (this.const_mul c).add intervalIntegrable_const
    have hσ0 : ∀ s, 0 ≤ σ s := fun s => by
      have : 0 ≤ ρ2 h s := norm_nonneg _
      simp only [hσ]; positivity
    set εh : ℝ → (B →L[ℝ] B) := fun s =>
      (D s (u (z + h) s) - D s (u z s) - D2 s (u z s) (u (z + h) s - u z s)).comp (Φ (z + h) s) +
      (D2 s (u z s) (u (z + h) s - u z s - Φ z s h)).comp (Φ (z + h) s) +
      (D2 s (u z s) (Φ z s h)).comp (Φ (z + h) s - Φ z s) with hεh
    have heq : ∀ r ∈ Icc (0 : ℝ) T,
        R r = 0 + ∫ s in (0 : ℝ)..r, (pc (D s (u z s)) (R s) + εh s) := by
      intro r hr
      have i1 : IntervalIntegrable (fun s => (D s (u (z + h) s)).comp (Φ (z + h) s)) volume 0 r :=
        intvl_comp (K := L) (hDm (z + h)) (fun s => hF.bound _ _) (hΦc (z + h)) 0 r
      have i2 : IntervalIntegrable (fun s => (D s (u z s)).comp (Φ z s)) volume 0 r :=
        intvl_comp (K := L) (hDm z) (fun s => hF.bound _ _) (hΦc z) 0 r
      have i3 := hF.sv_integrable h2 (hu z).1 (hΦc z) (hΦb z) hΨh h 0 r
      change Φ (z + h) r - Φ z r - Ψ z r h = _
      rw [hΦ (z + h) r hr, hΦ z r hr, hΨ z r hr h, zero_add,
        add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub i1 i2,
        ← intervalIntegral.integral_sub (i1.sub i2) i3]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hR, hεh, pc_apply, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        map_sub]
      abel
    have hf : ∀ s ∈ Icc (0 : ℝ) T,
        ‖pc (D s (u z s)) (R s) + εh s‖ ≤ σ s + L * ‖R s‖ := by
      intro s hs
      have hΦ' : ‖Φ (z + h) s‖ ≤ c := hΦb _ _
      have t1 : ‖(D s (u (z + h) s) - D s (u z s) - D2 s (u z s) (u (z + h) s - u z s)).comp
          (Φ (z + h) s)‖ ≤ ρ2 h s * c :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left hΦ' (norm_nonneg _))
      have t2 : ‖(D2 s (u z s) (u (z + h) s - u z s - Φ z s h)).comp (Φ (z + h) s)‖ ≤
          L2 * η h * c := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ?_ hΦ' (norm_nonneg _) (mul_nonneg hL2 (hη0 h)))
        exact ((D2 s (u z s)).le_opNorm _).trans
          (mul_le_mul (h2.bound _ _) (hηb h s hs) (norm_nonneg _) hL2)
      have t3 : ‖(D2 s (u z s) (Φ z s h)).comp (Φ (z + h) s - Φ z s)‖ ≤
          L2 * (c * ‖h‖) * ε (z + h) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ?_ (hεb (z + h) s hs) (norm_nonneg _) (by positivity))
        refine ((D2 s (u z s)).le_opNorm _).trans (mul_le_mul (h2.bound _ _) ?_
          (norm_nonneg _) hL2)
        exact ((Φ z s).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hΦb z s) (norm_nonneg _))
      have hpc : ‖pc (D s (u z s)) (R s)‖ ≤ L * ‖R s‖ :=
        ((pc (D s (u z s))).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((norm_pc_le _).trans (hF.bound _ _)) (norm_nonneg _))
      calc ‖pc (D s (u z s)) (R s) + εh s‖ ≤ ‖pc (D s (u z s)) (R s)‖ + ‖εh s‖ := norm_add_le _ _
        _ ≤ L * ‖R s‖ + (ρ2 h s * c + L2 * η h * c + L2 * (c * ‖h‖) * ε (z + h)) := by
            refine add_le_add hpc ?_
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add t1 t2)) t3)
        _ = σ s + L * ‖R s‖ := by simp only [hσ, hκ]; ring
    have hb := linear_volterra_bound (F := B →L[ℝ] B) (f := fun s => pc (D s (u z s)) (R s) + εh s)
      (Ψ := R) (σ := σ) (L := L) (T := T) (a0 := 0) hL hRc hσi hσ0 hf
      (fun r hr => heq r hr) t ht
    have hint : ∫ s in (0 : ℝ)..T, σ s = c * (∫ s in (0 : ℝ)..T, ρ2 h s) + T * κ := by
      simp only [hσ]
      rw [intervalIntegral.integral_add ((hρ2i' h 0 T).const_mul c) intervalIntegrable_const,
        intervalIntegral.integral_const_mul]
      simp
    rw [norm_zero, zero_add, hint] at hb
    have hnn : 0 ≤ c * (∫ s in (0 : ℝ)..T, ρ2 h s) + T * κ := by
      have := intervalIntegral.integral_nonneg (μ := volume) hT (fun s _ => (norm_nonneg _ : 0 ≤ ρ2 h s))
      positivity
    calc ‖Φ (z + h) t - Φ z t - Ψ z t h‖ = ‖R t‖ := rfl
      _ ≤ _ := hb
      _ ≤ (c * (∫ s in (0 : ℝ)..T, ρ2 h s) + T * κ) * c :=
          mul_le_mul_of_nonneg_left (hcle t ht) hnn
      _ = _ := by simp only [hκ]
  have hεz : Tendsto (fun h : B => ε (z + h)) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : B => z + h) (𝓝[≠] 0) (𝓝 z) := by
      have : Tendsto (fun h : B => z + h) (𝓝 0) (𝓝 (z + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hε.comp h0
  have hmain : Tendsto (fun h : B => (c * c) * (‖h‖⁻¹ * ∫ s in (0 : ℝ)..T, ρ2 h s) +
      (T * L2 * c * c) * (‖h‖⁻¹ * η h) + (T * L2 * c * c) * ε (z + h)) (𝓝[≠] 0) (𝓝 0) := by
    have := ((hdom.const_mul (c * c)).add (hη.const_mul (T * L2 * c * c))).add
      (hεz.const_mul (T * L2 * c * c))
    simpa only [mul_zero, add_zero] using this
  refine hasFDerivAt_of_remainder (f := fun z' => Φ z' t) (f' := Ψ z t) ?_
  refine squeeze_zero' (Eventually.of_forall fun h => by positivity) ?_ hmain
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hpos : ‖h‖ ≠ 0 := (norm_pos_iff.2 hh).ne'
  calc ‖h‖⁻¹ * ‖Φ (z + h) t - Φ z t - Ψ z t h‖
      ≤ ‖h‖⁻¹ * ((c * (∫ s in (0 : ℝ)..T, ρ2 h s) +
        T * (L2 * c * η h + L2 * c * ‖h‖ * ε (z + h))) * c) :=
        mul_le_mul_of_nonneg_left (key h) (inv_nonneg.2 (norm_nonneg _))
    _ = (c * c) * (‖h‖⁻¹ * ∫ s in (0 : ℝ)..T, ρ2 h s) +
        (T * L2 * c * c) * (‖h‖⁻¹ * η h) + (T * L2 * c * c) * ε (z + h) := by
        field_simp
        ring

/-- Crude Gronwall bound for the second variation in direction `k`. -/
lemma IsC1FieldM.second_variation_bound (hF : IsC1FieldM H D L) (h2 : IsC2DerivM D D2 L2)
    {y : ℝ → B} {Φ : ℝ → (B →L[ℝ] B)} {c : ℝ} {T : ℝ} (hΦb : ∀ s ∈ Icc (0 : ℝ) T, ‖Φ s‖ ≤ c)
    {Θ : ℝ → (B →L[ℝ] B)} (hΘ : Continuous Θ) (hc : 0 ≤ c) (k : B)
    (he : ∀ t ∈ Icc (0 : ℝ) T, Θ t = ∫ s in (0 : ℝ)..t,
      ((D2 s (y s) (Φ s k)).comp (Φ s) + (D s (y s)).comp (Θ s))) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖Θ t‖ ≤ (L2 * c * c * ‖k‖ * T) * Real.exp (L * t) := by
  have hL := hF.L_nonneg
  have hL2 := h2.L2_nonneg
  have := linear_volterra_bound (F := B →L[ℝ] B)
    (f := fun s => (D2 s (y s) (Φ s k)).comp (Φ s) + (D s (y s)).comp (Θ s)) (Ψ := Θ)
    (σ := fun _ => L2 * c * c * ‖k‖) (L := L) (T := T) (a0 := 0) hL hΘ
    (fun a b => intervalIntegrable_const) (fun _ => by positivity)
    (fun s hs => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact norm_sv_le _ _ (h2.bound _ _) (hΦb s hs) k
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _)))
    (fun t ht => by rw [zero_add]; exact he t ht)
  intro t ht
  have h := this t ht
  rw [norm_zero, zero_add] at h
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  calc ‖Θ t‖ ≤ _ := h
    _ = _ := by ring

/-- Dominated convergence for the continuity of `z ↦ G s (u z s)` in the integrated norm. -/
lemma dominated_cont {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ → B → F} {K c T : ℝ} (hcont : ∀ s, Continuous (G s)) (hb : ∀ s y, ‖G s y‖ ≤ K)
    {u : B → ℝ → B} (z : B)
    (hlz : ∀ z' : B, ∀ s ∈ Icc (0 : ℝ) T, ‖u z' s - u z s‖ ≤ c * ‖z' - z‖)
    (hmeas : ∀ z' : B, Measurable (fun s => ‖G s (u z' s) - G s (u z s)‖)) (hT : 0 ≤ T) :
    Tendsto (fun z' : B => ∫ s in (0 : ℝ)..T, ‖G s (u z' s) - G s (u z s)‖) (𝓝 z) (𝓝 0) := by
  have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := 0) (b := T) (μ := volume) (l := 𝓝 z)
    (F := fun z' s => ‖G s (u z' s) - G s (u z s)‖) (f := fun _ => (0 : ℝ))
    (fun _ => K + K)
    (Eventually.of_forall fun z' => (hmeas z').aestronglyMeasurable)
    (Eventually.of_forall fun z' => Eventually.of_forall fun s _ => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hb _ _) (hb _ _)))
    intervalIntegrable_const
    (Eventually.of_forall fun s hs => by
      rw [uIoc_of_le hT] at hs
      have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
      have hk : Tendsto (fun z' => u z' s) (𝓝 z) (𝓝 (u z s)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun z' => norm_nonneg _) (fun z' => hlz z' s hs') ?_
        have : Tendsto (fun z' : B => ‖z' - z‖) (𝓝 z) (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
        simpa using this.const_mul c
      have := ((hcont s).continuousAt.tendsto.comp hk).sub_const (G s (u z s))
      simpa using this.norm)
  simpa using this

/-- Uniform (in time and direction) continuity of the second variation in the initial point. -/
theorem IsC1FieldM.second_variation_unif (hF : IsC1FieldM H D L) (h2 : IsC2DerivM D D2 L2)
    {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, Continuous (u z) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {Φ : B → ℝ → (B →L[ℝ] B)} (hΦc : ∀ z, Continuous (Φ z))
    (hΦb : ∀ z s, ‖Φ z s‖ ≤ Real.exp (L * T))
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s))
    {Ψ : B → ℝ → (B →L[ℝ] (B →L[ℝ] B))} (hΨc : ∀ z, Continuous (Ψ z))
    (hΨ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, ∀ k : B, Ψ z t k = ∫ s in (0 : ℝ)..t,
      ((D2 s (u z s) (Φ z s k)).comp (Φ z s) + (D s (u z s)).comp (Ψ z s k)))
    (z : B) :
    ∃ E : B → ℝ, (∀ z', 0 ≤ E z') ∧ Tendsto E (𝓝 z) (𝓝 0) ∧
      ∀ z', ∀ t ∈ Icc (0 : ℝ) T, ∀ k : B, ‖Ψ z' t k - Ψ z t k‖ ≤ E z' * ‖k‖ := by
  have hL := hF.L_nonneg
  have hL2 := h2.L2_nonneg
  set c : ℝ := Real.exp (L * T) with hc
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hcle : ∀ s ∈ Icc (0 : ℝ) T, Real.exp (L * s) ≤ c := fun s hs =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hL)
  have hlz : ∀ z' : B, ∀ s ∈ Icc (0 : ℝ) T, ‖u z' s - u z s‖ ≤ c * ‖z' - z‖ := by
    intro z' s hs
    have := flow_lip_zM hF hu z' z s hs
    calc _ ≤ ‖z' - z‖ * Real.exp (L * s) := this
      _ ≤ ‖z' - z‖ * c := mul_le_mul_of_nonneg_left (hcle s hs) (norm_nonneg _)
      _ = c * ‖z' - z‖ := mul_comm _ _
  obtain ⟨ε, hε, hεb⟩ := hF.linearized_unif hT hu hΦc hΦb hΦ z
  have hε0 : ∀ z', 0 ≤ ε z' := fun z' => (norm_nonneg _).trans (hεb z' 0 ⟨le_rfl, hT⟩)
  have hD2m : ∀ z', Measurable (fun s => D2 s (u z' s)) := fun z' => h2.meas_path (hu z').1
  have hmeas2 : ∀ z' : B, Measurable (fun s => ‖D2 s (u z' s) - D2 s (u z s)‖) := fun z' =>
    ((hD2m z').sub (hD2m z)).norm
  have he2 := dominated_cont (G := D2) (K := L2) (c := c) (T := T) h2.cont_y h2.bound z hlz hmeas2 hT
  set M : ℝ := L2 * c * c * T * c with hM
  have hΨb : ∀ z' s, s ∈ Icc (0 : ℝ) T → ∀ k : B, ‖Ψ z' s k‖ ≤ M * ‖k‖ := by
    intro z' s hs k
    have := hF.second_variation_bound h2 (y := u z') (Φ := Φ z') (fun s _ => hΦb z' s)
      ((hΨc z').clm_apply continuous_const) (T := T) hc0 k (fun t ht => hΨ z' t ht k) s hs
    calc ‖Ψ z' s k‖ ≤ (L2 * c * c * ‖k‖ * T) * Real.exp (L * s) := this
      _ ≤ (L2 * c * c * ‖k‖ * T) * c :=
          mul_le_mul_of_nonneg_left (hcle s hs) (by positivity)
      _ = M * ‖k‖ := by simp only [hM]; ring
  refine ⟨fun z' => (c * c * (∫ s in (0 : ℝ)..T, ‖D2 s (u z' s) - D2 s (u z s)‖) +
    T * (2 * L2 * c * ε z' + L2 * c * M * ‖z' - z‖)) * c, fun z' => ?_, ?_, ?_⟩
  · have := hε0 z'
    have h0 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖D2 s (u z' s) - D2 s (u z s)‖ :=
      intervalIntegral.integral_nonneg (μ := volume) hT
        (fun x _ => norm_D2_sub_nonneg x (u z' x) (u z x))
    have hM0 : 0 ≤ M := by positivity
    positivity
  · have hn : Tendsto (fun z' : B => ‖z' - z‖) (𝓝 z) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
    have := (((he2.const_mul (c * c)).add
      (((hε.const_mul (2 * L2 * c)).add (hn.const_mul (L2 * c * M))).const_mul T))).mul_const c
    simpa using this
  · intro z' t ht k
    set Δ : ℝ → (B →L[ℝ] B) := fun s => Ψ z' s k - Ψ z s k with hΔ
    have hΨk : ∀ w, Continuous (fun s => Ψ w s k) := fun w => (hΨc w).clm_apply continuous_const
    have hΔc : Continuous Δ := (hΨk z').sub (hΨk z)
    set e2 : ℝ := ∫ s in (0 : ℝ)..T, ‖D2 s (u z' s) - D2 s (u z s)‖ with he2def
    set κ : ℝ := (2 * L2 * c * ε z' + L2 * c * M * ‖z' - z‖) * ‖k‖ with hκ
    have hM0 : 0 ≤ M := by positivity
    have hκ0 : 0 ≤ κ := by
      have := hε0 z'
      positivity
    set σ : ℝ → ℝ := fun s => c * c * ‖k‖ * ‖D2 s (u z' s) - D2 s (u z s)‖ + κ with hσ
    have hd2i' : ∀ a b : ℝ, IntervalIntegrable (fun s => ‖D2 s (u z' s) - D2 s (u z s)‖) volume a b := by
      intro a b
      refine intervalIntegrable_of_meas_le (φ := fun _ => L2 + L2) (hmeas2 z')
        continuous_const (fun s => ?_) a b
      refine (Real.norm_of_nonneg (norm_D2_sub_nonneg s (u z' s) (u z s))).le.trans ?_
      exact h2.norm_D2_sub_le s _ _
    have hσi : ∀ a b : ℝ, IntervalIntegrable σ volume a b := fun a b =>
      ((hd2i' a b).const_mul (c * c * ‖k‖)).add intervalIntegrable_const
    have hσ0 : ∀ s, 0 ≤ σ s := fun s => by
      have : 0 ≤ ‖D2 s (u z' s) - D2 s (u z s)‖ := norm_D2_sub_nonneg s _ _
      simp only [hσ]; positivity
    set ex : ℝ → (B →L[ℝ] B) := fun s =>
      ((D2 s (u z' s) - D2 s (u z s)) (Φ z' s k)).comp (Φ z' s) +
      (D2 s (u z s) (Φ z' s k - Φ z s k)).comp (Φ z' s) +
      (D2 s (u z s) (Φ z s k)).comp (Φ z' s - Φ z s) +
      pc (D s (u z' s) - D s (u z s)) (Ψ z' s k) with hex
    have heq : ∀ r ∈ Icc (0 : ℝ) T,
        Δ r = 0 + ∫ s in (0 : ℝ)..r, (pc (D s (u z s)) (Δ s) + ex s) := by
      intro r hr
      have i3' := hF.sv_integrable h2 (hu z').1 (hΦc z') (hΦb z') (hΨk z') k 0 r
      have i3 := hF.sv_integrable h2 (hu z).1 (hΦc z) (hΦb z) (hΨk z) k 0 r
      change Ψ z' r k - Ψ z r k = _
      rw [hΨ z' r hr k, hΨ z r hr k, zero_add, ← intervalIntegral.integral_sub i3' i3]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hΔ, hex, pc_apply, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        sub_apply, map_sub]
      abel
    have hf : ∀ s ∈ Icc (0 : ℝ) T, ‖pc (D s (u z s)) (Δ s) + ex s‖ ≤ σ s + L * ‖Δ s‖ := by
      intro s hs
      have hΦ' : ‖Φ z' s‖ ≤ c := hΦb _ _
      have hΦ'k : ‖Φ z' s k‖ ≤ c * ‖k‖ :=
        ((Φ z' s).le_opNorm k).trans (mul_le_mul_of_nonneg_right hΦ' (norm_nonneg _))
      have hΦk : ‖Φ z s k‖ ≤ c * ‖k‖ :=
        ((Φ z s).le_opNorm k).trans (mul_le_mul_of_nonneg_right (hΦb z s) (norm_nonneg _))
      have hdiffk : ‖Φ z' s k - Φ z s k‖ ≤ ε z' * ‖k‖ := by
        rw [← sub_apply]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hεb z' s hs) (norm_nonneg _))
      have t1 : ‖((D2 s (u z' s) - D2 s (u z s)) (Φ z' s k)).comp (Φ z' s)‖ ≤
          ‖D2 s (u z' s) - D2 s (u z s)‖ * (c * ‖k‖) * c := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ?_ hΦ' (norm_nonneg _) (by positivity))
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left hΦ'k (norm_nonneg _))
      have t2 : ‖(D2 s (u z s) (Φ z' s k - Φ z s k)).comp (Φ z' s)‖ ≤
          L2 * (ε z' * ‖k‖) * c := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ?_ hΦ' (norm_nonneg _) (by have := hε0 z'; positivity))
        exact ((D2 s (u z s)).le_opNorm _).trans
          (mul_le_mul (h2.bound _ _) hdiffk (norm_nonneg _) hL2)
      have t3 : ‖(D2 s (u z s) (Φ z s k)).comp (Φ z' s - Φ z s)‖ ≤
          L2 * (c * ‖k‖) * ε z' := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ?_ (hεb z' s hs) (norm_nonneg _) (by positivity))
        exact ((D2 s (u z s)).le_opNorm _).trans
          (mul_le_mul (h2.bound _ _) hΦk (norm_nonneg _) hL2)
      have t4 : ‖pc (D s (u z' s) - D s (u z s)) (Ψ z' s k)‖ ≤
          L2 * (c * ‖z' - z‖) * (M * ‖k‖) := by
        rw [pc_apply]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ?_ (hΨb z' s hs k) (norm_nonneg _) (by positivity))
        exact (h2.lipschitz s _ _).trans (mul_le_mul_of_nonneg_left (hlz z' s hs) hL2)
      have hpc : ‖pc (D s (u z s)) (Δ s)‖ ≤ L * ‖Δ s‖ :=
        ((pc (D s (u z s))).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((norm_pc_le _).trans (hF.bound _ _)) (norm_nonneg _))
      calc ‖pc (D s (u z s)) (Δ s) + ex s‖ ≤ ‖pc (D s (u z s)) (Δ s)‖ + ‖ex s‖ := norm_add_le _ _
        _ ≤ L * ‖Δ s‖ + (‖D2 s (u z' s) - D2 s (u z s)‖ * (c * ‖k‖) * c +
            L2 * (ε z' * ‖k‖) * c + L2 * (c * ‖k‖) * ε z' +
            L2 * (c * ‖z' - z‖) * (M * ‖k‖)) := by
            refine add_le_add hpc ?_
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
        _ = σ s + L * ‖Δ s‖ := by simp only [hσ, hκ]; ring
    have hb := linear_volterra_bound (F := B →L[ℝ] B) (f := fun s => pc (D s (u z s)) (Δ s) + ex s)
      (Ψ := Δ) (σ := σ) (L := L) (T := T) (a0 := 0) hL hΔc hσi hσ0 hf
      (fun r hr => heq r hr) t ht
    have hint : ∫ s in (0 : ℝ)..T, σ s = c * c * ‖k‖ * e2 + T * κ := by
      simp only [hσ]
      rw [intervalIntegral.integral_add ((hd2i' 0 T).const_mul (c * c * ‖k‖))
        intervalIntegrable_const, intervalIntegral.integral_const_mul]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, he2def]
    rw [norm_zero, zero_add, hint] at hb
    have he20 : 0 ≤ e2 := intervalIntegral.integral_nonneg (μ := volume) hT
      (fun x _ => norm_D2_sub_nonneg x (u z' x) (u z x))
    have hnn : 0 ≤ c * c * ‖k‖ * e2 + T * κ := by positivity
    calc ‖Ψ z' t k - Ψ z t k‖ = ‖Δ t‖ := rfl
      _ ≤ _ := hb
      _ ≤ (c * c * ‖k‖ * e2 + T * κ) * c := mul_le_mul_of_nonneg_left (hcle t ht) hnn
      _ = _ := by simp only [hκ]; ring

/-- **C² dependence on the initial point (globally continuous paths).** -/
theorem IsC1FieldM.flow_c2_cont (hF : IsC1FieldM H D L) (h2 : IsC2DerivM D D2 L2)
    {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, Continuous (u z) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s)) :
    ∃ (Φ : B → ℝ → (B →L[ℝ] B)) (Ψ : B → ℝ → (B →L[ℝ] (B →L[ℝ] B))),
      (∀ z, Continuous (Φ z) ∧ (∀ s, ‖Φ z s‖ ≤ Real.exp (L * T)) ∧ ∀ t ∈ Icc (0 : ℝ) T,
        Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s)) ∧
      (∀ z, Continuous (Ψ z) ∧ (∀ t ∈ Icc (0 : ℝ) T, ∀ k : B, Ψ z t k = ∫ s in (0 : ℝ)..t,
        ((D2 s (u z s) (Φ z s k)).comp (Φ z s) + (D s (u z s)).comp (Ψ z s k))) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ k h : B, Ψ z t k h = ∫ s in (0 : ℝ)..t,
          (D2 s (u z s) (Φ z s k) (Φ z s h) + D s (u z s) (Ψ z s k h))) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ k h : B, IntervalIntegrable (fun s =>
          (D2 s (u z s) (Φ z s k) (Φ z s h) + D s (u z s) (Ψ z s k h))) volume 0 t)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ z, HasFDerivAt (fun z => u z t) (Φ z t) z) ∧
        (∀ z, HasFDerivAt (fun z => Φ z t) (Ψ z t) z) ∧
        Continuous (fun z => Φ z t) ∧ Continuous (fun z => Ψ z t) ∧
        ContDiff ℝ 2 (fun z => u z t) ∧ (∀ z, ‖Φ z t‖ ≤ Real.exp (L * t)) ∧
        (∀ z, ‖Ψ z t‖ ≤ L2 * t * Real.exp (3 * L * t)) := by
  have hL := hF.L_nonneg
  have hL2 := h2.L2_nonneg
  have hex : ∀ z, ∃ Φ : ℝ → (B →L[ℝ] B), Continuous Φ ∧ (∀ t, ‖Φ t‖ ≤ Real.exp (L * T)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        Φ t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ s) :=
    fun z => hF.exists_linearized hT (hu z).1
  choose Φ hΦc hΦb hΦ using hex
  have hexΨ : ∀ z, ∃ Ψ : ℝ → (B →L[ℝ] (B →L[ℝ] B)), Continuous Ψ ∧ ∀ t ∈ Icc (0 : ℝ) T,
      ∀ k : B, Ψ t k = ∫ s in (0 : ℝ)..t,
        ((D2 s (u z s) (Φ z s k)).comp (Φ z s) + (D s (u z s)).comp (Ψ s k)) :=
    fun z => hF.exists_second_variation h2 hT (hu z).1 (hΦc z) (hΦb z)
  choose Ψ hΨc hΨ using hexΨ
  have hΨ2 : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, ∀ k h : B, Ψ z t k h = ∫ s in (0 : ℝ)..t,
      (D2 s (u z s) (Φ z s k) (Φ z s h) + D s (u z s) (Ψ z s k h)) := by
    intro z t ht k h
    have hi := hF.sv_integrable h2 (hu z).1 (hΦc z) (hΦb z) (Θ := fun s => Ψ z s k)
      ((hΨc z).clm_apply (continuous_const (y := k))) k 0 t
    have := (ContinuousLinearMap.apply ℝ B h).intervalIntegral_comp_comm hi
    rw [hΨ z t ht k]
    simpa using this.symm
  have hΨ3 : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, ∀ k h : B, IntervalIntegrable (fun s =>
      (D2 s (u z s) (Φ z s k) (Φ z s h) + D s (u z s) (Ψ z s k h))) volume 0 t := by
    intro z t ht k h
    have hi := hF.sv_integrable h2 (hu z).1 (hΦc z) (hΦb z) (Θ := fun s => Ψ z s k)
      ((hΨc z).clm_apply (continuous_const (y := k))) k 0 t
    simpa using intervalIntegrable_clm_comp (ContinuousLinearMap.apply ℝ B h) hi
  refine ⟨Φ, Ψ, fun z => ⟨hΦc z, hΦb z, hΦ z⟩, fun z => ⟨hΨc z, hΨ z, hΨ2 z, hΨ3 z⟩,
    fun t ht => ?_⟩
  have hd : ∀ z, HasFDerivAt (fun z => u z t) (Φ z t) z := fun z =>
    hF.hasFDerivAt_flow hT hu hΦc hΦ z ht
  have hdΦ : ∀ z, HasFDerivAt (fun z => Φ z t) (Ψ z t) z := fun z =>
    hF.hasFDerivAt_Phi h2 hT hu hΦc hΦb hΦ hΨc hΨ z ht
  have hcontΦ : Continuous (fun z => Φ z t) :=
    continuous_iff_continuousAt.2 fun z => hF.linearized_continuousAt hT hu hΦc hΦb hΦ z ht
  have hcontΨ : Continuous (fun z => Ψ z t) := by
    rw [continuous_clm_apply]
    intro k
    refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨E, hE0, hE, hEb⟩ := hF.second_variation_unif h2 hT hu hΦc hΦb hΦ hΨc hΨ z
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun z' => norm_nonneg _) (fun z' => hEb z' t ht k) ?_
    simpa using hE.mul_const ‖k‖
  refine ⟨hd, hdΦ, hcontΦ, hcontΨ, ?_, fun z => hF.linearized_bound (hΦc z) (hΦ z) t ht, ?_⟩
  · -- ContDiff 2
    have hfd : fderiv ℝ (fun z => u z t) = fun z => Φ z t := funext fun z => (hd z).fderiv
    have hfd2 : fderiv ℝ (fun z => Φ z t) = fun z => Ψ z t := funext fun z => (hdΦ z).fderiv
    have h1 : ContDiff ℝ 1 (fun z => Φ z t) := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨fun z => (hdΦ z).differentiableAt, ?_⟩
      rw [hfd2]; exact hcontΨ
    have h2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (fun z => u z t) := by
      rw [contDiff_succ_iff_fderiv]
      refine ⟨fun z => (hd z).differentiableAt, by simp, ?_⟩
      rw [hfd]; exact h1
    convert h2' using 1
    norm_num
  · intro z
    -- sharp bound on `[0,t]`
    have htT : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hc : 0 ≤ Real.exp (L * t) := (Real.exp_pos _).le
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := hL2; have := ht.1; positivity) fun k => ?_
    have := hF.second_variation_bound h2 (y := u z) (Φ := Φ z) (c := Real.exp (L * t)) (T := t)
      (fun s hs => hF.linearized_bound (hΦc z) (hΦ z) s (htT hs) |>.trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hL)))
      ((hΨc z).clm_apply continuous_const) hc k
      (fun r hr => hΨ z r (htT hr) k) t ⟨ht.1, le_rfl⟩
    refine this.trans (le_of_eq ?_)
    have e : Real.exp (3 * L * t) = Real.exp (L * t) * Real.exp (L * t) * Real.exp (L * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e]; ring

/-- **C² dependence on the initial point**, for solutions that are only continuous on `[0,T]`. -/
theorem IsC1FieldM.flow_c2 (hF : IsC1FieldM H D L) (h2 : IsC2DerivM D D2 L2)
    {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s)) :
    ∃ (Φ : B → ℝ → (B →L[ℝ] B)) (Ψ : B → ℝ → (B →L[ℝ] (B →L[ℝ] B))),
      (∀ z, Continuous (Φ z) ∧ ∀ t ∈ Icc (0 : ℝ) T,
        Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s)) ∧
      (∀ z, Continuous (Ψ z) ∧ (∀ t ∈ Icc (0 : ℝ) T, ∀ k : B, Ψ z t k = ∫ s in (0 : ℝ)..t,
        ((D2 s (u z s) (Φ z s k)).comp (Φ z s) + (D s (u z s)).comp (Ψ z s k))) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ k h : B, Ψ z t k h = ∫ s in (0 : ℝ)..t,
          (D2 s (u z s) (Φ z s k) (Φ z s h) + D s (u z s) (Ψ z s k h))) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ k h : B, IntervalIntegrable (fun s =>
          (D2 s (u z s) (Φ z s k) (Φ z s h) + D s (u z s) (Ψ z s k h))) volume 0 t)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ z, HasFDerivAt (fun z => u z t) (Φ z t) z) ∧
        (∀ z, HasFDerivAt (fun z => Φ z t) (Ψ z t) z) ∧
        Continuous (fun z => Φ z t) ∧ Continuous (fun z => Ψ z t) ∧
        ContDiff ℝ 2 (fun z => u z t) ∧ (∀ z, ‖Φ z t‖ ≤ Real.exp (L * t)) ∧
        (∀ z, ‖Ψ z t‖ ≤ L2 * t * Real.exp (3 * L * t)) := by
  set ũ : B → ℝ → B := fun z s => u z (max 0 (min s T)) with hũ
  have hũc : ∀ z, Continuous (ũ z) := fun z =>
    (hu z).1.comp_continuous (by fun_prop) (clamp_mem hT)
  have hũu : ∀ z, ∀ s ∈ Icc (0 : ℝ) T, ũ z s = u z s := fun z s hs => by
    simp only [hũ, clamp_eq hs]
  have hũe : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, ũ z t = z + ∫ s in (0 : ℝ)..t, H s (ũ z s) := by
    intro z t ht
    have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    rw [hũu z t ht, (hu z).2 t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [hũu z s (hsub hs)]
  obtain ⟨Φ, Ψ, hΦ, hΨ, hmain⟩ := hF.flow_c2_cont h2 hT (u := ũ) fun z => ⟨hũc z, hũe z⟩
  have hsub : ∀ t ∈ Icc (0 : ℝ) T, uIcc (0 : ℝ) t ⊆ Icc 0 T := fun t ht => by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  refine ⟨Φ, Ψ, fun z => ⟨(hΦ z).1, fun t ht => ?_⟩,
    fun z => ⟨(hΨ z).1, fun t ht k => ?_, fun t ht k h => ?_, fun t ht k h => ?_⟩, fun t ht => ?_⟩
  · rw [(hΦ z).2.2 t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [hũu z s (hsub t ht hs)]
  · rw [(hΨ z).2.1 t ht k]
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [hũu z s (hsub t ht hs)]
  · rw [(hΨ z).2.2.1 t ht k h]
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [hũu z s (hsub t ht hs)]
  · refine ((hΨ z).2.2.2 t ht k h).congr fun s hs => ?_
    rw [uIoc_of_le ht.1] at hs
    simp only [hũu z s ⟨hs.1.le, hs.2.trans ht.2⟩]
  · have hfun : (fun z => ũ z t) = fun z => u z t := funext fun z => hũu z t ht
    have := hmain t ht
    rw [hfun] at this
    exact this

end KineticRiesz.Impl.Holtsmark
