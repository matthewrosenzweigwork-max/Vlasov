module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.RealVectorSpace
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.IsVlasovTwoTimeFlowOn
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Frozen.Shared.vlasovTStar
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Impl.LaneA.ForceC1

/-!
# Lane E checked helpers: `C¹` dependence of a flow on its initial point (linBackward#flowC1)

Route (PRD-13): no variational equation. Gronwall (derivative form) bounds the first difference
`Z(z+u) - Z(z)` by `e^{Lτ}‖u‖` and the second difference
`Z(z+u+w) - Z(z+u) - Z(z+w) + Z(z)` by `C₂‖u‖‖w‖`. A Hyers–Ulam doubling argument then turns
the almost-additive `Q(u) = Z(z+u) - Z(z)` into a continuous linear `Λ` with
`‖Q u - Λ u‖ ≤ (C₂/2)‖u‖²`, which is the Fréchet derivative. No time measurability is needed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology

namespace KineticRiesz.LaneE.FlowC1

section HyersUlam

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- Hyers–Ulam: an almost additive map with a linear bound is close to a continuous linear map. -/
theorem exists_clm_of_almost_additive (Q : E → F) {C K : ℝ}
    (hadd : ∀ u w, ‖Q (u + w) - Q u - Q w‖ ≤ C * ‖u‖ * ‖w‖) (hlin : ∀ u, ‖Q u‖ ≤ K * ‖u‖) :
    ∃ Λ : E →L[ℝ] F, (∀ u, ‖Λ u‖ ≤ K * ‖u‖) ∧ ∀ u, ‖Q u - Λ u‖ ≤ C / 2 * ‖u‖ ^ 2 := by
  set q : ℕ → E → F := fun n u => ((2 : ℝ) ^ n) • Q (((2 : ℝ) ^ n)⁻¹ • u) with hq
  have h2 : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  have hstep : ∀ u n, dist (q n u) (q (n + 1) u) ≤ C / 2 * ‖u‖ ^ 2 / 2 / 2 ^ n := by
    intro u n
    set x : E := ((2 : ℝ) ^ (n + 1))⁻¹ • u with hx
    have hxx : ((2 : ℝ) ^ n)⁻¹ • u = x + x := by
      rw [← two_smul ℝ x, hx, smul_smul]
      congr 1
      rw [pow_succ]
      field_simp
    have hqn1 : q (n + 1) u = ((2 : ℝ) ^ n) • (Q x + Q x) := by
      rw [hq]
      simp only
      rw [← hx, pow_succ, mul_smul, two_smul]
    rw [dist_eq_norm, hqn1, hq]
    simp only
    rw [hxx, ← smul_sub, norm_smul, Real.norm_of_nonneg (h2 n).le,
      show Q (x + x) - (Q x + Q x) = Q (x + x) - Q x - Q x by abel]
    have hnx : ‖x‖ = ‖u‖ / 2 ^ (n + 1) := by
      rw [hx, norm_smul, norm_inv, Real.norm_of_nonneg (h2 _).le, inv_mul_eq_div]
    calc (2 : ℝ) ^ n * ‖Q (x + x) - Q x - Q x‖ ≤ 2 ^ n * (C * ‖x‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hadd x x) (h2 n).le
      _ = C / 2 * ‖u‖ ^ 2 / 2 / 2 ^ n := by
          rw [hnx, pow_succ]
          field_simp
  have hcauchy : ∀ u, CauchySeq fun n => q n u := fun u => cauchySeq_of_le_geometric_two (hstep u)
  choose Λ0 hΛ0 using fun u => cauchySeq_tendsto_of_complete (hcauchy u)
  have hq0 : ∀ u, q 0 u = Q u := fun u => by simp [hq]
  have hbound : ∀ u n, ‖q n u‖ ≤ K * ‖u‖ := by
    intro u n
    rw [hq]
    simp only
    rw [norm_smul, Real.norm_of_nonneg (h2 n).le]
    calc (2 : ℝ) ^ n * ‖Q (((2 : ℝ) ^ n)⁻¹ • u)‖ ≤ 2 ^ n * (K * ‖((2 : ℝ) ^ n)⁻¹ • u‖) :=
          mul_le_mul_of_nonneg_left (hlin _) (h2 n).le
      _ = K * ‖u‖ := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (h2 n).le]
          field_simp
  have hΛb : ∀ u, ‖Λ0 u‖ ≤ K * ‖u‖ := fun u =>
    le_of_tendsto' ((continuous_norm.tendsto _).comp (hΛ0 u)) fun n => hbound u n
  have hΛadd : ∀ u w, Λ0 (u + w) = Λ0 u + Λ0 w := by
    intro u w
    have ht : Tendsto (fun n => q n (u + w) - q n u - q n w) atTop
        (𝓝 (Λ0 (u + w) - Λ0 u - Λ0 w)) := ((hΛ0 _).sub (hΛ0 u)).sub (hΛ0 w)
    have h0 : Tendsto (fun n => q n (u + w) - q n u - q n w) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun n : ℕ => C * ‖u‖ * ‖w‖ * ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul (C * ‖u‖ * ‖w‖)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
      rw [hq]
      simp only
      rw [smul_add, ← smul_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (h2 n).le]
      calc (2 : ℝ) ^ n * ‖Q (((2 : ℝ) ^ n)⁻¹ • u + ((2 : ℝ) ^ n)⁻¹ • w) -
            Q (((2 : ℝ) ^ n)⁻¹ • u) - Q (((2 : ℝ) ^ n)⁻¹ • w)‖
          ≤ 2 ^ n * (C * ‖((2 : ℝ) ^ n)⁻¹ • u‖ * ‖((2 : ℝ) ^ n)⁻¹ • w‖) :=
            mul_le_mul_of_nonneg_left (hadd _ _) (h2 n).le
        _ = C * ‖u‖ * ‖w‖ * ((1 : ℝ) / 2) ^ n := by
            rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg (h2 n).le, div_pow, one_pow]
            field_simp
    have := tendsto_nhds_unique ht h0
    rw [sub_sub, sub_eq_zero] at this
    exact this
  have hΛ0z : Λ0 0 = 0 := by
    have := hΛadd 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  let Λa : E →+ F := { toFun := Λ0, map_zero' := hΛ0z, map_add' := hΛadd }
  have hcont : Continuous Λa := AddMonoidHomClass.continuous_of_bound Λa K hΛb
  refine ⟨Λa.toRealLinearMap hcont, fun u => hΛb u, fun u => ?_⟩
  rw [AddMonoidHom.coe_toRealLinearMap, ← dist_eq_norm, ← hq0 u]
  exact dist_le_of_le_geometric_two_of_tendsto₀ (hstep u) (hΛ0 u)

end HyersUlam

theorem gronwallBound_zero_le {L ε x : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) :
    gronwallBound 0 L ε x ≤ ε * x * Real.exp (L * x) := by
  rcases hL.eq_or_lt with h | h
  · subst h
    simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 h.ne']
    simp only [zero_mul, zero_add]
    have h1 : Real.exp (L * x) - 1 ≤ L * x * Real.exp (L * x) := by
      have := Real.add_one_le_exp (-(L * x))
      have he := Real.exp_pos (L * x)
      have : Real.exp (L * x) * (1 - L * x) ≤ Real.exp (L * x) * Real.exp (-(L * x)) :=
        mul_le_mul_of_nonneg_left (by linarith) he.le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      nlinarith
    calc ε / L * (Real.exp (L * x) - 1) ≤ ε / L * (L * x * Real.exp (L * x)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hε h.le)
      _ = ε * x * Real.exp (L * x) := by field_simp

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {V : ℝ → E → E} {DV : ℝ → E → E →L[ℝ] E} {L M : ℝ} {Z : ℝ → E → E}

theorem field_lip (hV : ∀ r ∈ Icc a b, ∀ p, HasFDerivAt (V r) (DV r p) p)
    (hDV : ∀ r ∈ Icc a b, ∀ p, ‖DV r p‖ ≤ L) {r : ℝ} (hr : r ∈ Icc a b) (p q : E) :
    ‖V r p - V r q‖ ≤ L * ‖p - q‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hV r hr x).hasFDerivWithinAt) (fun x _ => hDV r hr x) trivial trivial

theorem field_second (hV : ∀ r ∈ Icc a b, ∀ p, HasFDerivAt (V r) (DV r p) p)
    (hDVl : ∀ r ∈ Icc a b, ∀ p q, ‖DV r p - DV r q‖ ≤ M * ‖p - q‖) {r : ℝ} (hr : r ∈ Icc a b)
    (p x y : E) : ‖V r (p + x + y) - V r (p + x) - V r (p + y) + V r p‖ ≤ M * ‖x‖ * ‖y‖ := by
  have hg : ∀ q ∈ (univ : Set E), HasFDerivWithinAt (fun q => V r (q + x) - V r q)
      (DV r (q + x) - DV r q) univ q := fun q _ =>
    (((hV r hr (q + x)).comp q ((hasFDerivAt_id q).add_const x)).sub (hV r hr q)).hasFDerivWithinAt
      |>.congr_fderiv (by simp)
  have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hg
    (fun q _ => by simpa using hDVl r hr (q + x) q) (mem_univ p) (mem_univ (p + y))
  rw [add_sub_cancel_left] at this
  calc ‖V r (p + x + y) - V r (p + x) - V r (p + y) + V r p‖
      = ‖V r (p + y + x) - V r (p + y) - (V r (p + x) - V r p)‖ := by
        rw [add_right_comm p x y]; congr 1; abel
    _ ≤ M * ‖x‖ * ‖y‖ := this

variable (hV : ∀ r ∈ Icc a b, ∀ p, HasFDerivAt (V r) (DV r p) p)
  (hDV : ∀ r ∈ Icc a b, ∀ p, ‖DV r p‖ ≤ L)
  (hZ : ∀ z, ∀ r ∈ Icc a b, HasDerivWithinAt (fun r => Z r z) (V r (Z r z)) (Icc a b) r)
include hV hDV hZ

theorem flow_lip (hZ0 : ∀ z, Z a z = z) (z z' : E) {r : ℝ} (hr : r ∈ Icc a b) :
    ‖Z r z - Z r z'‖ ≤ ‖z - z'‖ * Real.exp (L * (r - a)) := by
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun r => Z r z - Z r z')
    (f' := fun r => V r (Z r z) - V r (Z r z')) (δ := ‖z - z'‖) (K := L) (ε := 0)
    (fun x hx => ((hZ z x hx).sub (hZ z' x hx)).continuousWithinAt)
    (fun x hx => ((hZ z x (Ico_subset_Icc_self hx)).sub (hZ z' x (Ico_subset_Icc_self hx))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx))
    (by simp [hZ0])
    (fun x hx => by simpa using field_lip hV hDV (Ico_subset_Icc_self hx) (Z x z) (Z x z')) r hr
  simpa [gronwallBound_ε0] using this

theorem flow_second (hZ0 : ∀ z, Z a z = z) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hDVl : ∀ r ∈ Icc a b, ∀ p q, ‖DV r p - DV r q‖ ≤ M * ‖p - q‖) (z u w : E) {r : ℝ}
    (hr : r ∈ Icc a b) :
    ‖Z r (z + u + w) - Z r (z + u) - Z r (z + w) + Z r z‖ ≤
      M * Real.exp (L * (b - a)) ^ 2 * ‖u‖ * ‖w‖ * ((r - a) * Real.exp (L * (r - a))) := by
  set K := Real.exp (L * (b - a)) with hK
  have hKl : ∀ x ∈ Icc a b, Real.exp (L * (x - a)) ≤ K := fun x hx =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hL)
  set ε := M * K ^ 2 * ‖u‖ * ‖w‖ with hε
  have hε0 : 0 ≤ ε := by positivity
  have key := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun r => Z r (z + u + w) - Z r (z + u) - Z r (z + w) + Z r z)
    (f' := fun r => V r (Z r (z + u + w)) - V r (Z r (z + u)) - V r (Z r (z + w)) + V r (Z r z))
    (δ := 0) (K := L) (ε := ε)
    (fun x hx => ((((hZ _ x hx).sub (hZ _ x hx)).sub (hZ _ x hx)).add (hZ _ x hx)).continuousWithinAt)
    (fun x hx => ((((hZ _ x (Ico_subset_Icc_self hx)).sub (hZ _ x (Ico_subset_Icc_self hx))).sub
      (hZ _ x (Ico_subset_Icc_self hx))).add (hZ _ x (Ico_subset_Icc_self hx))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx))
    (by simp [hZ0])
    (fun x hx => by
      have hx' := Ico_subset_Icc_self hx
      set Z0 := Z x z
      set X := Z x (z + u) - Z0
      set Y := Z x (z + w) - Z0
      set S := Z x (z + u + w) - Z x (z + u) - Z x (z + w) + Z0
      have h1 : Z x (z + u + w) = Z0 + X + Y + S := by simp only [X, Y, S]; abel
      have h2 : Z x (z + u) = Z0 + X := by simp only [X]; abel
      have h3 : Z x (z + w) = Z0 + Y := by simp only [Y]; abel
      have hX : ‖X‖ ≤ ‖u‖ * K := by
        have := flow_lip hV hDV hZ hZ0 (z + u) z hx'
        rw [add_sub_cancel_left] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hKl x hx') (norm_nonneg _))
      have hY : ‖Y‖ ≤ ‖w‖ * K := by
        have := flow_lip hV hDV hZ hZ0 (z + w) z hx'
        rw [add_sub_cancel_left] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hKl x hx') (norm_nonneg _))
      show ‖V x (Z x (z + u + w)) - V x (Z x (z + u)) - V x (Z x (z + w)) + V x Z0‖ ≤ L * ‖S‖ + ε
      rw [h1, h2, h3]
      have e : V x (Z0 + X + Y + S) - V x (Z0 + X) - V x (Z0 + Y) + V x Z0 =
          (V x (Z0 + X + Y + S) - V x (Z0 + X + Y)) +
            (V x (Z0 + X + Y) - V x (Z0 + X) - V x (Z0 + Y) + V x Z0) := by abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa using field_lip hV hDV hx' (Z0 + X + Y + S) (Z0 + X + Y)
      · refine (field_second hV hDVl hx' Z0 X Y).trans ?_
        rw [hε]
        calc M * ‖X‖ * ‖Y‖ ≤ M * (‖u‖ * K) * (‖w‖ * K) := by gcongr
          _ = M * K ^ 2 * ‖u‖ * ‖w‖ := by ring) r hr
  refine key.trans ?_
  have := gronwallBound_zero_le hL hε0 (x := r - a)
  calc gronwallBound 0 L ε (r - a) ≤ ε * (r - a) * Real.exp (L * (r - a)) := this
    _ = _ := by rw [hε]; ring

/-- The flow map at time `b` is `C¹`, with `‖D Z_b‖ ≤ e^{L(b-a)}` and `D Z_b` Lipschitz. -/
theorem flow_contDiff [CompleteSpace E] (hab : a ≤ b) (hZ0 : ∀ z, Z a z = z) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hDVl : ∀ r ∈ Icc a b, ∀ p q, ‖DV r p - DV r q‖ ≤ M * ‖p - q‖) :
    ContDiff ℝ 1 (Z b) ∧ (∀ z, ‖fderiv ℝ (Z b) z‖ ≤ Real.exp (L * (b - a))) ∧
      ∀ z z', ‖fderiv ℝ (Z b) z - fderiv ℝ (Z b) z'‖ ≤
        M * Real.exp (L * (b - a)) ^ 2 * ((b - a) * Real.exp (L * (b - a))) * ‖z - z'‖ := by
  set K := Real.exp (L * (b - a)) with hK
  set C₂ := M * K ^ 2 * ((b - a) * K) with hC₂
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  have hC₂0 : 0 ≤ C₂ := by have := sub_nonneg.2 hab; positivity
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hsec : ∀ z u w, ‖Z b (z + u + w) - Z b (z + u) - Z b (z + w) + Z b z‖ ≤ C₂ * ‖u‖ * ‖w‖ :=
    fun z u w => by
      have := flow_second hV hDV hZ hZ0 hL hM hDVl z u w hb
      calc _ ≤ _ := this
        _ = C₂ * ‖u‖ * ‖w‖ := by rw [hC₂]; ring
  have hQ : ∀ z, ∃ Λ : E →L[ℝ] E, (∀ u, ‖Λ u‖ ≤ K * ‖u‖) ∧
      ∀ u, ‖(Z b (z + u) - Z b z) - Λ u‖ ≤ C₂ / 2 * ‖u‖ ^ 2 := by
    intro z
    refine exists_clm_of_almost_additive (fun u => Z b (z + u) - Z b z) (fun u w => ?_) (fun u => ?_)
    · have e : Z b (z + (u + w)) - Z b z - (Z b (z + u) - Z b z) - (Z b (z + w) - Z b z) =
          Z b (z + u + w) - Z b (z + u) - Z b (z + w) + Z b z := by rw [add_assoc]; abel
      rw [e]; exact hsec z u w
    · have := flow_lip hV hDV hZ hZ0 (z + u) z hb
      rw [add_sub_cancel_left] at this
      simpa [mul_comm] using this
  choose Λ hΛb hΛq using hQ
  have hder : ∀ z, HasFDerivAt (Z b) (Λ z) z := by
    intro z
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hpos : 0 < C₂ / 2 + 1 := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hc hpos)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    refine (hΛq z h).trans ?_
    have : C₂ / 2 * ‖h‖ ≤ c := by
      have h1 : C₂ / 2 * ‖h‖ ≤ (C₂ / 2 + 1) * ‖h‖ := by nlinarith [norm_nonneg h]
      have h2 : (C₂ / 2 + 1) * ‖h‖ ≤ c := by
        rw [lt_div_iff₀ hpos] at hh; linarith
      linarith
    calc C₂ / 2 * ‖h‖ ^ 2 = (C₂ / 2 * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hfd : ∀ z, fderiv ℝ (Z b) z = Λ z := fun z => (hder z).fderiv
  have hnorm : ∀ z, ‖fderiv ℝ (Z b) z‖ ≤ K := fun z => by
    rw [hfd]; exact ContinuousLinearMap.opNorm_le_bound _ hK0 (hΛb z)
  have hlip : ∀ z z', ‖fderiv ℝ (Z b) z - fderiv ℝ (Z b) z'‖ ≤ C₂ * ‖z - z'‖ := by
    intro z z'
    rw [hfd, hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    set w := z' - z with hw
    have hz' : z' = z + w := by rw [hw]; abel
    -- for every `t > 0`: `t ‖(Λ z - Λ z') u‖ ≤ C₂ t ‖u‖ ‖w‖ + C₂ t² ‖u‖²`
    have ht : ∀ t : ℝ, 0 < t → ‖(Λ z - Λ z') u‖ ≤ C₂ * ‖u‖ * ‖w‖ + C₂ * t * ‖u‖ ^ 2 := by
      intro t htp
      have e : (Λ z - Λ z') (t • u) =
          -((Z b (z + t • u) - Z b z) - Λ z (t • u)) +
            ((Z b (z' + t • u) - Z b z') - Λ z' (t • u)) -
            (Z b (z + t • u + w) - Z b (z + t • u) - Z b (z + w) + Z b z) := by
        rw [sub_apply, hz', add_right_comm z w (t • u)]
        abel
      have hb1 := hΛq z (t • u)
      have hb2 := hΛq z' (t • u)
      have hb3 := hsec z (t • u) w
      rw [norm_smul, Real.norm_of_nonneg htp.le] at hb1 hb2 hb3
      have hmain : t * ‖(Λ z - Λ z') u‖ ≤ t * (C₂ * ‖u‖ * ‖w‖ + C₂ * t * ‖u‖ ^ 2) := by
        rw [← Real.norm_of_nonneg htp.le, ← norm_smul, ← map_smul, e, Real.norm_of_nonneg htp.le]
        have n1 := norm_sub_le (-((Z b (z + t • u) - Z b z) - Λ z (t • u)) +
            ((Z b (z' + t • u) - Z b z') - Λ z' (t • u)))
          (Z b (z + t • u + w) - Z b (z + t • u) - Z b (z + w) + Z b z)
        have n2 := norm_add_le (-((Z b (z + t • u) - Z b z) - Λ z (t • u)))
          ((Z b (z' + t • u) - Z b z') - Λ z' (t • u))
        rw [norm_neg] at n2
        rw [mul_pow] at hb1 hb2
        nlinarith [hb1, hb2, hb3, n1, n2]
      exact le_of_mul_le_mul_left hmain htp
    by_contra hcon
    push Not at hcon
    set gap := ‖(Λ z - Λ z') u‖ - C₂ * ‖z - z'‖ * ‖u‖ with hgap
    have hgap0 : 0 < gap := by rw [hgap]; linarith
    have hww : ‖w‖ = ‖z - z'‖ := by rw [hw, norm_sub_rev]
    have hden : 0 < C₂ * ‖u‖ ^ 2 + 1 := by positivity
    have := ht (gap / (C₂ * ‖u‖ ^ 2 + 1)) (div_pos hgap0 hden)
    have h3 : C₂ * (gap / (C₂ * ‖u‖ ^ 2 + 1)) * ‖u‖ ^ 2 < gap := by
      rw [show C₂ * (gap / (C₂ * ‖u‖ ^ 2 + 1)) * ‖u‖ ^ 2 =
        gap * (C₂ * ‖u‖ ^ 2 / (C₂ * ‖u‖ ^ 2 + 1)) by field_simp]
      have : C₂ * ‖u‖ ^ 2 / (C₂ * ‖u‖ ^ 2 + 1) < 1 := by
        rw [div_lt_one hden]; linarith
      nlinarith
    rw [hww] at this
    linarith
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun z => (hder z).differentiableAt, ?_⟩, hnorm, fun z z' => ?_⟩
  · exact (LipschitzWith.of_dist_le_mul (K := ⟨C₂, hC₂0⟩) fun z z' => by
      rw [dist_eq_norm, dist_eq_norm]; exact hlip z z').continuous
  · exact hlip z z'

theorem flow_growth (hZ0 : ∀ z, Z a z = z) (hL : 0 ≤ L) {B : ℝ} (hB : 0 ≤ B)
    (hV0 : ∀ r ∈ Icc a b, ‖V r 0‖ ≤ B) (z : E) {r : ℝ} (hr : r ∈ Icc a b) :
    ‖Z r z‖ ≤ Real.exp (L * (r - a)) * ‖z‖ + B * (r - a) * Real.exp (L * (r - a)) := by
  have h0 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun r => Z r 0)
    (f' := fun r => V r (Z r 0)) (δ := 0) (K := L) (ε := B)
    (fun x hx => (hZ 0 x hx).continuousWithinAt)
    (fun x hx => (hZ 0 x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx))
    (by simp [hZ0])
    (fun x hx => by
      have := field_lip hV hDV (Ico_subset_Icc_self hx) (Z x 0) 0
      have h2 := hV0 x (Ico_subset_Icc_self hx)
      rw [sub_zero] at this
      calc ‖V x (Z x 0)‖ ≤ ‖V x (Z x 0) - V x 0‖ + ‖V x 0‖ := norm_le_norm_sub_add _ _
        _ ≤ L * ‖Z x 0‖ + B := add_le_add this h2) r hr
  have h1 := flow_lip hV hDV hZ hZ0 z 0 hr
  rw [sub_zero] at h1
  calc ‖Z r z‖ ≤ ‖Z r z - Z r 0‖ + ‖Z r 0‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖z‖ * Real.exp (L * (r - a)) + B * (r - a) * Real.exp (L * (r - a)) :=
        add_le_add h1 (h0.trans (gronwallBound_zero_le hL hB))
    _ = _ := by ring

end Flow

section TwoSided

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- All four flow properties on `[a,b]`, forward, with constants in terms of `τ ≥ b - a`. -/
theorem flow_props_fwd {a b τ : ℝ} {V : ℝ → E → E} {DV : ℝ → E → E →L[ℝ] E} {L M B : ℝ}
    {Z : ℝ → E → E} (hab : a ≤ b) (hτ : b - a ≤ τ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hV : ∀ r ∈ Icc a b, ∀ p, HasFDerivAt (V r) (DV r p) p)
    (hDV : ∀ r ∈ Icc a b, ∀ p, ‖DV r p‖ ≤ L)
    (hDVl : ∀ r ∈ Icc a b, ∀ p q, ‖DV r p - DV r q‖ ≤ M * ‖p - q‖)
    (hV0 : ∀ r ∈ Icc a b, ‖V r 0‖ ≤ B)
    (hZ : ∀ z, ∀ r ∈ Icc a b, HasDerivWithinAt (fun r => Z r z) (V r (Z r z)) (Icc a b) r)
    (hZ0 : ∀ z, Z a z = z) :
    ContDiff ℝ 1 (Z b) ∧ (∀ z, ‖fderiv ℝ (Z b) z‖ ≤ Real.exp (L * τ)) ∧
      (∀ z z', ‖fderiv ℝ (Z b) z - fderiv ℝ (Z b) z'‖ ≤
        M * Real.exp (L * τ) ^ 2 * (τ * Real.exp (L * τ)) * ‖z - z'‖) ∧
      ∀ z, ‖Z b z‖ ≤ Real.exp (L * τ) * ‖z‖ + B * τ * Real.exp (L * τ) := by
  obtain ⟨h1, h2, h3⟩ := flow_contDiff hV hDV hZ hab hZ0 hL hM hDVl
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hK : Real.exp (L * (b - a)) ≤ Real.exp (L * τ) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτ hL)
  have hK0 : 0 ≤ Real.exp (L * (b - a)) := (Real.exp_pos _).le
  have hτ0 : 0 ≤ τ := hba.trans hτ
  have hBτ : 0 ≤ B * τ := mul_nonneg hB hτ0
  refine ⟨h1, fun z => (h2 z).trans hK, fun z z' => (h3 z z').trans ?_, fun z => ?_⟩
  · gcongr
  · refine (flow_growth hV hDV hZ hZ0 hL hB hV0 z (right_mem_Icc.2 hab)).trans ?_
    gcongr

/-- Two-sided version on `[0,T]`: a flow from base `a`, evaluated at `b`, in either time order. -/
theorem flow_props {T a b : ℝ} {V : ℝ → E → E} {DV : ℝ → E → E →L[ℝ] E} {L M B : ℝ}
    {Z : ℝ → E → E} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hL : 0 ≤ L) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hV : ∀ r ∈ Icc 0 T, ∀ p, HasFDerivAt (V r) (DV r p) p)
    (hDV : ∀ r ∈ Icc 0 T, ∀ p, ‖DV r p‖ ≤ L)
    (hDVl : ∀ r ∈ Icc 0 T, ∀ p q, ‖DV r p - DV r q‖ ≤ M * ‖p - q‖)
    (hV0 : ∀ r ∈ Icc 0 T, ‖V r 0‖ ≤ B)
    (hZ : ∀ z, ∀ r ∈ Icc 0 T, HasDerivWithinAt (fun r => Z r z) (V r (Z r z)) (Icc 0 T) r)
    (hZ0 : ∀ z, Z a z = z) :
    ContDiff ℝ 1 (Z b) ∧ (∀ z, ‖fderiv ℝ (Z b) z‖ ≤ Real.exp (L * T)) ∧
      (∀ z z', ‖fderiv ℝ (Z b) z - fderiv ℝ (Z b) z'‖ ≤
        M * Real.exp (L * T) ^ 2 * (T * Real.exp (L * T)) * ‖z - z'‖) ∧
      ∀ z, ‖Z b z‖ ≤ Real.exp (L * T) * ‖z‖ + B * T * Real.exp (L * T) := by
  rcases le_total a b with hab | hba
  · have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2
    exact flow_props_fwd hab (by linarith [ha.1, hb.2]) hL hM hB
      (fun r hr => hV r (hsub hr)) (fun r hr => hDV r (hsub hr)) (fun r hr => hDVl r (hsub hr))
      (fun r hr => hV0 r (hsub hr))
      (fun z r hr => (hZ z r (hsub hr)).mono hsub) hZ0
  · -- time reflection `r ↦ -r` on `[-a, -b]`
    have hmaps : MapsTo (fun r : ℝ => -r) (Icc (-a) (-b)) (Icc 0 T) := fun r hr =>
      ⟨by linarith [hr.2, hb.1], by linarith [hr.1, ha.2]⟩
    have hneg : ∀ r ∈ Icc (-a) (-b), -r ∈ Icc 0 T := fun r hr => hmaps hr
    have := flow_props_fwd (a := -a) (b := -b) (τ := T) (V := fun r p => -V (-r) p)
      (DV := fun r p => -DV (-r) p) (Z := fun r z => Z (-r) z) (B := B)
      (neg_le_neg hba) (by linarith [ha.2, hb.1]) hL hM hB
      (fun r hr p => (hV (-r) (hneg r hr) p).neg)
      (fun r hr p => by simpa using hDV (-r) (hneg r hr) p)
      (fun r hr p q => by
        rw [neg_sub_neg, norm_sub_rev]; exact hDVl (-r) (hneg r hr) p q)
      (fun r hr => by simpa using hV0 (-r) (hneg r hr))
      (fun z r hr => by
        have h := (hZ z (-r) (hneg r hr)).scomp r (hasDerivWithinAt_neg r (Icc (-a) (-b))) hmaps
        simpa [Function.comp_def] using h)
      (fun z => by simpa using hZ0 z)
    simpa using this

end TwoSided

end KineticRiesz.LaneE.FlowC1

namespace KineticRiesz.LaneE

open MeasureTheory
open scoped ENNReal NNReal
open KineticRiesz.LaneE.FlowC1

/-- The characteristic field `(x, v) ↦ (v, F x)` and its derivative. -/
theorem charField_hasFDerivAt {d : ℕ} {F : Pos d → Pos d} (hF : Differentiable ℝ F) (p : Phase d) :
    HasFDerivAt (fun p : Phase d => (p.2, F p.1))
      ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
        ((fderiv ℝ F p.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))) p :=
  hasFDerivAt_snd.prodMk ((hF p.1).hasFDerivAt.comp p hasFDerivAt_fst)

theorem charField_deriv_norm {d : ℕ} (A : Pos d →L[ℝ] Pos d) {C : ℝ} (hA : ‖A‖ ≤ C) :
    ‖(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
      (A.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))‖ ≤ max 1 C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left zero_le_one) fun h => ?_
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', Function.comp_apply, Prod.norm_def]
  refine max_le ?_ ?_
  · exact (norm_snd_le h).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · calc ‖A h.1‖ ≤ ‖A‖ * ‖h.1‖ := A.le_opNorm _
      _ ≤ max 1 C * ‖h‖ := mul_le_mul (hA.trans (le_max_right _ _)) (norm_fst_le h)
          (norm_nonneg _) (le_max_of_le_left zero_le_one)

theorem charField_deriv_sub {d : ℕ} (A A' : Pos d →L[ℝ] Pos d) :
    ‖(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
        (A.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) -
      (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
        (A'.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))‖ ≤ ‖A - A'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  simp only [sub_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst',
    Function.comp_apply, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
  refine max_le (by positivity) ?_
  rw [← sub_apply]
  exact ((A - A').le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le h) (norm_nonneg _))

/-- linBackward#flowC1 (l.3255-3256): `z ↦ Z_{b,a}(z)` is `C¹` with `‖D_z Z_{b,a}‖ ≤ C`, `D_z Z_{b,a}`
`C`-Lipschitz and `|Z_{b,a}(z)| ≤ C(1+|z|)`, uniformly in `a, b ∈ [0,T]`. -/
theorem linBackward_flowC1 {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) :
    ∃ C : ℝ, ∀ a b : Icc (0 : ℝ) T,
      ContDiff ℝ 1 (Zf b a) ∧
      (∀ z, ‖fderiv ℝ (Zf b a) z‖ ≤ C) ∧
      (∀ z z', ‖fderiv ℝ (Zf b a) z - fderiv ℝ (Zf b a) z'‖ ≤ C * ‖z - z'‖) ∧
      ∀ z, ‖Zf b a z‖ ≤ C * (1 + ‖z‖) := by
  obtain ⟨C₀, hC₀⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  set F : ℝ → Pos d → Pos d := fun r => vlasovForce K (f r) with hFdef
  set V : ℝ → Phase d → Phase d := fun r p => (p.2, F r p.1) with hVdef
  set DV : ℝ → Phase d → Phase d →L[ℝ] Phase d := fun r p =>
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
      ((fderiv ℝ (F r) p.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) with hDVdef
  set L : ℝ := max 1 (C₀ : ℝ) with hLdef
  have hL : 0 ≤ L := le_max_of_le_left zero_le_one
  have hC0 : (0 : ℝ) ≤ C₀ := C₀.2
  have hV : ∀ r ∈ Icc (0 : ℝ) T, ∀ p, HasFDerivAt (V r) (DV r p) p := fun r hr p =>
    charField_hasFDerivAt ((hC₀ r hr).1.differentiable one_ne_zero) p
  have hDV : ∀ r ∈ Icc (0 : ℝ) T, ∀ p, ‖DV r p‖ ≤ L := fun r hr p =>
    charField_deriv_norm _ ((hC₀ r hr).2.1 p.1).2
  have hDVl : ∀ r ∈ Icc (0 : ℝ) T, ∀ p q, ‖DV r p - DV r q‖ ≤ (C₀ : ℝ) * ‖p - q‖ := by
    intro r hr p q
    refine (charField_deriv_sub _ _).trans ?_
    have := (hC₀ r hr).2.2.dist_le_mul p.1 q.1
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by simpa using norm_fst_le (p - q)) hC0)
  have hV0 : ∀ r ∈ Icc (0 : ℝ) T, ‖V r 0‖ ≤ C₀ := fun r hr => by
    simp only [hVdef, Prod.snd_zero, Prod.fst_zero, Prod.norm_def, norm_zero]
    exact max_le hC0 ((hC₀ r hr).2.1 0).1
  have hT0 : (0 : ℝ) ≤ T := T.2
  set KT := Real.exp (L * T) with hKT
  have hKT0 : 0 ≤ KT := (Real.exp_pos _).le
  refine ⟨KT + C₀ * KT ^ 2 * (T * KT) + C₀ * T * KT, fun a b => ?_⟩
  set Z : ℝ → Phase d → Phase d := fun r z => Zf (projIcc (0 : ℝ) T T.2 r) a z with hZdef
  have hp : ∀ r (hr : r ∈ Icc (0 : ℝ) T), projIcc (0 : ℝ) T T.2 r = ⟨r, hr⟩ := fun r hr =>
    projIcc_of_mem T.2 hr
  have hpa : ∀ c : Icc (0 : ℝ) T, projIcc (0 : ℝ) T T.2 c = c := fun c => projIcc_val T.2 c
  have hZd : ∀ z, ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r => Z r z) (V r (Z r z)) (Icc 0 T) r := by
    intro z r hr
    have h := (hZ a z).2 ⟨r, hr⟩
    have e : Z r z = Zf ⟨r, hr⟩ a z := by simp only [hZdef]; rw [hp r hr]
    rw [show V r (Z r z) = ((Zf ⟨r, hr⟩ a z).2, vlasovForce K (f r) (Zf ⟨r, hr⟩ a z).1) by
      rw [e]]
    exact h
  have hZ0 : ∀ z, Z a z = z := fun z => by simp only [hZdef]; rw [hpa a]; exact (hZ a z).1
  have hZb : Zf b a = Z b := funext fun z => by simp only [hZdef]; rw [hpa b]
  obtain ⟨h1, h2, h3, h4⟩ := flow_props a.2 b.2 hL hC0 hC0 hV hDV hDVl hV0 hZd hZ0
  rw [hZb]
  have hA : 0 ≤ (C₀ : ℝ) * KT ^ 2 * (T * KT) := by positivity
  have hB : 0 ≤ (C₀ : ℝ) * T * KT := by positivity
  refine ⟨h1, fun z => (h2 z).trans (by linarith), fun z z' => (h3 z z').trans ?_, fun z => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · refine (h4 z).trans ?_
    have hz := norm_nonneg z
    nlinarith

end KineticRiesz.LaneE
