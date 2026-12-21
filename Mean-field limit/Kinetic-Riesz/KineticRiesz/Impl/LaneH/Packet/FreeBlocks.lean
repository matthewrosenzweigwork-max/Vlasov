module

public import KineticRiesz.Impl.LaneH.Packet.FreeFlow

/-! # Lane H checked helper: lem:packet P28 (c) (block decomposition of the free integrand; source l.7633-7646)
Author: worker-H (Claude Sonnet 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12...), node P28 (free computation), part (c). Source: "For equal signs the
truncated expectation vanishes by rotation invariance. For opposite signs, up to simultaneous change of sign,
`z = 2((1+t)e₁+(1-t)e₂)+O(r(1+t))`, `v = 2(e₁-e₂)+O(r)` ... The signs are opposite with probability 1/2."
* `truncKer s η = 1_{|x|>η} F_s` and `noiseW r`, `noiseE r J`: the weight and expectation of `J(ξ-ξ', ζ-ζ')` under four independent noises of
  radius `r` (all densities explicit; no measure-valued interface);
* `noiseE_iso`, `noiseE_swap`, `noiseE_neg`: invariance under linear isometries; the coordinate swap `S` (a reflection with `B(Sv,Sw) = -B(v,w)`
  and `K_η(Sz) = S K_η(z)`) gives the vanishing of the equal-sign blocks (the source's rotation by `π/2` works equally, the swap is the isometry
  already used in the datum symmetry); `noise_neg` and oddness of `K_η` give equality of the two opposite blocks;
* `freePair`, `noiseWsh`, `datum_mul_datum`, `integral_freePair_block`, `integral_freePair_datum`: the four sign blocks of `datum ⊗ datum`
  (translation by `(σ(e₁+e₂), σ(e₁-e₂))`; `integral_comp_four`), each an explicit `noiseE` of `blockF`;
* `integral_freeDens_pair`: `densMeas (freeDens) ⊗ densMeas (freeDens)` is `densMeas datum ⊗ densMeas datum` pushed forward by the shear (P28 (b));
* `freeIntegrand_eq` (**P28 (c)**): for `0 < r ≤ 1/2`, `t ≥ 0`, the free integrand
  `E_{densMeas f_t} B(V, F_s(X)) = ¼ E[B(2q + b, F_s(z₀(t) + a + t b))]` (`η < 1` makes the truncation inactive since `|z| ≥ 1 + t`, `one_add_le_norm_block`).
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Metric Filter Topology KineticRiesz

variable {d : ℕ}

/-- The truncated Riesz kernel `K_η = 1_{|x|>η} F_s`. -/
@[expose] noncomputable def truncKer (s η : ℝ) : Pos d → Pos d := {y : Pos d | η < ‖y‖}.indicator (rieszForce s)

theorem truncKer_neg (s η : ℝ) (z : Pos d) : truncKer s η (-z) = -truncKer s η z := truncK_neg s η z

theorem measurable_truncKer (s η : ℝ) : Measurable (truncKer (d := d) s η) := measurable_truncK s η

theorem truncKer_iso (O : Pos d ≃ₗᵢ[ℝ] Pos d) (s η : ℝ) (z : Pos d) :
    truncKer s η (O z) = O (truncKer s η z) := by
  unfold truncKer
  by_cases hz : η < ‖z‖
  · rw [indicator_of_mem (show O z ∈ {y : Pos d | η < ‖y‖} by
      show η < ‖O z‖; rwa [LinearIsometryEquiv.norm_map]),
      indicator_of_mem (show z ∈ {y : Pos d | η < ‖y‖} from hz)]
    simp only [rieszForce, LinearIsometryEquiv.norm_map, map_smul]
  · rw [indicator_of_notMem (show O z ∉ {y : Pos d | η < ‖y‖} by
      show ¬ η < ‖O z‖; rwa [LinearIsometryEquiv.norm_map]),
      indicator_of_notMem (show z ∉ {y : Pos d | η < ‖y‖} from hz), map_zero]

theorem packetB_swap (hd : 2 ≤ d) (v w : Pos d) :
    packetB hd (swapIso hd v) (swapIso hd w) = -packetB hd v w := by
  rw [packetB_apply, packetB_apply]
  simp only [swapIso_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- Product of the two independent noise densities of one particle `(ξ, ζ)`. -/
@[expose] noncomputable def noiseW2 (r : ℝ) (z : Phase d) : ℝ := noise r z.1 * noise r z.2

/-- Product weight of the four independent noises `((ξ, ζ), (ξ', ζ'))`. -/
@[expose] noncomputable def noiseW (r : ℝ) (w : Phase d × Phase d) : ℝ := noiseW2 r w.1 * noiseW2 r w.2

theorem noiseW2_nonneg {r : ℝ} (hr : 0 < r) (z : Phase d) : 0 ≤ noiseW2 r z :=
  mul_nonneg (noise_nonneg hr _) (noise_nonneg hr _)

theorem noiseW_nonneg {r : ℝ} (hr : 0 < r) (w : Phase d × Phase d) : 0 ≤ noiseW r w :=
  mul_nonneg (noiseW2_nonneg hr _) (noiseW2_nonneg hr _)

theorem integrable_noiseW2 {r : ℝ} (hr : 0 < r) : Integrable (noiseW2 (d := d) r) :=
  (integrable_noise hr).mul_prod (integrable_noise hr)

theorem integrable_noiseW {r : ℝ} (hr : 0 < r) : Integrable (noiseW (d := d) r) :=
  (integrable_noiseW2 hr).mul_prod (integrable_noiseW2 hr)

theorem integral_noiseW2 {r : ℝ} (hr : 0 < r) : ∫ z, noiseW2 (d := d) r z = 1 := by
  unfold noiseW2
  rw [show (volume : Measure (Phase d)) = volume.prod volume from rfl, integral_prod_mul
    (fun x => noise r x) (fun v => noise r v), integral_noise hr, one_mul]

theorem integral_noiseW {r : ℝ} (hr : 0 < r) : ∫ w, noiseW (d := d) r w = 1 := by
  unfold noiseW
  rw [show (volume : Measure (Phase d × Phase d)) = volume.prod volume from rfl, integral_prod_mul
    (fun z => noiseW2 r z) (fun z => noiseW2 r z), integral_noiseW2 hr, one_mul]

theorem norm_le_of_noiseW_ne_zero {r : ℝ} (hr : 0 < r) {w : Phase d × Phase d} (hw : noiseW r w ≠ 0) :
    ‖w.1.1‖ ≤ r ∧ ‖w.1.2‖ ≤ r ∧ ‖w.2.1‖ ≤ r ∧ ‖w.2.2‖ ≤ r := by
  have key : ∀ x : Pos d, noise r x ≠ 0 → ‖x‖ ≤ r := fun x hx => by
    by_contra h
    exact hx (noise_eq_zero hr (not_le.1 h))
  unfold noiseW noiseW2 at hw
  simp only [ne_eq, mul_eq_zero, not_or] at hw
  exact ⟨key _ hw.1.1, key _ hw.1.2, key _ hw.2.1, key _ hw.2.2⟩

theorem noiseW_neg {r : ℝ} (w : Phase d × Phase d) : noiseW r (-w) = noiseW r w := by
  simp [noiseW, noiseW2, noise_neg]

theorem noiseW_iso {r : ℝ} (O : Pos d ≃ₗᵢ[ℝ] Pos d) (w : Phase d × Phase d) :
    noiseW r ((O w.1.1, O w.1.2), (O w.2.1, O w.2.2)) = noiseW r w := by
  simp [noiseW, noiseW2, noise_isometry]

/-- Expectation of `J(ξ-ξ', ζ-ζ')` under four independent noises of radius `r`. -/
@[expose] noncomputable def noiseE (r : ℝ) (J : Pos d → Pos d → ℝ) : ℝ :=
  ∫ w : Phase d × Phase d, J (w.1.1 - w.2.1) (w.1.2 - w.2.2) * noiseW r w

theorem noiseE_iso (r : ℝ) (O : Pos d ≃ₗᵢ[ℝ] Pos d) (J : Pos d → Pos d → ℝ) :
    noiseE r J = noiseE r (fun a b => J (O a) (O b)) := by
  have eS : MeasurableEmbedding O := O.toHomeomorph.measurableEmbedding
  have mS : MeasurePreserving O (volume : Measure (Pos d)) volume := LinearIsometryEquiv.measurePreserving _
  have m1 : MeasurePreserving (Prod.map O O) (volume : Measure (Phase d)) volume := mS.prod mS
  have m2 : MeasurePreserving (Prod.map (Prod.map O O) (Prod.map O O))
      (volume : Measure (Phase d × Phase d)) volume := m1.prod m1
  have e2 : MeasurableEmbedding (Prod.map (Prod.map O O) (Prod.map O O)) :=
    (eS.prodMap eS).prodMap (eS.prodMap eS)
  have h := m2.integral_comp e2 (fun w : Phase d × Phase d => J (w.1.1 - w.2.1) (w.1.2 - w.2.2) * noiseW r w)
  unfold noiseE
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Prod.map, ← map_sub]
  rw [noiseW_iso O w]

theorem noiseE_neg_arg (r : ℝ) (J : Pos d → Pos d → ℝ) : noiseE r (fun a b => -J a b) = -noiseE r J := by
  unfold noiseE
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [neg_mul]

theorem noiseE_neg (r : ℝ) (J : Pos d → Pos d → ℝ) : noiseE r J = noiseE r (fun a b => J (-a) (-b)) := by
  have := noiseE_iso r (LinearIsometryEquiv.neg ℝ) J
  simpa using this

theorem noiseE_swap {r : ℝ} (hd : 2 ≤ d) (J : Pos d → Pos d → ℝ)
    (hJ : ∀ a b, J (swapIso hd a) (swapIso hd b) = -J a b) : noiseE r J = 0 := by
  have h := noiseE_iso r (swapIso hd) J
  have h2 : (fun a b => J (swapIso hd a) (swapIso hd b)) = fun a b => -J a b := funext fun a => funext fun b => hJ a b
  rw [h2, noiseE_neg_arg] at h
  linarith


/-- The block integrand with relative sign `c = ε - ε'`: `B(c q + b, K_η(c (p + t q) + a + t b))`. -/
@[expose] noncomputable def blockF (hd : 2 ≤ d) (s η t c : ℝ) (a b : Pos d) : ℝ :=
  packetB hd (c • qVec hd + b) (truncKer s η (c • (pVec hd + t • qVec hd) + (a + t • b)))

theorem blockF_zero_swap (hd : 2 ≤ d) (s η t : ℝ) (a b : Pos d) :
    blockF hd s η t 0 (swapIso hd a) (swapIso hd b) = -blockF hd s η t 0 a b := by
  unfold blockF
  simp only [zero_smul, zero_add]
  have e : swapIso hd a + t • swapIso hd b = swapIso hd (a + t • b) := by rw [map_add, map_smul]
  rw [e, truncKer_iso, packetB_swap]

theorem blockF_neg (hd : 2 ≤ d) (s η t : ℝ) (a b : Pos d) :
    blockF hd s η t (-2) (-a) (-b) = blockF hd s η t 2 a b := by
  unfold blockF
  have e1 : (-2 : ℝ) • qVec hd + -b = -((2 : ℝ) • qVec hd + b) := by module
  have e2 : (-2 : ℝ) • (pVec hd + t • qVec hd) + (-a + t • -b) = -((2 : ℝ) • (pVec hd + t • qVec hd) + (a + t • b)) := by
    module
  have hneg : ∀ x y : Pos d, packetB hd (-x) (-y) = packetB hd x y := fun x y => by simp
  rw [e1, e2, truncKer_neg, hneg]

/-- The two-copy free integrand after the shear, in the initial variables:
`B(v - v', K_η((x + t v) - (x' + t v')))`. -/
@[expose] noncomputable def freePair (hd : 2 ≤ d) (s η t : ℝ) (w : Phase d × Phase d) : ℝ :=
  packetB hd (w.1.2 - w.2.2) (truncKer s η ((w.1.1 + t • w.1.2) - (w.2.1 + t • w.2.2)))

/-- Signed shifted weight: the density of `((σ(e₁+e₂)+ξ, σ(e₁-e₂)+ζ), (σ'(e₁+e₂)+ξ', σ'(e₁-e₂)+ζ'))`. -/
@[expose] noncomputable def noiseWsh (hd : 2 ≤ d) (r σ σ' : ℝ) (w : Phase d × Phase d) : ℝ :=
  (noise r (w.1.1 - σ • pVec hd) * noise r (w.1.2 - σ • qVec hd)) *
    (noise r (w.2.1 - σ' • pVec hd) * noise r (w.2.2 - σ' • qVec hd))

theorem noiseWsh_nonneg (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (σ σ' : ℝ) (w : Phase d × Phase d) :
    0 ≤ noiseWsh hd r σ σ' w :=
  mul_nonneg (mul_nonneg (noise_nonneg hr _) (noise_nonneg hr _))
    (mul_nonneg (noise_nonneg hr _) (noise_nonneg hr _))

theorem integrable_noiseWsh (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (σ σ' : ℝ) :
    Integrable (noiseWsh (d := d) hd r σ σ') := by
  have hi := integrable_noise (d := d) hr
  have i1 : ∀ σ : ℝ, Integrable (fun z : Phase d => noise r (z.1 - σ • pVec hd) * noise r (z.2 - σ • qVec hd)) :=
    fun σ => (hi.comp_sub_right (σ • pVec hd)).mul_prod (hi.comp_sub_right (σ • qVec hd))
  exact (i1 σ).mul_prod (i1 σ')

theorem datum_mul_datum (hd : 2 ≤ d) (r : ℝ) (w : Phase d × Phase d) :
    datum hd r w.1 * datum hd r w.2 =
      (1 / 4) * (noiseWsh hd r 1 1 w + noiseWsh hd r 1 (-1) w + noiseWsh hd r (-1) 1 w +
        noiseWsh hd r (-1) (-1) w) := by
  simp only [datum, noiseWsh, one_smul, neg_smul, sub_neg_eq_add]
  ring

theorem measurable_sub_vel : Measurable (fun w : Phase d × Phase d => w.1.2 - w.2.2) :=
  (measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)

theorem measurable_shear_pos (t : ℝ) :
    Measurable (fun w : Phase d × Phase d => (w.1.1 + t • w.1.2) - (w.2.1 + t • w.2.2)) :=
  ((measurable_fst.comp measurable_fst).add ((measurable_snd.comp measurable_fst).const_smul t)).sub
    ((measurable_fst.comp measurable_snd).add ((measurable_snd.comp measurable_snd).const_smul t))

theorem measurable_packetB_pair (hd : 2 ≤ d) : Measurable (fun p : Pos d × Pos d => packetB hd p.1 p.2) :=
  (packetB hd).continuous₂.measurable

theorem measurable_freePair (hd : 2 ≤ d) (s η t : ℝ) : Measurable (freePair (d := d) hd s η t) := by
  have h2 : Measurable (fun w : Phase d × Phase d =>
      truncKer s η ((w.1.1 + t • w.1.2) - (w.2.1 + t • w.2.2))) :=
    (measurable_truncKer s η).comp (measurable_shear_pos t)
  have h3 := (measurable_packetB_pair hd).comp (measurable_sub_vel.prodMk h2)
  exact h3

theorem integrable_freePair_mul (hd : 2 ≤ d) {s η r t σ σ' : ℝ} (hs : 0 < s) (hη : 0 < η) (hr : 0 < r)
    (hσ : |σ| ≤ 1) (hσ' : |σ'| ≤ 1) :
    Integrable (fun w => freePair hd s η t w * noiseWsh hd r σ σ' w) := by
  have hint := (integrable_noiseWsh hd hr σ σ').const_mul
    (2 * (2 * ‖qVec hd‖ + 2 * r) * η ^ (-s - 1))
  refine hint.mono' (((measurable_freePair hd s η t).mul (by
    unfold noiseWsh
    have hn := (contDiff_noise (d := d) r).continuous.measurable
    fun_prop)).aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (noiseWsh_nonneg hd hr σ σ' w)]
  by_cases hW : noiseWsh hd r σ σ' w = 0
  · rw [hW]; simp
  have key : ∀ x : Pos d, noise r x ≠ 0 → ‖x‖ ≤ r := fun x hx => by
    by_contra h
    exact hx (noise_eq_zero hr (not_le.1 h))
  unfold noiseWsh at hW
  simp only [mul_eq_zero, not_or] at hW
  have h1 := key _ hW.1.2
  have h2 := key _ hW.2.2
  have hv : ‖w.1.2 - w.2.2‖ ≤ 2 * ‖qVec hd‖ + 2 * r := by
    have e : w.1.2 - w.2.2 = (w.1.2 - σ • qVec hd) + (σ - σ') • qVec hd - (w.2.2 - σ' • qVec hd) := by module
    rw [e]
    have hq : ‖(σ - σ') • qVec hd‖ ≤ 2 * ‖qVec hd‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have : |σ - σ'| ≤ 2 := by
        calc |σ - σ'| ≤ |σ| + |σ'| := abs_sub _ _
          _ ≤ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    calc ‖(w.1.2 - σ • qVec hd) + (σ - σ') • qVec hd - (w.2.2 - σ' • qVec hd)‖
        ≤ ‖(w.1.2 - σ • qVec hd) + (σ - σ') • qVec hd‖ + ‖w.2.2 - σ' • qVec hd‖ := norm_sub_le _ _
      _ ≤ (‖w.1.2 - σ • qVec hd‖ + ‖(σ - σ') • qVec hd‖) + ‖w.2.2 - σ' • qVec hd‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ 2 * ‖qVec hd‖ + 2 * r := by linarith
  have hK : ‖truncKer s η ((w.1.1 + t • w.1.2) - (w.2.1 + t • w.2.2))‖ ≤ η ^ (-s - 1) :=
    norm_truncK_le (d := d) hs hη ((w.1.1 + t • w.1.2) - (w.2.1 + t • w.2.2))
  have hfp : |freePair hd s η t w| ≤ 2 * (2 * ‖qVec hd‖ + 2 * r) * η ^ (-s - 1) := by
    unfold freePair
    calc |packetB hd (w.1.2 - w.2.2) (truncKer s η ((w.1.1 + t • w.1.2) - (w.2.1 + t • w.2.2)))|
        ≤ 2 * (‖w.1.2 - w.2.2‖ * ‖truncKer s η ((w.1.1 + t • w.1.2) - (w.2.1 + t • w.2.2))‖) :=
          abs_packetB_le hd _ _
      _ ≤ 2 * ((2 * ‖qVec hd‖ + 2 * r) * η ^ (-s - 1)) := by
          gcongr
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right hfp (noiseWsh_nonneg hd hr σ σ' w)

theorem integral_comp_four {e₁ e₂ e₃ e₄ : Pos d → Pos d} (h₁ : MeasurableEmbedding e₁) (h₂ : MeasurableEmbedding e₂)
    (h₃ : MeasurableEmbedding e₃) (h₄ : MeasurableEmbedding e₄)
    (m₁ : MeasurePreserving e₁ (volume : Measure (Pos d)) volume)
    (m₂ : MeasurePreserving e₂ (volume : Measure (Pos d)) volume)
    (m₃ : MeasurePreserving e₃ (volume : Measure (Pos d)) volume)
    (m₄ : MeasurePreserving e₄ (volume : Measure (Pos d)) volume) (F : Phase d × Phase d → ℝ) :
    ∫ w : Phase d × Phase d, F ((e₁ w.1.1, e₂ w.1.2), (e₃ w.2.1, e₄ w.2.2)) = ∫ w : Phase d × Phase d, F w := by
  have m12 : MeasurePreserving (Prod.map e₁ e₂) (volume : Measure (Phase d)) volume := m₁.prod m₂
  have m34 : MeasurePreserving (Prod.map e₃ e₄) (volume : Measure (Phase d)) volume := m₃.prod m₄
  have m : MeasurePreserving (Prod.map (Prod.map e₁ e₂) (Prod.map e₃ e₄))
      (volume : Measure (Phase d × Phase d)) volume := m12.prod m34
  exact m.integral_comp ((h₁.prodMap h₂).prodMap (h₃.prodMap h₄)) F

theorem integral_freePair_block (hd : 2 ≤ d) (s η r t σ σ' : ℝ) :
    ∫ w : Phase d × Phase d, freePair hd s η t w * noiseWsh hd r σ σ' w =
      noiseE r (blockF hd s η t (σ - σ')) := by
  have hT : ∀ c : Pos d, MeasurableEmbedding (fun x : Pos d => x + c) := fun c =>
    (MeasurableEquiv.addRight c).measurableEmbedding
  have hP : ∀ c : Pos d, MeasurePreserving (fun x : Pos d => x + c) (volume : Measure (Pos d)) volume :=
    fun c => measurePreserving_add_right volume c
  have h := integral_comp_four (hT (σ • pVec hd)) (hT (σ • qVec hd)) (hT (σ' • pVec hd)) (hT (σ' • qVec hd))
    (hP _) (hP _) (hP _) (hP _) (fun w : Phase d × Phase d => freePair hd s η t w * noiseWsh hd r σ σ' w)
  rw [← h]
  unfold noiseE
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have e1 : (w.1.2 + σ • qVec hd) - (w.2.2 + σ' • qVec hd) = (σ - σ') • qVec hd + (w.1.2 - w.2.2) := by module
  have e2 : ((w.1.1 + σ • pVec hd) + t • (w.1.2 + σ • qVec hd)) -
      ((w.2.1 + σ' • pVec hd) + t • (w.2.2 + σ' • qVec hd)) =
      (σ - σ') • (pVec hd + t • qVec hd) + ((w.1.1 - w.2.1) + t • (w.1.2 - w.2.2)) := by module
  simp only [freePair, noiseWsh, blockF, add_sub_cancel_right]
  rw [e1, e2]
  unfold noiseW noiseW2
  ring

theorem integral_freePair_datum (hd : 2 ≤ d) {s η r t : ℝ} (hs : 0 < s) (hη : 0 < η) (hr : 0 < r) :
    ∫ w : Phase d × Phase d, freePair hd s η t w * (datum hd r w.1 * datum hd r w.2) =
      (1 / 4) * (noiseE r (blockF hd s η t 0) + noiseE r (blockF hd s η t 2) +
        noiseE r (blockF hd s η t (-2)) + noiseE r (blockF hd s η t 0)) := by
  have hI : ∀ σ σ' : ℝ, |σ| ≤ 1 → |σ'| ≤ 1 →
      Integrable (fun w => freePair hd s η t w * noiseWsh hd r σ σ' w) := fun σ σ' h h' =>
    integrable_freePair_mul hd hs hη hr h h'
  have h1 := hI 1 1 (by norm_num) (by norm_num)
  have h2 := hI 1 (-1) (by norm_num) (by norm_num)
  have h3 := hI (-1) 1 (by norm_num) (by norm_num)
  have h4 := hI (-1) (-1) (by norm_num) (by norm_num)
  have e : ∀ w : Phase d × Phase d, freePair hd s η t w * (datum hd r w.1 * datum hd r w.2) =
      (1 / 4) * (freePair hd s η t w * noiseWsh hd r 1 1 w + freePair hd s η t w * noiseWsh hd r 1 (-1) w +
        freePair hd s η t w * noiseWsh hd r (-1) 1 w + freePair hd s η t w * noiseWsh hd r (-1) (-1) w) := by
    intro w
    rw [datum_mul_datum]; ring
  have i12 : Integrable (fun w => freePair hd s η t w * noiseWsh hd r 1 1 w +
      freePair hd s η t w * noiseWsh hd r 1 (-1) w) := h1.add h2
  have i123 : Integrable (fun w => freePair hd s η t w * noiseWsh hd r 1 1 w +
      freePair hd s η t w * noiseWsh hd r 1 (-1) w + freePair hd s η t w * noiseWsh hd r (-1) 1 w) := i12.add h3
  simp_rw [e]
  rw [integral_const_mul, integral_add i123 h4, integral_add i12 h3, integral_add h1 h2,
    integral_freePair_block, integral_freePair_block, integral_freePair_block, integral_freePair_block]
  norm_num


theorem noiseE_congr {r : ℝ} (hr : 0 < r) {J J' : Pos d → Pos d → ℝ}
    (h : ∀ a b, ‖a‖ ≤ 2 * r → ‖b‖ ≤ 2 * r → J a b = J' a b) : noiseE r J = noiseE r J' := by
  unfold noiseE
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hW : noiseW r w = 0
  · simp only [hW, mul_zero]
  obtain ⟨h1, h2, h3, h4⟩ := norm_le_of_noiseW_ne_zero hr hW
  have ha : ‖w.1.1 - w.2.1‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
  have hb : ‖w.1.2 - w.2.2‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
  dsimp only
  rw [h _ _ ha hb]

theorem blockF_two_eq (hd : 2 ≤ d) {s η r t : ℝ} (hη : η < 1) (hr2 : r ≤ 1 / 2) (ht : 0 ≤ t) {a b : Pos d}
    (ha : ‖a‖ ≤ 2 * r) (hb : ‖b‖ ≤ 2 * r) :
    blockF hd s η t 2 a b = packetB hd ((2 : ℝ) • qVec hd + b) (rieszForce s (zBlock hd t a b)) := by
  have hz := one_add_le_norm_block hd ht hr2 ha hb
  have e : (2 : ℝ) • (pVec hd + t • qVec hd) + (a + t • b) = zBlock hd t a b := by
    unfold zBlock zFree; module
  unfold blockF
  rw [e]
  unfold truncKer
  rw [indicator_of_mem (show zBlock hd t a b ∈ {y : Pos d | η < ‖y‖} by
    show η < ‖zBlock hd t a b‖; linarith)]

/-- The free two-copy expectation of the transported datum is the shifted four-noise integral. -/
theorem integral_freeDens_pair (hd : 2 ≤ d) (s η : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∫ p : Phase d × Phase d, packetB hd (p.1.2 - p.2.2) (truncKer s η (p.1.1 - p.2.1))
        ∂((densMeas (freeDens hd r t)).prod (densMeas (freeDens hd r t))) =
      ∫ w : Phase d × Phase d, freePair hd s η t w * (datum hd r w.1 * datum hd r w.2) := by
  have hT : MeasurableEmbedding (freeFlow (d := d) t) := (shearHomeo t).measurableEmbedding
  have hm : Measurable (fun z : Phase d => ENNReal.ofReal (datum hd r z)) :=
    (datum_contDiff hd r).continuous.measurable.ennreal_ofReal
  have hmm : Measurable (fun w : Phase d × Phase d =>
      ENNReal.ofReal (datum hd r w.1) * ENNReal.ofReal (datum hd r w.2)) :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  have : SFinite (densMeas (datum hd r)) := by unfold densMeas; infer_instance
  rw [freeDens, densMeas_shearDens, Measure.map_prod_map _ _ hT.measurable hT.measurable,
    (hT.prodMap hT).integral_map]
  unfold densMeas
  rw [prod_withDensity hm hm, integral_withDensity_eq_integral_toReal_smul hmm
    (Eventually.of_forall fun w => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have h1 := (datum_isProbDensity hd hr).1 w.1
  have h2 := (datum_isProbDensity hd hr).1 w.2
  dsimp only
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, smul_eq_mul, mul_comm]
  rfl

/-- **P28 (c).** For `0 < r ≤ 1/2` and `t ≥ 0`, the free integrand of the transported two-blob datum is
`¼ E[B(2q + b, F_s(z₀(t) + a + t b))]` with `(a, b) = (ξ - ξ', ζ - ζ')` the differences of two independent noise pairs:
equal-sign blocks vanish (the coordinate swap `S`, which sends `B ↦ -B` and fixes the radial noise), the two opposite-sign
blocks coincide (`noise_neg`, oddness of `K_η`), and the truncation `K_η` is inactive for `η < 1` (`|z| ≥ 1 + t`). -/
theorem freeIntegrand_eq (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) {r t : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (ht : 0 ≤ t) :
    ∫ z, packetB hd z.2 (rieszFieldSmooth s (freeDens hd r t) z.1) ∂(densMeas (freeDens hd r t)) =
      (1 / 4) * noiseE r (fun a b => packetB hd ((2 : ℝ) • qVec hd + b) (rieszForce s (zBlock hd t a b))) := by
  have hlim := tendsto_free_integrand_freeDens hd hs hsd (packetB hd) hr t
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), (1 / 2) * ∫ p : Phase d × Phase d, packetB hd (p.1.2 - p.2.2)
        ({y : Pos d | η < ‖y‖}.indicator (rieszForce s) (p.1.1 - p.2.1))
        ∂((densMeas (freeDens hd r t)).prod (densMeas (freeDens hd r t))) =
      (1 / 4) * noiseE r (fun a b => packetB hd ((2 : ℝ) • qVec hd + b) (rieszForce s (zBlock hd t a b))) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with η hη
    have key : (∫ p : Phase d × Phase d, packetB hd (p.1.2 - p.2.2)
        ({y : Pos d | η < ‖y‖}.indicator (rieszForce s) (p.1.1 - p.2.1))
        ∂((densMeas (freeDens hd r t)).prod (densMeas (freeDens hd r t)))) =
        ∫ w : Phase d × Phase d, freePair hd s η t w * (datum hd r w.1 * datum hd r w.2) :=
      integral_freeDens_pair hd s η hr t
    rw [key, integral_freePair_datum hd hs hη.1 hr]
    have h0 : noiseE r (blockF hd s η t 0) = 0 := noiseE_swap hd _ (blockF_zero_swap hd s η t)
    have h2 : noiseE r (blockF hd s η t (-2)) = noiseE r (blockF hd s η t 2) := by
      rw [noiseE_neg]
      simp only [blockF_neg]
    have h3 : noiseE r (blockF hd s η t 2) =
        noiseE r (fun a b => packetB hd ((2 : ℝ) • qVec hd + b) (rieszForce s (zBlock hd t a b))) :=
      noiseE_congr hr (fun a b ha hb => blockF_two_eq hd hη.2 hr2 ht ha hb)
    rw [h0, h2, h3]
    ring
  exact tendsto_nhds_unique hlim ((tendsto_const_nhds).congr' (hev.mono fun η h => h.symm))

end KineticRiesz.Impl.LaneH.Packet
