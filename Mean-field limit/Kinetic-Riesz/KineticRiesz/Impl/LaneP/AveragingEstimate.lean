module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneN.Packet.Section0
public import KineticRiesz.Impl.LaneN.Packet.Section0b
public import KineticRiesz.Impl.LaneO.Packet.FarKernel
public import KineticRiesz.Impl.LaneO.Packet.FarAssembly
public import KineticRiesz.Impl.LaneP.IbpCompS0
public import KineticRiesz.Impl.LaneP.ConvDeriv
public import KineticRiesz.Impl.LaneP.NearAveraged

/-! # lem:packet S-B5 `averaging_estimate`, conditional layer (lane P, Sonnet 5.5), source l.7528-7575
Statement of record: Workers/H/notes/P12_P16_SPLIT.txt item S-B5 (combine S-B4 and S-A6).  For the convolution
`H = g_s ⋆ b`, `H x = ∫ y, rieszPotential s y * b (x - y)`, with `b` of class `C^k` (`k ∈ {1,2}`), `|b| ≤ β`, `∫ |b| ≤ β₁`, `supp b ⊆ closedBall 0 R`,
and `Z`, `A`, `B` as in S-B4:
  `∫ A ξ * (∂_{i_1}⋯∂_{i_k} H)(Z ξ) dξ` is integrable and bounded in absolute value by `C (1+K)^(k+1) (β₁ + β) r^(-σ)`   (`0 < r ≤ 1`, `σ ≥ s + 2 - d`),
with `C` depending only on `(d, s, σ, R, R0, k)` (and the far-field constant).
Decomposition: `H = g₁ ⋆ b + g₂ ⋆ b`, `g₁ = nearPart`, `g₂ = farPart`; the near part is S-B4 (`near_averaged`); the far part is the sup bound of
`(∂^k g₂) ⋆ b` (S-A6 `far_assembly`) times `‖A‖_{L¹} ≤ K |closedBall 0 R0|` (`pd_far_le` identifies `∂_{i_1}⋯∂_{i_k}(g₂ ⋆ b)` with `∫ b(x-y) D^k g₂ (y) dy` applied to `e_{i_1},…,e_{i_k}`).
`averaging_estimate_of_farAssembly` is the CONDITIONAL layer: it takes S-A6's conclusion as the hypothesis `hFar` (the conclusion of `far_assembly`, lane O, with
`farPart s r` unfolded to `(1 - cut r z) * rieszPotential s z`); distinct name, never a closure.  `averaging_estimate` is the closure: the one-line composition with the staged
`LaneO.Packet.far_assembly` (R312; `farPart s r` is definitionally the explicit kernel, `farPart` being `@[expose]` in Section0). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneP.AveragingEstimate

open MeasureTheory Metric Set Filter Topology KineticRiesz KineticRiesz.Impl.LaneN.Packet
  KineticRiesz.Impl.LaneD.RegularAvg KineticRiesz.Impl.LaneP.ConvDeriv KineticRiesz.Impl.LaneP.NearAveraged

variable {d : ℕ}

theorem nearPart_add_farPart (s r : ℝ) (y : Pos d) : nearPart s r y + farPart s r y = rieszPotential s y := by
  unfold nearPart farPart
  ring

theorem contDiff_farPart {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ContDiff ℝ n (farPart s r : Pos d → ℝ) := by
  have h := KineticRiesz.Impl.LaneO.Packet.contDiff_far (d := d) hs hr
  exact h.of_le (by exact_mod_cast le_top)

/-- Reflection: `∫ y, F y * b (x - y) = ∫ t, b t * F (x - t)`. -/
theorem integral_conv_flip (F b : Pos d → ℝ) (x : Pos d) :
    ∫ y, F y * b (x - y) = ∫ t, b t * F (x - t) := by
  rw [← integral_sub_left_eq_self (fun y => F y * b (x - y)) volume x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [sub_sub_cancel]
  ring

theorem hasCompactSupport_of_support_subset {b : Pos d → ℝ} {R : ℝ}
    (hsupp : Function.support b ⊆ closedBall (0 : Pos d) R) : HasCompactSupport b :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) (fun x hx => by
    by_contra h
    exact hx (hsupp h))

/-- The two integrands of the splitting `H = g₁ ⋆ b + g₂ ⋆ b` are integrable. -/
theorem integrable_split {s r : ℝ} (hs : 0 < s) (hsd : s < d) (hr : 0 < r) {b : Pos d → ℝ} {R : ℝ}
    (hb : Continuous b) (hsupp : Function.support b ⊆ closedBall (0 : Pos d) R) (β : ℝ)
    (hbβ : ∀ x, |b x| ≤ β) (x : Pos d) :
    Integrable (fun y => nearPart s r y * b (x - y)) ∧ Integrable (fun y => farPart s r y * b (x - y)) := by
  have hbx : Continuous (fun y : Pos d => b (x - y)) := hb.comp (continuous_const.sub continuous_id)
  refine ⟨?_, ?_⟩
  · exact (integrable_nearPart hs hsd hr).mul_bdd (c := β) (g := fun y => b (x - y))
      hbx.aestronglyMeasurable (ae_of_all _ fun y => by simpa using hbβ (x - y))
  · have hc : Continuous (fun y : Pos d => farPart s r y * b (x - y)) :=
      ((contDiff_farPart hs hr 0).continuous).mul hbx
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall x R) ?_)
    intro y hy
    have : b (x - y) = 0 := by
      by_contra h
      have h2 := hsupp h
      rw [mem_closedBall_zero_iff] at h2
      apply hy
      rw [mem_closedBall_iff_norm]
      rw [← norm_neg, neg_sub]
      exact h2
    rw [this, mul_zero]

/-- `H = g_s ⋆ b = g₁ ⋆ b + g₂ ⋆ b`. -/
theorem conv_split {s r : ℝ} (hs : 0 < s) (hsd : s < d) (hr : 0 < r) {b : Pos d → ℝ} {R : ℝ}
    (hb : Continuous b) (hsupp : Function.support b ⊆ closedBall (0 : Pos d) R) (β : ℝ)
    (hbβ : ∀ x, |b x| ≤ β) :
    (fun x : Pos d => ∫ y, rieszPotential s y * b (x - y)) =
      fun x => (∫ y, nearPart s r y * b (x - y)) + ∫ y, farPart s r y * b (x - y) := by
  funext x
  obtain ⟨h1, h2⟩ := integrable_split hs hsd hr hb hsupp β hbβ x
  rw [← integral_add h1 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [← add_mul, nearPart_add_farPart]


theorem pd_far_le {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {k : ℕ} {b : Pos d → ℝ}
    (hbc : HasCompactSupport b) (hb : Continuous b) {M : ℝ}
    (hM : ∀ x : Pos d,
      Integrable (fun y => b (x - y) •
        iteratedFDeriv ℝ k (fun z : Pos d => (1 - cut r z) * rieszPotential s z) y) ∧
      ‖∫ y, b (x - y) •
        iteratedFDeriv ℝ k (fun z : Pos d => (1 - cut r z) * rieszPotential s z) y‖ ≤ M)
    (i : Fin k → Fin d) (x : Pos d) :
    |pdList (List.ofFn i) (fun x : Pos d => ∫ y, farPart s r y * b (x - y)) x| ≤ M := by
  have hF := contDiff_farPart (d := d) hs hr
  have hflip : (fun x : Pos d => ∫ y, farPart s r y * b (x - y)) =
      fun x => ∫ t, b t * farPart s r (x - t) := funext (integral_conv_flip (farPart s r) b)
  rw [hflip, pdList_conv_smooth hbc hb hF (List.ofFn i) x]
  have hsub : ∫ t, b t * pdList (List.ofFn i) (farPart s r) (x - t) =
      ∫ y, b (x - y) * pdList (List.ofFn i) (farPart s r) y := by
    rw [← integral_sub_left_eq_self (fun y => b (x - y) * pdList (List.ofFn i) (farPart s r) y)
      volume x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [sub_sub_cancel]
  rw [hsub]
  set m : Fin k → Pos d := fun j => eV (i j) with hm
  have hpd : ∀ y, pdList (List.ofFn i) (farPart s r) y =
      iteratedFDeriv ℝ k (fun z : Pos d => (1 - cut r z) * rieszPotential s z) y m :=
    pdList_ofFn_eq k i (farPart s r) (hF k)
  obtain ⟨hint, hbd⟩ := hM x
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Pos d) ℝ m).integral_comp_comm hint
  have e1 : ∫ y, b (x - y) * pdList (List.ofFn i) (farPart s r) y =
      ∫ y, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Pos d) ℝ m)
        (b (x - y) • iteratedFDeriv ℝ k
          (fun z : Pos d => (1 - cut r z) * rieszPotential s z) y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show b (x - y) * pdList (List.ofFn i) (farPart s r) y = _
    rw [hpd y]
    simp
  rw [e1, hL]
  have hprod : ∏ j : Fin k, ‖m j‖ = 1 := by
    simp [hm, eV]
  have hle := ContinuousMultilinearMap.le_opNorm
    (∫ y, b (x - y) • iteratedFDeriv ℝ k
      (fun z : Pos d => (1 - cut r z) * rieszPotential s z) y) m
  rw [hprod, mul_one] at hle
  calc |(ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Pos d) ℝ m) (∫ y, b (x - y) •
        iteratedFDeriv ℝ k (fun z : Pos d => (1 - cut r z) * rieszPotential s z) y)|
      = ‖(∫ y, b (x - y) • iteratedFDeriv ℝ k
        (fun z : Pos d => (1 - cut r z) * rieszPotential s z) y) m‖ := (Real.norm_eq_abs _).symm
    _ ≤ M := hle.trans hbd


/-- **S-B5 `averaging_estimate`, conditional on S-A6** (`hFar` is the conclusion of lane O's `far_assembly` for this
`s, σ, R, k`; distinct name, never a closure).  `C` depends only on `(d, s, k, R0)` and the far-field constant. -/
theorem averaging_estimate_of_farAssembly {s σ R : ℝ} {k : ℕ} (hs : 0 < s) (hsd : s < d)
    (hσs : s + 2 - d ≤ σ) (hk : k = 1 ∨ k = 2)
    (hFar : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ β β₁ : ℝ, ∀ b : Pos d → ℝ, Measurable b →
      (∀ x, |b x| ≤ β) → ∫ y, |b y| ≤ β₁ → Function.support b ⊆ closedBall (0 : Pos d) R →
      ∀ x : Pos d,
        Integrable (fun y => b (x - y) •
          iteratedFDeriv ℝ k (fun z : Pos d => (1 - cut r z) * rieszPotential s z) y) ∧
        ‖∫ y, b (x - y) •
          iteratedFDeriv ℝ k (fun z : Pos d => (1 - cut r z) * rieszPotential s z) y‖ ≤
          C * (β₁ + β) * r ^ (-σ))
    (R0 : ℝ) (hR0 : 0 ≤ R0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ K β β₁ : ℝ, ∀ b : Pos d → ℝ,
      ContDiff ℝ k b → (∀ x, |b x| ≤ β) → ∫ y, |b y| ≤ β₁ →
      Function.support b ⊆ closedBall (0 : Pos d) R →
      ∀ (Z : Pos d → Pos d) (B : Pos d → Pos d →L[ℝ] Pos d),
        ContDiff ℝ ((k : WithTop ℕ∞) + 1) Z →
        (∀ x, (fderiv ℝ Z x).comp (B x) = 1) → (∀ x, (B x).comp (fderiv ℝ Z x) = 1) →
        ∀ A : Pos d → ℝ, CkB k K A → (∀ ξ : Pos d, R0 < ‖ξ‖ → A ξ = 0) →
        (∀ l i : Fin d, CkB k (K / r) (Bent B l i)) →
        ∀ i : Fin k → Fin d,
          Integrable (fun ξ => A ξ *
            pdList (List.ofFn i) (fun x => ∫ y, rieszPotential s y * b (x - y)) (Z ξ)) ∧
          |∫ ξ, A ξ * pdList (List.ofFn i) (fun x => ∫ y, rieszPotential s y * b (x - y)) (Z ξ)| ≤
            C * (1 + K) ^ (k + 1) * (β₁ + β) * r ^ (-σ) := by
  obtain ⟨C₄, hC₄, h4⟩ := near_averaged (d := d) hs hsd hk R0 hR0
  obtain ⟨Cf, hCf, hfar⟩ := hFar
  set V : ℝ := (volume (closedBall (0 : Pos d) R0)).toReal with hVdef
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨C₄ + V * Cf, add_nonneg hC₄ (mul_nonneg hV hCf), ?_⟩
  intro r hr hr1 K β β₁ b hb hbβ hb1 hsupp Z B hZ hB1 hB2 A hA hAs hBk i
  have hbcont : Continuous b := hb.continuous
  have hbc : HasCompactSupport b := hasCompactSupport_of_support_subset hsupp
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hbβ 0)
  have hβ₁ : 0 ≤ β₁ := (integral_nonneg fun y => abs_nonneg _).trans hb1
  have hK : 0 ≤ K := le_trans (norm_nonneg _) (hA.2 0 (Nat.zero_le k) 0)
  have hAc : HasCompactSupport A :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R0) (fun x hx =>
      hAs x (not_le.1 (fun h => hx (mem_closedBall_zero_iff.2 h))))
  have hsplit := conv_split hs hsd hr hbcont hsupp β hbβ
  set H1 : Pos d → ℝ := fun x => ∫ y, nearPart s r y * b (x - y) with hH1def
  set H2 : Pos d → ℝ := fun x => ∫ y, farPart s r y * b (x - y) with hH2def
  have hH1 : ContDiff ℝ k H1 := contDiff_nearConv hs hsd hr hb
  have hH2 : ContDiff ℝ k H2 := by
    have hflip : H2 = fun x => ∫ t, b t * farPart s r (x - t) :=
      funext (integral_conv_flip (farPart s r) b)
    rw [hflip]
    exact contDiff_conv_smooth hbc hbcont (contDiff_farPart hs hr k)
  have hHeq : (fun x : Pos d => ∫ y, rieszPotential s y * b (x - y)) = fun x => H1 x + H2 x :=
    hsplit
  have hadd : pdList (List.ofFn i) (fun x => H1 x + H2 x) =
      fun x => pdList (List.ofFn i) H1 x + pdList (List.ofFn i) H2 x :=
    pdList_add (List.ofFn i) H1 H2 (by simpa using hH1) (by simpa using hH2)
  rw [hHeq, hadd]
  -- near part (S-B4)
  obtain ⟨I1, J1⟩ := h4 r hr K β b hb hbβ Z B hZ hB1 hB2 A hA hAs hBk i
  -- far part
  set Mf : ℝ := Cf * (β₁ + β) * r ^ (-σ) with hMf
  have hMf0 : 0 ≤ Mf :=
    mul_nonneg (mul_nonneg hCf (add_nonneg hβ₁ hβ)) (Real.rpow_nonneg hr.le _)
  have hq : ∀ x, |pdList (List.ofFn i) H2 x| ≤ Mf := fun x =>
    pd_far_le hs hr hbc hbcont
      (fun x => hfar r hr hr1 β β₁ b hbcont.measurable hbβ hb1 hsupp x) i x
  have hpdc : Continuous (pdList (List.ofFn i) H2) := by
    have := KineticRiesz.Impl.LaneP.IbpCompS0.contDiff_pdList (List.ofFn i) H2 0 (by simpa using hH2)
    exact this.continuous
  have hint2 : Integrable (fun ξ => A ξ * pdList (List.ofFn i) H2 (Z ξ)) :=
    (hA.1.continuous.mul (hpdc.comp hZ.continuous)).integrable_of_hasCompactSupport
      (hAc.mul_right (f' := fun ξ => pdList (List.ofFn i) H2 (Z ξ)))
  have hfun : (fun ξ => A ξ * (pdList (List.ofFn i) H1 (Z ξ) + pdList (List.ofFn i) H2 (Z ξ))) =
      fun ξ => A ξ * pdList (List.ofFn i) H1 (Z ξ) + A ξ * pdList (List.ofFn i) H2 (Z ξ) :=
    funext fun ξ => mul_add _ _ _
  refine ⟨?_, ?_⟩
  · show Integrable (fun ξ => A ξ * (pdList (List.ofFn i) H1 (Z ξ) + pdList (List.ofFn i) H2 (Z ξ)))
    rw [hfun]
    exact I1.add hint2
  show |∫ ξ, A ξ * (pdList (List.ofFn i) H1 (Z ξ) + pdList (List.ofFn i) H2 (Z ξ))| ≤ _
  rw [hfun, integral_add I1 hint2]
  -- bound of the far integral
  have hJ2 : |∫ ξ, A ξ * pdList (List.ofFn i) H2 (Z ξ)| ≤ K * Mf * V := by
    have hg : Integrable (Set.indicator (closedBall (0 : Pos d) R0) fun _ => K * Mf) :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)
    have h1 := norm_integral_le_of_norm_le hg (f := fun ξ => A ξ * pdList (List.ofFn i) H2 (Z ξ))
      (ae_of_all _ fun ξ => by
        by_cases hξ : ξ ∈ closedBall (0 : Pos d) R0
        · rw [Set.indicator_of_mem hξ, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hAK : |A ξ| ≤ K := by
            have := hA.2 0 (Nat.zero_le k) ξ
            rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
          exact mul_le_mul hAK (hq _) (abs_nonneg _) hK
        · have hξ' : R0 < ‖ξ‖ := not_le.1 (fun h => hξ (mem_closedBall_zero_iff.2 h))
          rw [Set.indicator_of_notMem hξ, hAs ξ hξ']
          simp)
    rw [integral_indicator measurableSet_closedBall, setIntegral_const] at h1
    rw [← Real.norm_eq_abs]
    refine h1.trans (le_of_eq ?_)
    simp [Measure.real, hVdef, mul_comm]
  -- constants
  have hk2 : (k : ℝ) ≤ 2 := by rcases hk with h | h <;> subst h <;> norm_num
  have hexp : -σ ≤ (d : ℝ) - s - k := by linarith
  have hρ : r ^ ((d : ℝ) - s - k) ≤ r ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 hexp
  have hρ0 : 0 ≤ r ^ ((d : ℝ) - s - k) := Real.rpow_nonneg hr.le _
  have hρ1 : 0 ≤ r ^ (-σ) := Real.rpow_nonneg hr.le _
  set T : ℝ := (1 + K) ^ (k + 1) with hT
  have hT1 : 1 + K ≤ T := by
    have : (1 : ℝ) ≤ 1 + K := by linarith
    simpa using pow_le_pow_right₀ this (Nat.le_add_left 1 k)
  have hT0 : 0 ≤ T := by linarith
  have h1 : C₄ * T * β * r ^ ((d : ℝ) - s - k) ≤ C₄ * T * (β₁ + β) * r ^ (-σ) := by
    have : β * r ^ ((d : ℝ) - s - k) ≤ (β₁ + β) * r ^ (-σ) :=
      mul_le_mul (by linarith) hρ hρ0 (by linarith)
    calc C₄ * T * β * r ^ ((d : ℝ) - s - k) = C₄ * T * (β * r ^ ((d : ℝ) - s - k)) := by ring
      _ ≤ C₄ * T * ((β₁ + β) * r ^ (-σ)) := mul_le_mul_of_nonneg_left this (mul_nonneg hC₄ hT0)
      _ = C₄ * T * (β₁ + β) * r ^ (-σ) := by ring
  have h2 : K * Mf * V ≤ V * Cf * T * (β₁ + β) * r ^ (-σ) := by
    have : K * Mf ≤ T * Mf := mul_le_mul_of_nonneg_right (by linarith) hMf0
    calc K * Mf * V ≤ T * Mf * V := mul_le_mul_of_nonneg_right this hV
      _ = V * Cf * T * (β₁ + β) * r ^ (-σ) := by rw [hMf]; ring
  refine (abs_add_le _ _).trans ((add_le_add J1 hJ2).trans ?_)
  calc C₄ * T * β * r ^ ((d : ℝ) - s - k) + K * Mf * V
      ≤ C₄ * T * (β₁ + β) * r ^ (-σ) + V * Cf * T * (β₁ + β) * r ^ (-σ) := add_le_add h1 h2
    _ = (C₄ + V * Cf) * T * (β₁ + β) * r ^ (-σ) := by ring

/-- **S-B5 `averaging_estimate`** (closure; composes `averaging_estimate_of_farAssembly` with the staged S-A6 `far_assembly`).
Hypotheses: `0 < s < d`, `0 < σ`, `σ ≥ s + 2 - d`, `k ∈ {1,2}` (`k = j + 1 - m`), `R` (support radius of `b`) and `R0` (support radius of `A`) fixed before the constant. -/
theorem averaging_estimate {s σ : ℝ} (hs : 0 < s) (hsd : s < d) (hσ : 0 < σ)
    (hσs : s + 2 - d ≤ σ) (R : ℝ) {k : ℕ} (hk : k = 1 ∨ k = 2) (R0 : ℝ) (hR0 : 0 ≤ R0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ K β β₁ : ℝ, ∀ b : Pos d → ℝ,
      ContDiff ℝ k b → (∀ x, |b x| ≤ β) → ∫ y, |b y| ≤ β₁ →
      Function.support b ⊆ closedBall (0 : Pos d) R →
      ∀ (Z : Pos d → Pos d) (B : Pos d → Pos d →L[ℝ] Pos d),
        ContDiff ℝ ((k : WithTop ℕ∞) + 1) Z →
        (∀ x, (fderiv ℝ Z x).comp (B x) = 1) → (∀ x, (B x).comp (fderiv ℝ Z x) = 1) →
        ∀ A : Pos d → ℝ, CkB k K A → (∀ ξ : Pos d, R0 < ‖ξ‖ → A ξ = 0) →
        (∀ l i : Fin d, CkB k (K / r) (Bent B l i)) →
        ∀ i : Fin k → Fin d,
          Integrable (fun ξ => A ξ *
            pdList (List.ofFn i) (fun x => ∫ y, rieszPotential s y * b (x - y)) (Z ξ)) ∧
          |∫ ξ, A ξ * pdList (List.ofFn i) (fun x => ∫ y, rieszPotential s y * b (x - y)) (Z ξ)| ≤
            C * (1 + K) ^ (k + 1) * (β₁ + β) * r ^ (-σ) :=
  averaging_estimate_of_farAssembly hs hsd hσs hk
    (KineticRiesz.Impl.LaneO.Packet.far_assembly hs hσ hσs R hk) R0 hR0

end KineticRiesz.Impl.LaneP.AveragingEstimate

end
