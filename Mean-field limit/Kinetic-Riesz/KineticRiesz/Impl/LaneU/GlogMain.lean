module

public import KineticRiesz.Impl.LaneU.GlogChart
public import KineticRiesz.Impl.LaneG.I1C2PosD

/-!
# [GLOG] (CHARTPKG_SPLIT v1 766ba064, part (b) of [CHART-PKG]): eq:Glog for the I1-C2 witness (lane U)

Source l.6526-6536: `W = y'(h)` is a change of the chart coordinate `w = p n_σ` with derivative tending uniformly
to the identity, and `DG = h(I + o(1))` by the inverse derivative formula. Stated as in [GLOG]: clause 1 `D_w y'(σh) → id`,
clause 2 `D_w y(σh) - σh D_w y'(σh) = o(h)`, eventually in `n`, uniformly in `σ = ±1`, the frame data and the cap.

Route (F's expected route): I1-C2 (e) `Psi_tails` conjuncts 3-4 (the `q = (p, A, B)` derivatives of `y'(t)` and `t⁻¹ y(t)`
are `ε`-close to that of `q ↦ p n_σ(q)`, `c h ≤ |t| ≤ h`), composed with the chart `w ↦ chartQ w = (p, A, B)` (chain rule;
`‖D chartQ‖ ≤ 1 + 10/‖w‖ ≤ 1 + 10/r₀` on the cap, `r₀ = min_K p`), and `p n_σ(chartK σ … w) = w` (`pairNPlus_chartK`,
`pairNMinus_chartK`), whose derivative is the identity. Author U.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneU.Glog

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG
  KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- Chain rule against a map `g` with `g ∘ q = id` near `x`. -/
theorem norm_fderiv_comp_sub_id_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : F → E) (q : E → F) (x : E)
    (hf : DifferentiableAt ℝ f (q x)) (hg : DifferentiableAt ℝ g (q x)) (hq : DifferentiableAt ℝ q x)
    (hgq : ∀ᶠ y in 𝓝 x, g (q y) = y) {ε L : ℝ} (hε : 0 ≤ ε)
    (hfg : ‖fderiv ℝ f (q x) - fderiv ℝ g (q x)‖ ≤ ε) (hL : ‖fderiv ℝ q x‖ ≤ L) :
    ‖fderiv ℝ (fun y => f (q y)) x - ContinuousLinearMap.id ℝ E‖ ≤ ε * L := by
  have hid : fderiv ℝ (fun y => g (q y)) x = ContinuousLinearMap.id ℝ E := by
    rw [Filter.EventuallyEq.fderiv_eq (f := id) hgq, fderiv_id]
  rw [← hid, show (fun y => f (q y)) = f ∘ q from rfl, show (fun y => g (q y)) = g ∘ q from rfl,
    fderiv_comp x hf hq, fderiv_comp x hg hq, ← ContinuousLinearMap.sub_comp]
  calc _ ≤ ‖fderiv ℝ f (q x) - fderiv ℝ g (q x)‖ * ‖fderiv ℝ q x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ε * L := mul_le_mul hfg hL (norm_nonneg _) hε

/-- eq:Glog at one point: the two [GLOG] clauses with explicit constants, from conjuncts 3-4 of I1-C2 (e) at
`k = chartK σ e b u₀ c w`. -/
theorem glog_core (lam : ℝ) (N : ℕ) (σ : ℝ) (e : Pos d) (b u₀ : ℝ) (c w : Pos d) (t : ℝ) (ht : t ≠ 0)
    (hσ : |σ| ≤ 1) (he : ‖e‖ = 1) (hc : ‖c‖ = 1) (hw : w ≠ 0) (hcap : ‖‖w‖⁻¹ • w - e‖ ≤ 1 / 2)
    (hb : 0 < b)
    (hif : ∀ w' : Pos d, w' ≠ 0 → ‖w'‖ • (if 0 < t then pairNPlus 0 (chartK σ e b u₀ c w')
        else pairNMinus 0 (chartK σ e b u₀ c w')) = w')
    {ε' : ℝ} (hε' : 0 ≤ ε')
    (h3 : ‖fderiv ℝ
            (fun q : ℝ × Pos d × Pos d => (I1C2.Psi lam N (q.1, (chartK σ e b u₀ c w).2.1, q.2.1, q.2.2,
              (chartK σ e b u₀ c w).2.2.2.2) t 0).2)
            ((chartK σ e b u₀ c w).1, (chartK σ e b u₀ c w).2.2.1, (chartK σ e b u₀ c w).2.2.2.1) -
          fderiv ℝ (fun q : ℝ × Pos d × Pos d => q.1 • (if 0 < t
              then pairNPlus 0 (q.1, (chartK σ e b u₀ c w).2.1, q.2.1, q.2.2, (chartK σ e b u₀ c w).2.2.2.2)
              else pairNMinus 0 (q.1, (chartK σ e b u₀ c w).2.1, q.2.1, q.2.2, (chartK σ e b u₀ c w).2.2.2.2)))
            ((chartK σ e b u₀ c w).1, (chartK σ e b u₀ c w).2.2.1, (chartK σ e b u₀ c w).2.2.2.1)‖ ≤ ε')
    (h4 : ‖fderiv ℝ
            (fun q : ℝ × Pos d × Pos d => t⁻¹ • (I1C2.Psi lam N (q.1, (chartK σ e b u₀ c w).2.1, q.2.1, q.2.2,
              (chartK σ e b u₀ c w).2.2.2.2) t 0).1)
            ((chartK σ e b u₀ c w).1, (chartK σ e b u₀ c w).2.2.1, (chartK σ e b u₀ c w).2.2.2.1) -
          fderiv ℝ (fun q : ℝ × Pos d × Pos d => q.1 • (if 0 < t
              then pairNPlus 0 (q.1, (chartK σ e b u₀ c w).2.1, q.2.1, q.2.2, (chartK σ e b u₀ c w).2.2.2.2)
              else pairNMinus 0 (q.1, (chartK σ e b u₀ c w).2.1, q.2.1, q.2.2, (chartK σ e b u₀ c w).2.2.2.2)))
            ((chartK σ e b u₀ c w).1, (chartK σ e b u₀ c w).2.2.1, (chartK σ e b u₀ c w).2.2.2.1)‖ ≤ ε') :
    ‖fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam N (chartK σ e b u₀ c w') t 0).2) w -
        ContinuousLinearMap.id ℝ (Pos d)‖ ≤ ε' * (1 + 10 / ‖w‖) ∧
      ‖fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam N (chartK σ e b u₀ c w') t 0).1) w -
        t • fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam N (chartK σ e b u₀ c w') t 0).2) w‖ ≤
        |t| * (2 * (ε' * (1 + 10 / ‖w‖))) := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hm' : ‖w‖⁻¹ • w + e ≠ 0 :=
    norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (cap_add_norm_ge e w he hcap))
  set Q := chartQ σ e b u₀ c with hQdef
  have hQ : DifferentiableAt ℝ Q w := differentiableAt_chartQ σ e b u₀ c w hw hm'
  have hL : ‖fderiv ℝ Q w‖ ≤ 1 + 10 / ‖w‖ := norm_fderiv_chartQ_le σ e b u₀ c w hσ he hc hw hcap
  let P : ℝ × Pos d × Pos d → Pos d × Pos d := fun q => I1C2.Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0
  let G : ℝ × Pos d × Pos d → Pos d := fun q => q.1 • (if 0 < t
      then pairNPlus 0 (q.1, b, q.2.1, q.2.2, u₀) else pairNMinus 0 (q.1, b, q.2.1, q.2.2, u₀))
  have hQw : 0 < (Q w).1 := hwn
  have hP : DifferentiableAt ℝ P (Q w) :=
    ((I1C2.contDiffOn_Psi lam N hb u₀ t).differentiableOn (by norm_num)).differentiableAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hQw)
  have hG : DifferentiableAt ℝ G (Q w) := by
    by_cases h0 : 0 < t
    · simp only [G, h0, ite_true, pairNPlus]
      fun_prop
    · simp only [G, h0, ite_false, pairNMinus]
      fun_prop
  have hGQ : ∀ᶠ y in 𝓝 w, G (Q y) = y := (eventually_ne_nhds hw).mono fun y hy => hif y hy
  have c3 := norm_fderiv_comp_sub_id_le (fun q => (P q).2) G Q w hP.snd hG hQ hGQ hε' h3 hL
  have c4 := norm_fderiv_comp_sub_id_le (fun q => t⁻¹ • (P q).1) G Q w (hP.fst.const_smul t⁻¹) hG hQ hGQ
    hε' h4 hL
  refine ⟨c3, ?_⟩
  have hP1 : DifferentiableAt ℝ (fun y => (P (Q y)).1) w := hP.fst.comp w hQ
  have hsm : fderiv ℝ (fun y => t⁻¹ • (P (Q y)).1) w = t⁻¹ • fderiv ℝ (fun y => (P (Q y)).1) w :=
    fderiv_const_smul hP1 t⁻¹
  have heq : fderiv ℝ (fun y => (P (Q y)).1) w - t • fderiv ℝ (fun y => (P (Q y)).2) w =
      t • ((fderiv ℝ (fun y => t⁻¹ • (P (Q y)).1) w - ContinuousLinearMap.id ℝ (Pos d)) -
        (fderiv ℝ (fun y => (P (Q y)).2) w - ContinuousLinearMap.id ℝ (Pos d))) := by
    rw [hsm, smul_sub, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul]
    abel
  show ‖fderiv ℝ (fun y => (P (Q y)).1) w - t • fderiv ℝ (fun y => (P (Q y)).2) w‖ ≤ _
  rw [heq, norm_smul, Real.norm_eq_abs]
  gcongr
  calc _ ≤ ‖fderiv ℝ (fun y => t⁻¹ • (P (Q y)).1) w - ContinuousLinearMap.id ℝ (Pos d)‖ +
        ‖fderiv ℝ (fun y => (P (Q y)).2) w - ContinuousLinearMap.id ℝ (Pos d)‖ := norm_sub_le _ _
    _ ≤ ε' * (1 + 10 / ‖w‖) + ε' * (1 + 10 / ‖w‖) := add_le_add c4 c3
    _ = 2 * (ε' * (1 + 10 / ‖w‖)) := by ring

/-- **[GLOG]** (CHARTPKG_SPLIT v1, part (b) of [CHART-PKG]; source l.6526-6536, eq:Glog). The type is the body of
`GlogP` byte for byte (checked by script, Workers/U/notes/bytefit.py). -/
theorem glogP_holds (d : ℕ) :
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : Set (PairParam d), IsCompact K → (∀ κ ∈ K, IsPairParamDomain 0 κ) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ pr : ℝ × ℝ × Pos d,
    ‖pr.2.2‖ = 1 → inner ℝ pr.2.2 (capRef d σ) = 0 → ∀ w : Pos d, ‖‖w‖⁻¹ • w - capRef d σ‖ ≤ 1 / 2 →
    chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w ∈ K →
      ‖fderiv ℝ (fun w' : Pos d =>
          (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') (σ * stepH 1000 (2 * n)) 0).2) w -
        ContinuousLinearMap.id ℝ (Pos d)‖ ≤ ε ∧
      ‖fderiv ℝ (fun w' : Pos d =>
          (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') (σ * stepH 1000 (2 * n)) 0).1) w -
        (σ * stepH 1000 (2 * n)) • fderiv ℝ (fun w' : Pos d =>
          (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') (σ * stepH 1000 (2 * n)) 0).2) w‖ ≤
        ε * stepH 1000 (2 * n) := by
  intro hd lam hlam K hK hdom ε hε
  obtain ⟨r0, hr0, hr0K⟩ : ∃ r0 : ℝ, 0 < r0 ∧ ∀ k ∈ K, r0 ≤ k.1 := by
    rcases K.eq_empty_or_nonempty with hKe | hne
    · exact ⟨1, one_pos, by simp [hKe]⟩
    · obtain ⟨k0, hk0, hmin⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
      exact ⟨k0.1, (hdom k0 hk0).1, fun k hk => hmin hk⟩
  set L := 1 + 10 / r0 with hLdef
  have hL : 0 < L := by positivity
  have hε' : 0 < ε / (2 * L) := by positivity
  have htails := I1C2.Psi_tails (H := 1000) hlam (by norm_num) hK hdom 1 one_pos (ε / (2 * L)) hε'
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  filter_upwards [h2n.eventually htails, eventually_ge_atTop 1] with n hT hn1
  intro σ hσ pr hpr1 hpr2 w hcap hKw
  have he : ‖capRef d σ‖ = 1 := by
    unfold capRef
    rw [dite_eq_left hd]
    split_ifs <;> simp
  have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    have : 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have hhpos : 0 < stepH 1000 (2 * n) := Real.rpow_pos_of_pos hNpos _
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have habs : |σ * stepH 1000 (2 * n)| = stepH 1000 (2 * n) := by
    rw [abs_mul, hσabs, one_mul, abs_of_pos hhpos]
  obtain ⟨-, -, h3, h4⟩ := hT _ hKw (σ * stepH 1000 (2 * n)) (by rw [habs, one_mul]; rfl)
    (by rw [habs]; rfl)
  obtain ⟨hp, -, hb, -⟩ := hdom _ hKw
  have hw : w ≠ 0 := norm_pos_iff.1 hp
  have hr : r0 ≤ ‖w‖ := hr0K _ hKw
  have hif : ∀ w' : Pos d, w' ≠ 0 → ‖w'‖ • (if 0 < σ * stepH 1000 (2 * n)
      then pairNPlus 0 (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w')
      else pairNMinus 0 (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w')) = w' := by
    intro w' hw'
    have hn' : ‖w'‖ ≠ 0 := norm_ne_zero_iff.2 hw'
    rcases hσ with rfl | rfl
    · rw [ite_eq_left (by rw [one_mul]; exact hhpos), pairNPlus_chartK, smul_smul, mul_inv_cancel₀ hn', one_smul]
    · rw [ite_eq_right (by rw [neg_one_mul]; exact not_lt.2 (neg_nonpos.2 hhpos.le)), pairNMinus_chartK, smul_smul,
        mul_inv_cancel₀ hn', one_smul]
  have ht : σ * stepH 1000 (2 * n) ≠ 0 := by
    rw [← abs_pos, habs]; exact hhpos
  obtain ⟨c1, c2⟩ := glog_core lam (2 * n) σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w (σ * stepH 1000 (2 * n)) ht
    hσabs.le he hpr1 hw hcap (hb rfl) hif hε'.le h3 h4
  have hLw : 1 + 10 / ‖w‖ ≤ L := by
    rw [hLdef]
    gcongr
  have hkey : ε / (2 * L) * (1 + 10 / ‖w‖) ≤ ε / 2 := by
    calc ε / (2 * L) * (1 + 10 / ‖w‖) ≤ ε / (2 * L) * L := by gcongr
      _ = ε / 2 := by field_simp
  refine ⟨c1.trans (hkey.trans (by linarith)), c2.trans ?_⟩
  rw [habs]
  calc stepH 1000 (2 * n) * (2 * (ε / (2 * L) * (1 + 10 / ‖w‖))) ≤ stepH 1000 (2 * n) * (2 * (ε / 2)) := by
        gcongr
    _ = ε * stepH 1000 (2 * n) := by ring

end KineticRiesz.Impl.LaneU.Glog
