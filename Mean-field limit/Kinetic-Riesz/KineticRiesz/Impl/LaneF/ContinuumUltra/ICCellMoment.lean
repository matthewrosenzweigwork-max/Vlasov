module
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICLabelCost
public import KineticRiesz.Ext.ICLocal.Consumers
public import KineticRiesz.Impl.LaneI.X7gIC2Detlower

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set Metric MeasureTheory Filter KineticRiesz.Impl.LaneI
open X7gIC5
open scoped ENNReal

variable {d : ℕ}

theorem cellMoment_le (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ}, 0 < s → s + 1 < (d : ℝ) →
      ∀ {f₀ : Phase d → ℝ}, (∀ z, 0 ≤ f₀ z) → HasCompactSupport f₀ →
      ∀ {b : ℝ}, 0 < b → ∀ {f : ℝ → Phase d → ℝ}, IsSmoothRieszSol s 1 f₀ 0 b f →
      ∀ {Φ : ℝ → Phase d → Phase d}, IsSmoothCharFlow s 1 f 0 b Φ →
      ∀ {Yi : ℝ → Phase d → Phase d},
        (∀ t ∈ Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w) →
      ∀ {H : Set (Phase d)}, MeasurableSet H → ∀ ν : Pos d,
      ∀ {a B : ℝ}, 1 ≤ a → 0 ≤ B →
      (∀ z ∈ H, a ≤ accel s f Φ b z ∧ ‖z.2 - ν‖ ≤ R ∧ f₀ z ≤ B) →
      IntegrableOn (fun z => f₀ z * accel s f Φ b z) H →
      (∫⁻ p in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)),
        ENNReal.ofReal (spatialDensity (labelDensity H f₀ Yi ν p.1) p.2 ^ (((d : ℝ) + 3) / d))) ≤
      ENNReal.ofReal (C * B ^ (2 / (d : ℝ)) *
        (∫ z in H, f₀ z * accel s f Φ b z) ^ (1 + 1 / (d : ℝ))) /
        ENNReal.ofReal (a ^ (1 / (d : ℝ))) := by
  obtain ⟨Cdet, hCdet, hdet⟩ := KineticRiesz.Impl.LaneI.X7gIC2.detlower hd
  obtain ⟨Cser, hCser, hser⟩ := KineticRiesz.Pro.IC.Checked.label_determinant_bound hd
  let p : ℝ := 1 + 1 / (d : ℝ)
  let K : ℝ := 2 * (1 + (d : ℝ) * (R + 1)) + d
  have hD : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp : 0 ≤ p := by unfold p; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨Cdet * Cser * K ^ p, by positivity, ?_⟩
  intro s hs0 hsd f₀ hn hc b hb f hf Φ hΦ Yi hYi H hH ν a B ha hB hcell hJ
  let J := ∫ z in H, f₀ z * accel s f Φ b z
  let S := Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d))
  let L := fun p : ℝ × Pos d => spatialDensity (labelDensity H f₀ Yi ν p.1) p.2
  let M := fun p : ℝ × Pos d => (labelField H f₀ Yi ν b p).det ^ (1 / (d : ℝ))
  let A := ENNReal.ofReal (a ^ (1 / (d : ℝ)))
  have hJ0 : 0 ≤ J := integral_nonneg fun z => mul_nonneg (hn z)
    (X7gIC9b.accel_nonneg hb.le f Φ z)
  have hcost := labelCost_le hs0 hsd hn hc hb hf hΦ hYi hH ν ha hR
    (fun z hz => ⟨(hcell z hz).1,(hcell z hz).2.1⟩) hJ
  have hcost0 : 0 ≤ KineticRiesz.Pro.IC.Applications.labelCost a s f (labelDensity H f₀ Yi ν) ν b := by
    have hn' : ∀ t w, 0 ≤ labelDensity H f₀ Yi ν t w :=
      fun _ _ => indicator_nonneg (fun z _ => hn z) _
    unfold KineticRiesz.Pro.IC.Applications.labelCost
    exact add_nonneg (add_nonneg
      (integral_nonneg fun z => mul_nonneg (hn' b z) (by positivity))
      (integral_nonneg fun z => mul_nonneg (hn' 0 z) (by positivity)))
      (mul_nonneg hD.le (integral_nonneg fun z =>
        mul_nonneg (integral_nonneg (fun v => hn' z.1 (z.2,v))) (norm_nonneg _)))
  have hPos : 0 < a := zero_lt_one.trans_le ha
  have hmul : A * (∫⁻ q, ENNReal.ofReal (M q)) ≤
      ENNReal.ofReal (Cser * (K*J)^p) := by
    apply (hser hs0 hsd hn hc hb hf hΦ hYi hH ν hb le_rfl hPos).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hcost0 hcost hp) hCser)
  have hA0 : A ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hPos _)).ne'
  have hM :
      (∫⁻ q, ENNReal.ofReal (M q)) ≤ ENNReal.ofReal (Cser * (K*J)^p) / A := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hA0) (Or.inl ENNReal.ofReal_ne_top)).2
    rw [mul_comm]
    exact hmul
  have hrange : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0,by linarith⟩
  have hf0c : Continuous f₀ := by
    have hc' := (LaneD.SpatialDecay.contDiff_slice
      (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl,hb.le⟩) hf.smooth).continuous
    rwa [hf.initial] at hc'
  obtain ⟨Yc,R₀,B₀,hYcc,hYYc,hR₀,hB₀,hRC⟩ := X7gIC5Push.label_data hrange hn hc hb hf hΦ hYi
  have hlb := X7gIC5M.label_bounds hn H ν hRC
  have hRlab : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, labelDensity H f₀ Yi ν t w ≠ 0 →
      ‖w‖ ≤ R₀ + b * ‖ν‖ + ‖ν‖ := fun t ht => (hlb t ht).1
  have hClab : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, |labelDensity H f₀ Yi ν t w| ≤ B₀ :=
    fun t ht => (hlb t ht).2
  have hml (t : ℝ) (ht : t ∈ Icc 0 b) : Measurable (labelDensity H f₀ Yi ν t) := by
    rw [X7gIC5Int.labelDensity_congr (f₀ := f₀) H ν (hYYc t ht)]
    exact (X7gIC5Int.measurable_hl hf0c hH ν hYcc).comp (measurable_const.prodMk measurable_id)
  obtain ⟨_,_,hMpos,-⟩ := KineticRiesz.Pro.IC.Applications.labelField_regular hf0c hn hH ν le_rfl
    hYcc hYYc (show 0 ≤ R₀ + b * ‖ν‖ + ‖ν‖ by positivity) hB₀ hRlab hClab
  have hpt (q : ℝ × Pos d) (hq : q ∈ S) :
      L q ^ (((d : ℝ) + 3) / d) ≤ Cdet * B ^ (2 / (d : ℝ)) * M q := by
    have ht : q.1 ∈ Icc 0 b := Ioo_subset_Icc_self hq.1
    let h := fun v => labelDensity H f₀ Yi ν q.1 (q.2,v)
    have hh0 : ∀ v, 0 ≤ h v := fun v => indicator_nonneg (fun z _ => hn z) _
    have hhB : ∀ v, h v ≤ B := fun v => by
      unfold h labelDensity
      by_cases hmem : Yi q.1 (galShift ν q.1 (q.2,v)) ∈ H
      · rw [indicator_of_mem hmem]
        exact (hcell _ hmem).2.2
      · rw [indicator_of_notMem hmem]
        exact hB
    have hhm : Measurable h := (hml q.1 ht).comp measurable_prodMk_left
    have hhR := fun v hv => (norm_snd_le (q.2,v)).trans (hRlab q.1 ht _ hv)
    have hhC := fun v => hClab q.1 ht (q.2,v)
    have hi : Integrable h := X7gIC5Meas.integrable_of_bdd hhm hhR hhC
    have hi₂ : Integrable (fun v => ‖v‖ ^ 2 * h v) := by
      have hcont : Continuous (fun v : Pos d => ‖v‖ ^ 2) := continuous_norm.pow 2
      have hk : Integrable (fun v : Pos d => h v * ‖v‖ ^ 2) volume :=
        X7gIC5Meas.integrable_mul_cont hhm hhR hhC hcont
      simpa only [mul_comm] using hk
    have hh := hdet B h hh0 hhB hi hi₂
    simpa only [L, M, labelField, ite_eq_left hq.1, spatialDensity, h] using hh
  have hMono :
      (∫⁻ q in S, ENNReal.ofReal (L q ^ (((d : ℝ) + 3) / d))) ≤
      ∫⁻ q in S, ENNReal.ofReal (Cdet * B ^ (2 / (d : ℝ)) * M q) :=
    setLIntegral_mono' (measurableSet_Ioo.prod MeasurableSet.univ)
      (fun q hq => ENNReal.ofReal_le_ofReal (hpt q hq))
  have hdd : 0 ≤ Cdet * B ^ (2 / (d : ℝ)) := by positivity
  simp_rw [ENNReal.ofReal_mul hdd] at hMono
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hMono
  have hmS :
      (∫⁻ q in S, ENNReal.ofReal (M q)) ≤ ∫⁻ q, ENNReal.ofReal (M q) :=
    lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
  refine hMono.trans ((mul_le_mul_of_nonneg_left (hmS.trans hM) zero_le).trans_eq ?_)
  rw [← mul_div_assoc, ← ENNReal.ofReal_mul hdd, Real.mul_rpow hK hJ0]
  congr 1
  apply congrArg ENNReal.ofReal
  change (Cdet * B ^ (2 / (d : ℝ))) * (Cser * (K ^ p * J ^ p)) =
    Cdet * Cser * K ^ p * B ^ (2 / (d : ℝ)) * J ^ p
  ring

end KineticRiesz.Impl.LaneF.ContinuumUltra
