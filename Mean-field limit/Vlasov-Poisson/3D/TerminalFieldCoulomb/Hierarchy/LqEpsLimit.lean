import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqEpsCoef
import TerminalFieldCoulomb.Hierarchy.LqEpsWire

/-!
# The `ε → 0` limit at fixed cut-off `χ` (`hier_smooth_regularity`, the corresponding source passage), primitives
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Prim

variable {k : ℕ}

theorem fderiv_expWt_eq {φ H : (Fin k → Phase1) → ℝ} {Z : Fin k → Phase1}
    (hφ : DifferentiableAt ℝ φ Z) (hH : DifferentiableAt ℝ H Z) :
    fderiv ℝ (expWt φ H) Z = Real.exp (φ Z) • fderiv ℝ H Z +
      H Z • (Real.exp (φ Z) • fderiv ℝ φ Z) :=
  (hasFDerivAt_expWt hφ hH).fderiv

theorem continuous_fderiv_expWt {φ : (Fin k → Phase1) → ℝ} {Hc : ℝ → (Fin k → Phase1) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hHc : Continuous (uncurry Hc))
    (hHd : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (Hc p.1) p.2)
    (hH1 : ∀ s, ContDiff ℝ 1 (Hc s)) :
    Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (expWt φ (Hc p.1)) p.2 := by
  have : (fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (expWt φ (Hc p.1)) p.2) = fun p =>
      Real.exp (φ p.2) • fderiv ℝ (Hc p.1) p.2 +
        Hc p.1 p.2 • (Real.exp (φ p.2) • fderiv ℝ φ p.2) := by
    funext p
    exact fderiv_expWt_eq ((hφ.differentiable one_ne_zero) _) ((hH1 p.1).differentiable one_ne_zero _)
  rw [this]
  have hDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have he : Continuous fun p : ℝ × (Fin k → Phase1) => Real.exp (φ p.2) :=
    Real.continuous_exp.comp (hφ.continuous.comp continuous_snd)
  exact (he.smul hHd).add (hHc.smul (he.smul (hDφ.comp continuous_snd)))

theorem measurable_clm_pair {α : Type*} [MeasurableSpace α] {g : α → (Fin k → Phase1) →L[ℝ] ℝ}
    {w : α → Fin k → Phase1} (hg : Measurable g) (hw : Measurable w) :
    Measurable fun x => g x (w x) := by
  have hc : Continuous fun q : ((Fin k → Phase1) →L[ℝ] ℝ) × (Fin k → Phase1) => q.1 q.2 :=
    isBoundedBilinearMap_apply.continuous
  exact hc.measurable.comp (hg.prodMk hw)

/-- The consumer's inner integral: `∫ (χ · a(r, ·) + bd(χ; r, ·))`. -/
noncomputable def lqEllInt (ν : ℝ) (φ χ : (Fin k → Phase1) → ℝ) (ψ : Space → ℝ) (ζ a : ℝ) (N : ℕ)
    (E : ℝ → Space → Space) (Hc : ℝ → (Fin k → Phase1) → ℝ)
    (Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space) (Bc : ℝ → (Fin k → Phase1) → ℝ)
    (p₁ p₂ pΦ pG : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ z, (χ z * lqA ν φ (Hc r) (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) p₁ p₂ z +
    lqBd ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) p₁ pΦ pG z)

end Prim


section Family

variable {k : ℕ} {ψ : Space → ℝ} {ζ a : ℝ} {N : ℕ} {E : ℝ → Space → Space}

/-- The scalar families `(Θ_ε', Θ_ε'', Φ_{Θ_ε}, G_{Θ_ε})` and their limits. -/
noncomputable def lqPfam (q : ℝ) (ε : ℝ) : Fin 4 → ℝ → ℝ :=
  ![thP1 q ε, thP2 q ε, thPΦ q ε, thPG q ε]

noncomputable def lqPlim (q : ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun x => q * x ^ (q - 1), fun x => q * (q - 1) * x ^ (q - 2), fun x => (q - 2) * x ^ q,
    fun x => (q - 1) * x ^ q]

set_option maxHeartbeats 1000000 in
theorem lq_slice_family {T ν : ℝ} (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    (hE : Continuous (uncurry E))
    {Hc : ℝ → (Fin k → Phase1) → ℝ} {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space}
    {Bc Mc : ℝ → (Fin k → Phase1) → ℝ}
    (hHc : Continuous (uncurry Hc))
    (hHd : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (Hc p.1) p.2)
    (hH2 : ∀ s, ContDiff ℝ 2 (Hc s)) (hH0 : ∀ s ∈ Icc 0 T, ∀ Z, 0 ≤ Hc s Z)
    (hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i)
    (hCm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cc p.1 p.2 i)
    (hBm : Measurable fun p : ℝ × (Fin k → Phase1) => Bc p.1 p.2)
    (hMc : Continuous (uncurry Mc))
    (hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jc r Z i‖ ≤ Mc r Z ∧ ‖Cc r Z i‖ ≤ Mc r Z) ∧ |Bc r Z| ≤ Mc r Z)
    {φ χ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ) (hχ : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) {q : ℝ} (hq : 2 ≤ q) :
    ∃ c : ℝ,
      (∀ ε ∈ Ioc (0 : ℝ) 1, Measurable fun r => ∫ z, ∑ j, lqCoefs ν φ (Hc r) χ
        (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z * lqPfam q ε j (expWt φ (Hc r) z)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Icc 0 T, |∫ z, ∑ j, lqCoefs ν φ (Hc r) χ
        (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z * lqPfam q ε j (expWt φ (Hc r) z)| ≤ c) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Icc 0 T,
        lqEllAt ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r)
          (thP1 q ε) (thP2 q ε) (thPΦ q ε) (thPG q ε) =
        ∫ z, ∑ j, lqCoefs ν φ (Hc r) χ
        (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z * lqPfam q ε j (expWt φ (Hc r) z)) ∧
      (∀ r ∈ Icc 0 T, Tendsto (fun ε => ∫ z, ∑ j, lqCoefs ν φ (Hc r) χ
        (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z * lqPfam q ε j (expWt φ (Hc r) z))
        (𝓝[>] 0) (𝓝 (∫ z, ∑ j, lqCoefs ν φ (Hc r) χ
        (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z * lqPlim q j (expWt φ (Hc r) z)))) := by
  have hmc := isAddHaar_volume_markCarrier k
  have hH1 : ∀ s, ContDiff ℝ 1 (Hc s) := fun s => (hH2 s).of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hKc : IsCompact (tsupport χ) := hχc
  have hrfc : Continuous fun p : ℝ × (Fin k → Phase1) => retField ψ ζ a N E p.1 p.2 :=
    continuous_retField hψ hζ ha hE
  have hDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hDF := continuous_fderiv_expWt hφ1 hHc hHd hH1
  have he : Continuous fun p : ℝ × (Fin k → Phase1) => Real.exp (φ p.2) :=
    Real.continuous_exp.comp (hφ.continuous.comp continuous_snd)
  have hFc : Continuous fun p : ℝ × (Fin k → Phase1) => expWt φ (Hc p.1) p.2 := he.mul hHc
  set κ : ℝ := ∑ i : Fin k, ‖(vIn i : Space →L[ℝ] (Fin k → Phase1))‖ with hκ
  have hHc' : Continuous fun p : ℝ × (Fin k → Phase1) => Hc p.1 p.2 := hHc
  have hMc' : Continuous fun p : ℝ × (Fin k → Phase1) => Mc p.1 p.2 := hMc
  have hKm : Measurable fun p : ℝ × (Fin k → Phase1) =>
      ∑ i, vIn i (Jc p.1 p.2 i + Cc p.1 p.2 i) :=
    Finset.measurable_sum _ fun i _ => (vIn i).continuous.measurable.comp ((hJm i).add (hCm i))
  have hKb : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      ‖∑ i, vIn i (Jc r Z i + Cc r Z i)‖ ≤ κ * (2 * |Mc r Z|) ∧ |Bc r Z| ≤ |Mc r Z| := by
    intro r hr
    filter_upwards [hbd r hr] with Z hZ
    exact ⟨norm_Kflux_le (Jc r Z) (Cc r Z) (M := |Mc r Z|)
      (fun i => (hZ.1 i).1.trans (le_abs_self _)) (fun i => (hZ.1 i).2.trans (le_abs_self _)),
      hZ.2.trans (le_abs_self _)⟩
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hKc).exists_bound_of_continuousOn
    hFc.continuousOn
  have hFR : ∀ r ∈ Icc 0 T, ∀ z ∈ tsupport χ, |expWt φ (Hc r) z| ≤ R := fun r hr z hz => by
    have := hR (r, z) ⟨hr, hz⟩; simpa [Real.norm_eq_abs] using this
  have hF0 : ∀ r ∈ Icc 0 T, ∀ z, 0 ≤ expWt φ (Hc r) z := fun r hr z =>
    mul_nonneg (Real.exp_pos _).le (hH0 r hr z)
  obtain ⟨C, hC0, hCb⟩ := thetaEps_family_bounds hq R
  have bound_of : ∀ W : ℝ × (Fin k → Phase1) → ℝ, Continuous W →
      ∃ c, ∀ r ∈ Icc 0 T, ∀ z ∈ tsupport χ, W (r, z) ≤ c := fun W hW => by
    obtain ⟨c, hc⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hKc).exists_bound_of_continuousOn
      hW.continuousOn
    exact ⟨c, fun r hr z hz => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hc (r, z) ⟨hr, hz⟩)⟩
  have hSφ : Continuous fun z : Fin k → Phase1 => ∑ i, ∑ c, (fderiv ℝ φ z (velBasis i c)) ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
      (hDφ.clm_apply continuous_const).pow 2
  have hSF : Continuous fun p : ℝ × (Fin k → Phase1) =>
      ∑ i, ∑ c, (fderiv ℝ (expWt φ (Hc p.1)) p.2 (velBasis i c)) ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
      (hDF.clm_apply continuous_const).pow 2
  have hSDH : Continuous fun p : ℝ × (Fin k → Phase1) =>
      ∑ i, ∑ c, |fderiv ℝ (Hc p.1) p.2 (velBasis i c) * fderiv ℝ χ p.2 (velBasis i c)| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
      ((hHd.clm_apply continuous_const).mul
        ((hDχ.comp continuous_snd).clm_apply continuous_const)).abs
  have hdiffc : ∀ (i : Fin k) (c : Fin 3), Continuous fun z => lqDiffC φ χ i c z := fun i c =>
    ((hDχ.clm_apply continuous_const).mul (hDφ.clm_apply continuous_const)).add
      (hχ.continuous.mul ((hD2.clm_apply continuous_const).clm_apply continuous_const))
  have hDφp : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ φ p.2 := hDφ.comp continuous_snd
  have hDχp : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ χ p.2 := hDχ.comp continuous_snd
  have hχp : Continuous fun p : ℝ × (Fin k → Phase1) => χ p.2 := hχ.continuous.comp continuous_snd
  have hSφp : Continuous fun p : ℝ × (Fin k → Phase1) =>
      ∑ i, ∑ c, (fderiv ℝ φ p.2 (velBasis i c)) ^ 2 := hSφ.comp continuous_snd
  -- the five bounds
  obtain ⟨c1, hc1⟩ := bound_of (fun p => |χ p.2| * (|ν| * R * (∑ i, ∑ c, (fderiv ℝ φ p.2 (velBasis i c)) ^ 2) +
      R * |fderiv ℝ φ p.2 (retField ψ ζ a N E p.1 p.2)| +
      Real.exp (φ p.2) * (‖fderiv ℝ φ p.2‖ * (κ * (2 * |Mc p.1 p.2|))) +
      Real.exp (φ p.2) * |Mc p.1 p.2|)) (by fun_prop)
  obtain ⟨c5, hc5⟩ := bound_of (fun p => Real.exp (φ p.2) * (|Hc p.1 p.2| *
      |fderiv ℝ χ p.2 (retField ψ ζ a N E p.1 p.2)| +
      |ν| * (∑ i, ∑ c, |fderiv ℝ (Hc p.1) p.2 (velBasis i c) * fderiv ℝ χ p.2 (velBasis i c)|) +
      ‖fderiv ℝ χ p.2‖ * (κ * (2 * |Mc p.1 p.2|)))) (by fun_prop)
  obtain ⟨c2, hc2⟩ := bound_of (fun p => |χ p.2| * (|ν| *
      (∑ i, ∑ c, (fderiv ℝ (expWt φ (Hc p.1)) p.2 (velBasis i c)) ^ 2) +
      Real.exp (φ p.2) * (‖fderiv ℝ (expWt φ (Hc p.1)) p.2‖ * (κ * (2 * |Mc p.1 p.2|)))))
    (by fun_prop)
  obtain ⟨cd, hcd⟩ := bound_of (fun p => ∑ i : Fin k, ∑ c : Fin 3, |lqDiffC φ χ i c p.2|)
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
      ((hdiffc i c).comp continuous_snd).abs)
  obtain ⟨c4, hc4⟩ := bound_of (fun p => |fderiv ℝ χ p.2 (retField ψ ζ a N E p.1 p.2)|)
    (((hDχp.clm_apply hrfc)).abs)
  have hz0 : ∀ z, z ∉ tsupport χ → χ z = 0 ∧ fderiv ℝ χ z = 0 := fun z hz =>
    ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz⟩
  have hAz : ∀ (r : ℝ) (j : Fin 4) (z : Fin k → Phase1), z ∉ tsupport χ →
      lqCoefs ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z = 0 := by
    intro r j z hz
    obtain ⟨h1, h2⟩ := hz0 z hz
    fin_cases j <;> simp [lqCoefs, lqCb1, lqCb2, lqCc1, lqDiffC, h1, h2]
  have hb1 : ∀ r ∈ Icc 0 T, ∀ᵐ z ∂(volume : Measure (Fin k → Phase1)),
      |lqCb1 ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) z| ≤ |c1| := by
    intro r hr; filter_upwards [hKb r hr] with z hz
    by_cases h : z ∈ tsupport χ
    · exact (abs_lqCb1_le ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) z
        (hFR r hr z h) hz.1 hz.2).trans ((hc1 r hr z h).trans (le_abs_self _))
    · simp [lqCb1, (hz0 z h).1]
  have hb5 : ∀ r ∈ Icc 0 T, ∀ᵐ z ∂(volume : Measure (Fin k → Phase1)),
      |lqCc1 ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) z| ≤ |c5| := by
    intro r hr; filter_upwards [hKb r hr] with z hz
    by_cases h : z ∈ tsupport χ
    · exact (abs_lqCc1_le ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) z
        hz.1).trans ((hc5 r hr z h).trans (le_abs_self _))
    · simp [lqCc1, (hz0 z h).2]
  have hb2 : ∀ r ∈ Icc 0 T, ∀ᵐ z ∂(volume : Measure (Fin k → Phase1)),
      |lqCb2 ν φ (Hc r) χ (Jc r) (Cc r) z| ≤ |c2| := by
    intro r hr; filter_upwards [hKb r hr] with z hz
    by_cases h : z ∈ tsupport χ
    · exact (abs_lqCb2_le ν φ (Hc r) χ (Jc r) (Cc r) z hz.1).trans
        ((hc2 r hr z h).trans (le_abs_self _))
    · simp [lqCb2, (hz0 z h).1]
  have hbdd : ∀ r ∈ Icc 0 T, ∀ (i : Fin k) (c : Fin 3), ∀ z,
      |lqDiffC φ χ i c z| ≤ |cd| := by
    intro r hr i c z
    by_cases h : z ∈ tsupport χ
    · refine le_trans ?_ ((hcd r hr z h).trans (le_abs_self _))
      refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin k => ∑ c : Fin 3, |lqDiffC φ χ i c z|)
        (fun i _ => Finset.sum_nonneg fun c _ => abs_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun c : Fin 3 => |lqDiffC φ χ i c z|)
        (fun c _ => abs_nonneg _) (Finset.mem_univ c)
    · obtain ⟨h1, h2⟩ := hz0 z h
      simp [lqDiffC, h1, h2]
  have hb3 : ∀ r ∈ Icc 0 T, ∀ z, |-ν * ∑ i : Fin k, ∑ c : Fin 3, lqDiffC φ χ i c z| ≤
      |ν| * (k * 3 * |cd|) := by
    intro r hr z
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i : Fin k, |∑ c : Fin 3, lqDiffC φ χ i c z| ≤ 3 * |cd| := fun i =>
      (Finset.abs_sum_le_sum_abs _ _).trans (by
        refine (Finset.sum_le_sum fun c _ => hbdd r hr i c z).trans ?_
        simp)
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    simp [mul_comm, mul_left_comm]
  have hb4 : ∀ r ∈ Icc 0 T, ∀ z, |-fderiv ℝ χ z (retField ψ ζ a N E r z)| ≤ |c4| := by
    intro r hr z
    rw [abs_neg]
    by_cases h : z ∈ tsupport χ
    · exact (hc4 r hr z h).trans (le_abs_self _)
    · simp [(hz0 z h).2]
  -- joint measurability of the coefficients
  have hSDH' : Continuous fun p : ℝ × (Fin k → Phase1) =>
      ∑ i, ∑ c, fderiv ℝ (Hc p.1) p.2 (velBasis i c) * fderiv ℝ χ p.2 (velBasis i c) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
      (hHd.clm_apply continuous_const).mul ((hDχp).clm_apply continuous_const)
  have hm_φK : Measurable fun p : ℝ × (Fin k → Phase1) =>
      fderiv ℝ φ p.2 (∑ i, vIn i (Jc p.1 p.2 i + Cc p.1 p.2 i)) :=
    measurable_clm_pair hDφp.measurable hKm
  have hm_FK : Measurable fun p : ℝ × (Fin k → Phase1) =>
      fderiv ℝ (expWt φ (Hc p.1)) p.2 (∑ i, vIn i (Jc p.1 p.2 i + Cc p.1 p.2 i)) :=
    measurable_clm_pair hDF.measurable hKm
  have hm_χK : Measurable fun p : ℝ × (Fin k → Phase1) =>
      fderiv ℝ χ p.2 (∑ i, vIn i (Jc p.1 p.2 i + Cc p.1 p.2 i)) :=
    measurable_clm_pair hDχp.measurable hKm
  have hm_cc1 : Measurable fun p : ℝ × (Fin k → Phase1) =>
      lqCc1 ν φ (Hc p.1) χ (retField ψ ζ a N E p.1) (Jc p.1) (Cc p.1) p.2 := by
    have : (fun p : ℝ × (Fin k → Phase1) =>
        lqCc1 ν φ (Hc p.1) χ (retField ψ ζ a N E p.1) (Jc p.1) (Cc p.1) p.2) = fun p =>
        Real.exp (φ p.2) * (Hc p.1 p.2 * fderiv ℝ χ p.2 (retField ψ ζ a N E p.1 p.2) -
          ν * ∑ i, ∑ c, fderiv ℝ (Hc p.1) p.2 (velBasis i c) * fderiv ℝ χ p.2 (velBasis i c) +
          fderiv ℝ χ p.2 (∑ i, vIn i (Jc p.1 p.2 i + Cc p.1 p.2 i))) := by
      funext p
      unfold lqCc1
      rw [apply_fluxA ν (Hc p.1) _ _ _ _ (fderiv ℝ χ p.2)]
    rw [this]
    exact he.measurable.mul ((((hHc'.mul (hDχp.clm_apply hrfc)).sub
      (continuous_const.mul hSDH')).measurable).add hm_χK)
  have hm_cb1 : Measurable fun p : ℝ × (Fin k → Phase1) =>
      lqCb1 ν φ (Hc p.1) χ (retField ψ ζ a N E p.1) (Jc p.1) (Cc p.1) (Bc p.1) p.2 := by
    unfold lqCb1 expWt
    exact hχp.measurable.mul ((((continuous_const.mul (he.mul hHc') |>.mul hSφp).measurable).add
      ((he.mul hHc').mul (hDφp.clm_apply hrfc)).measurable).add (he.measurable.mul hm_φK) |>.add
      (he.measurable.mul hBm))
  have hm_cb2 : Measurable fun p : ℝ × (Fin k → Phase1) =>
      lqCb2 ν φ (Hc p.1) χ (Jc p.1) (Cc p.1) p.2 := by
    unfold lqCb2
    exact hχp.measurable.mul (((continuous_const.mul hSF).measurable).add
      (he.measurable.mul hm_FK))
  have hAm : ∀ j : Fin 4, Measurable fun p : ℝ × (Fin k → Phase1) =>
      lqCoefs ν φ (Hc p.1) χ (retField ψ ζ a N E p.1) (Jc p.1) (Cc p.1) (Bc p.1) j p.2 := by
    intro j
    fin_cases j
    · exact hm_cb1.add hm_cc1
    · exact hm_cb2
    · exact (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _
        fun c _ => (hdiffc i c).comp continuous_snd)).measurable
    · exact (hDχp.clm_apply hrfc).neg.measurable
  -- scalar family facts
  have hpc : ∀ j : Fin 4, ∀ ε ∈ Ioc (0 : ℝ) 1, Continuous (lqPfam q ε j) := by
    intro j ε hε
    fin_cases j
    · exact continuous_thP1 hε.1
    · exact continuous_thP2 hε.1
    · exact continuous_thPΦ hε.1
    · exact continuous_thPG hε.1
  have hpb : ∀ j : Fin 4, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x, |x| ≤ R → |lqPfam q ε j x| ≤ C := by
    intro j ε hε x hx
    obtain ⟨h1, h2, h3, h4⟩ := hCb ε hε x hx
    fin_cases j
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hpl : ∀ j : Fin 4, ∀ x, 0 ≤ x →
      Tendsto (fun ε => lqPfam q ε j x) (𝓝[>] 0) (𝓝 (lqPlim q j x)) := by
    intro j x hx
    fin_cases j
    · exact tendsto_deriv_thetaEps hq hx
    · exact tendsto_deriv_deriv_thetaEps hq hx
    · exact tendsto_thPΦ hq hx
    · exact tendsto_thPG hq hx
  set cvec : Fin 4 → ℝ := ![|c1| + |c5|, |c2|, |ν| * (k * 3 * |cd|), |c4|] with hcvec
  have hcm : ∀ r ∈ Icc 0 T, ∀ (j : Fin 4), ∀ᵐ z ∂(volume : Measure (Fin k → Phase1)),
      |lqCoefs ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z| ≤ cvec j := by
    intro r hr j
    fin_cases j
    · filter_upwards [hb1 r hr, hb5 r hr] with z h1 h5
      exact (abs_add_le _ _).trans (add_le_add h1 h5)
    · filter_upwards [hb2 r hr] with z h2 using h2
    · exact ae_of_all _ fun z => hb3 r hr z
    · exact ae_of_all _ fun z => hb4 r hr z
  have hFr : ∀ r, Continuous fun z => expWt φ (Hc r) z := fun r =>
    hFc.comp (continuous_const.prodMk continuous_id)
  have hsl : ∀ (j : Fin 4) (r : ℝ), Measurable fun z =>
      lqCoefs ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z := fun j r =>
    (hAm j).comp measurable_prodMk_left
  have hdct : ∀ r ∈ Icc 0 T, Tendsto (fun ε => ∫ z, ∑ j, lqCoefs ν φ (Hc r) χ
        (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z * lqPfam q ε j (expWt φ (Hc r) z))
        (𝓝[>] 0) (𝓝 (∫ z, ∑ j, lqCoefs ν φ (Hc r) χ
        (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z * lqPlim q j (expWt φ (Hc r) z))) ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, |∫ z, ∑ j, lqCoefs ν φ (Hc r) χ
        (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z * lqPfam q ε j (expWt φ (Hc r) z)| ≤
        |(∑ j, |cvec j|) * C| * ((volume : Measure (Fin k → Phase1)) (tsupport χ)).toReal := fun r hr =>
    dct_four (μ := (volume : Measure (Fin k → Phase1))) hKc
      (a := lqCoefs ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r)) (c := cvec)
      (fun j => hsl j r) (fun j z hz => hAz r j z hz) (hcm r hr) (hFr r) hC0 (hFR r hr)
      (fun z _ => hF0 r hr z) hpc hpb hpl
  refine ⟨|(∑ j, |cvec j|) * C| * (volume (tsupport χ)).toReal, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    have hjm : Measurable fun p : ℝ × (Fin k → Phase1) => ∑ j, lqCoefs ν φ (Hc p.1) χ
        (retField ψ ζ a N E p.1) (Jc p.1) (Cc p.1) (Bc p.1) j p.2 *
        lqPfam q ε j (expWt φ (Hc p.1) p.2) :=
      Finset.measurable_sum _ fun j _ => (hAm j).mul ((hpc j ε hε).measurable.comp hFc.measurable)
    exact (hjm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Fin k → Phase1)))).measurable
  · intro ε hε r hr
    exact (hdct r hr).2 ε hε
  · intro ε hε r hr
    have hFR' := hFR r hr
    have h1 : Integrable fun Z => lqCb1 ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) Z *
        thP1 q ε (expWt φ (Hc r) Z) :=
      integrable_coef_p hKc (hm_cb1.comp measurable_prodMk_left)
        (fun z hz => by simp [lqCb1, (hz0 z hz).1]) (hb1 r hr)
        (hFr r) hFR' (continuous_thP1 hε.1) (fun x hx => (hCb ε hε x hx).1)
    have h2 : Integrable fun Z => lqCb2 ν φ (Hc r) χ (Jc r) (Cc r) Z *
        thP2 q ε (expWt φ (Hc r) Z) :=
      integrable_coef_p hKc (hm_cb2.comp measurable_prodMk_left)
        (fun z hz => by simp [lqCb2, (hz0 z hz).1]) (hb2 r hr)
        (hFr r) hFR' (continuous_thP2 hε.1) (fun x hx => (hCb ε hε x hx).2.1)
    have h3 : ∀ (i : Fin k) (c : Fin 3), Integrable fun Z => lqDiffC φ χ i c Z *
        thPΦ q ε (expWt φ (Hc r) Z) := fun i c =>
      integrable_coef_p hKc (hdiffc i c).measurable
        (fun z hz => by simp [lqDiffC, (hz0 z hz).1, (hz0 z hz).2])
        (ae_of_all _ fun z => hbdd r hr i c z)
        (hFr r) hFR' (continuous_thPΦ hε.1) (fun x hx => (hCb ε hε x hx).2.2.1)
    have h4 : Integrable fun Z => fderiv ℝ χ Z (retField ψ ζ a N E r Z) *
        thPG q ε (expWt φ (Hc r) Z) :=
      integrable_coef_p hKc ((hDχp.clm_apply hrfc).measurable.comp measurable_prodMk_left)
        (fun z hz => by simp [(hz0 z hz).2])
        (ae_of_all _ fun z => by simpa using hb4 r hr z)
        (hFr r) hFR' (continuous_thPG hε.1) (fun x hx => (hCb ε hε x hx).2.2.2)
    have h5 : Integrable fun Z => lqCc1 ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) Z *
        thP1 q ε (expWt φ (Hc r) Z) :=
      integrable_coef_p hKc (hm_cc1.comp measurable_prodMk_left)
        (fun z hz => by simp [lqCc1, (hz0 z hz).2]) (hb5 r hr)
        (hFr r) hFR' (continuous_thP1 hε.1) (fun x hx => (hCb ε hε x hx).1)
    rw [lqEllAt_eq_integral ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r)
      (thP1 q ε) (thP2 q ε) (thPΦ q ε) (thPG q ε) h1 h2 h3 h4 h5]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    exact chi_lqA_add_lqBd_eq ν φ (Hc r) χ _ (Jc r) (Cc r) (Bc r) _ _ _ _ Z
  · intro r hr
    exact (hdct r hr).1

end Family

end TerminalFieldCoulomb.Hierarchy
