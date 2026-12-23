module

public import KineticRiesz.Pro.ThMainSelect
public import KineticRiesz.Pro.ThMainRisk
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {u : Phase d → ℝ} {Φ Ψ : ℝ → Phase d → Phase d}

theorem support_all {P : Measure (Config d N)} (hsym : IsSymmetric P) (i : Fin N)
    (hm : P.map (fun Z => Z i) = densMeas u) (hu : Measurable u) :
    ∀ᵐ Z ∂P, ∀ j, u (Z j) ≠ 0 := by
  have hne : ∀ᵐ z ∂(densMeas u), u z ≠ 0 := by
    rw [densMeas, ae_withDensity_iff hu.ennreal_ofReal]
    exact ae_of_all _ fun z hz h => hz (by rw [h]; simp)
  rw [← hm] at hne
  have hi := ae_of_ae_map (measurable_pi_apply i).aemeasurable hne
  rw [ae_all_iff]
  intro j
  let σ := Equiv.swap i j
  have hσ : Measurable (fun Z : Config d N => Z ∘ σ) := by fun_prop
  have hj : ∀ᵐ Z ∂(P.map (fun Z => Z ∘ σ)), u (Z i) ≠ 0 := by rwa [hsym σ]
  simpa [σ] using (ae_of_ae_map hσ.aemeasurable hj)

theorem phase_diff (x y z : Phase d) {ε : ℝ} (h : ‖y-z‖ ≤ ε) :
    ‖x.1-y.1‖^2 + ‖x.2-y.2‖^2 ≤
      2 * (‖x.1-z.1‖^2 + ‖x.2-z.2‖^2) + 4 * ε^2 := by
  have aux (x y z : Pos d) (hh : ‖y-z‖ ≤ ε) :
      ‖x-y‖^2 ≤ 2 * ‖x-z‖^2 + 2 * ε^2 := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [norm_sub_rev z y] at h1
    have he := (norm_nonneg _).trans hh
    nlinarith [sq_nonneg (‖x-z‖ - ε), norm_nonneg (x-y), norm_nonneg (x-z)]
  linarith [aux x.1 y.1 z.1 ((norm_fst_le (y-z)).trans h),
    aux x.2 y.2 z.2 ((norm_snd_le (y-z)).trans h)]


theorem track_change {P : Measure (Config d N)} [IsProbabilityMeasure P]
    (hN : 0 < N) (hsym : IsSymmetric P) (i : Fin N)
    (hm : P.map (fun Z => Z i) = densMeas u) (hu : Measurable u)
    {ε : ℝ} (h : ∀ t ∈ Icc (0:ℝ) T, ∀ z, u z ≠ 0 → ‖Φ t z - Ψ t z‖ ≤ ε) :
    track s T Φ P ≤ 2 * track s T Ψ P + ENNReal.ofReal (4 * ε^2) := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold track
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  nth_rw 1 [← mul_one (ENNReal.ofReal (4 * ε ^ 2)), ← measure_univ (μ := P)]
  rw [← lintegral_const, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono_ae ?_
  filter_upwards [support_all hsym i hm hu] with Z hz
  refine iSup_le fun t => ?_
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right (le_iSup _ t) _) _)
  conv_rhs => lhs; lhs; rw [← ENNReal.ofReal_ofNat (n := 2)]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    phase_diff (particlePath (odeField s 1) T Z t j) _ _ (h t t.2 _ (hz j))
  conv_rhs at hh => rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.2 (Nat.cast_nonneg N))).trans ?_
  rw [mul_add, ← mul_assoc _ (N:ℝ), inv_mul_cancel₀ hN', one_mul, mul_left_comm]


theorem track_transfer {w : ℕ → Phase d → ℝ} (hw : ∀ j, IsProbDensity (w j))
    (hwm : ∀ j, Measurable (w j))
    {P : (n : ℕ) → Measure (Config d n)} [∀ n, IsProbabilityMeasure (P n)]
    (hsym : ∀ n, IsSymmetric (P n))
    (h1 : ∀ n, marg 1 n (P (1+n)) = prodLaw (w (1+n)) 1)
    {φ : ℕ → ℝ → Phase d → Phase d}
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0:ℝ) T, ∀ z,
            w j z ≠ 0 → ‖Φ t z - φ j t z‖ ≤ ε)
    (ht : Tendsto (fun n => track s T (φ n) (P n)) atTop (𝓝 0)) :
    Tendsto (fun n => track s T Φ (P n)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε' := ENNReal.half_pos hε.ne'
  have ht' := ENNReal.Tendsto.const_mul ht (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ⊤))
  rw [mul_zero] at ht'
  have hδ : Tendsto (fun δ : ℝ => ENNReal.ofReal (4 * δ^2)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun δ : ℝ => 4 * δ^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).pow 2).const_mul (4:ℝ)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hh
  obtain ⟨δ,hδ0,hδ'⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and (hδ.eventually_lt_const hε')).exists

  filter_upwards [eventually_gt_atTop 0, ht'.eventually_lt_const hε', he δ hδ0] with n hn hℓ hh
  obtain ⟨i,hi⟩ := first_label hw h1 n hn
  exact (track_change hn (hsym n) i hi (hwm n) hh).trans
    ((add_le_add hℓ.le hδ'.le).trans_eq (ENNReal.add_halves _))

theorem track_blend {P R : (n : ℕ) → Measure (Config d n)} {a : ℕ → ℝ}
    (ha : ∀ n, a n < 1) (ht : Tendsto (fun n => track s T Φ (P n)) atTop (𝓝 0))
    (hr : Tendsto (fun n => ENNReal.ofReal (1 - a n) * track s T Φ (R n)) atTop (𝓝 0)) :
    Tracking (fun n => n) (fun _ => odeField s 1) T
      (fun n => blend (a n) (P n) (R n)) (fun t => Φ t) := by
  have hh := ht.add hr
  rw [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
    fun n => ?_
  simp only [blend, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  exact add_le_add_left (mul_le_of_le_one_left zero_le (by simpa using (ha n).le)) _

