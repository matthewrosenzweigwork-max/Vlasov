module

public import KineticRiesz.Shared.Vlasov
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# A:charFlow — the characteristic flow of `(x, v) ↦ (v, F t x)` preserves Lebesgue measure

Shared transport node (coordinator option (b)). Proof-route deviation from the source's
"zero divergence" argument (l.8649-8650): Lie–Trotter splitting into measure-preserving shears
and kicks, pointwise convergence by a discrete Gronwall estimate, and identification of the
pushed-forward measure through compactly supported test functions.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ} {T : ℝ} {F : ℝ → Pos d → Pos d} {Φ : ℝ → Phase d → Phase d}

/-- Components of the characteristic ODE. -/
theorem charFlow_hasDeriv_fst
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun u => (Φ u z).1) (Φ t z).2 (Icc 0 T) t := by
  have := (hasFDerivAt_fst (𝕜 := ℝ) (p := Φ t z)).comp_hasDerivWithinAt t (hΦ z t ht)
  simpa [Function.comp_def] using this

theorem charFlow_hasDeriv_snd
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun u => (Φ u z).2) (F t (Φ t z).1) (Icc 0 T) t := by
  have := (hasFDerivAt_snd (𝕜 := ℝ) (p := Φ t z)).comp_hasDerivWithinAt t (hΦ z t ht)
  simpa [Function.comp_def] using this

theorem charFlow_vel_sub {B : ℝ≥0}
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    ‖(Φ s z).2 - (Φ a z).2‖ ≤ B * (s - a) := by
  have hsub : Icc a s ⊆ Icc 0 T := Icc_subset_Icc ha hs
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u => (Φ u z).2) (f' := fun u => F u (Φ u z).1)
    (fun u hu => (charFlow_hasDeriv_snd hΦ z (hsub hu)).mono hsub)
    (fun u hu => hB u (hsub (Ico_subset_Icc_self hu)) _) s ⟨has, le_rfl⟩

theorem charFlow_vel_norm {B : ℝ≥0}
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B) (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (z : Phase d) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    ‖(Φ s z).2‖ ≤ ‖z.2‖ + B * T := by
  have h := charFlow_vel_sub hB hΦ z le_rfl hs.1 hs.2
  rw [hΦ0, sub_zero] at h
  have : ‖(Φ s z).2‖ ≤ ‖z.2‖ + ‖(Φ s z).2 - z.2‖ := by
    have := norm_add_le z.2 ((Φ s z).2 - z.2); simpa using this
  have : (B : ℝ) * s ≤ B * T := mul_le_mul_of_nonneg_left hs.2 B.2
  linarith

theorem charFlow_pos_taylor {B : ℝ≥0}
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    ‖(Φ s z).1 - (Φ a z).1 - (s - a) • (Φ a z).2‖ ≤ B * (s - a) * (s - a) := by
  have hsub : Icc a s ⊆ Icc 0 T := Icc_subset_Icc ha hs
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u => (Φ u z).1 - (u - a) • (Φ a z).2) (f' := fun u => (Φ u z).2 - (Φ a z).2)
    (C := B * (s - a))
    (fun u hu => by
      have h1 := (charFlow_hasDeriv_fst hΦ z (hsub hu)).mono hsub
      have h2 : HasDerivWithinAt (fun u : ℝ => (u - a) • (Φ a z).2) (Φ a z).2 (Icc a s) u := by
        simpa using ((hasDerivAt_id u).sub_const a).smul_const (Φ a z).2 |>.hasDerivWithinAt
      exact h1.sub h2)
    (fun u hu => (charFlow_vel_sub hB hΦ z ha hu.1 (hu.2.le.trans hs)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hu.2]) B.2)) s ⟨has, le_rfl⟩
  rw [sub_right_comm]; simpa using key

theorem charFlow_pos_sub {B : ℝ≥0}
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B) (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    ‖(Φ s z).1 - (Φ a z).1‖ ≤ (‖z.2‖ + B * T) * (s - a) := by
  have hsub : Icc a s ⊆ Icc 0 T := Icc_subset_Icc ha hs
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u => (Φ u z).1) (f' := fun u => (Φ u z).2)
    (fun u hu => (charFlow_hasDeriv_fst hΦ z (hsub hu)).mono hsub)
    (fun u hu => charFlow_vel_norm hB hΦ0 hΦ z (hsub (Ico_subset_Icc_self hu))) s ⟨has, le_rfl⟩


/-- The phase field `(x, v) ↦ (v, F t x)` is `max 1 L`-Lipschitz. -/
theorem phaseField_lipschitz {L : ℝ≥0} {t : ℝ} (hL : LipschitzWith L (F t)) :
    LipschitzWith (max 1 L) (fun p : Phase d => (p.2, F t p.1)) := by
  have h1 : LipschitzWith 1 (fun p : Phase d => p.2) := LipschitzWith.prod_snd
  have h2 : LipschitzWith L (fun p : Phase d => F t p.1) := by
    have := hL.comp (LipschitzWith.prod_fst (α := Pos d) (β := Pos d))
    rw [mul_one] at this
    exact this
  exact h1.prodMk h2

/-- Gronwall: `dist (Φ t z) (Φ t z') ≤ dist z z' · e^{max 1 L · t}`. -/
theorem charFlow_dist_le {L : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t)) (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (z z' : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    dist (Φ t z) (Φ t z') ≤ dist z z' * Real.exp ((max 1 L : ℝ≥0) * t) := by
  have hc : ∀ y, ContinuousOn (fun u => Φ u y) (Icc 0 T) := fun y u hu =>
    (hΦ y u hu).continuousWithinAt
  have hd : ∀ y, ∀ u ∈ Ico (0 : ℝ) T, HasDerivWithinAt (fun u => Φ u y)
      ((fun u (p : Phase d) => (p.2, F u p.1)) u (Φ u y)) (Ici u) u := fun y u hu =>
    (hΦ y u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  have := dist_le_of_trajectories_ODE_of_mem (v := fun u (p : Phase d) => (p.2, F u p.1))
    (s := fun _ => univ) (K := max 1 L)
    (fun u hu => (phaseField_lipschitz (hLip u (Ico_subset_Icc_self hu))).lipschitzOnWith)
    (hc z) (hd z) (fun _ _ => trivial) (hc z') (hd z') (fun _ _ => trivial)
    (le_of_eq (by rw [hΦ0, hΦ0])) t ht
  simpa using this

theorem charFlow_continuous {L : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t)) (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : Continuous (Φ t) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Real.exp ((max 1 L : ℝ≥0) * t), (Real.exp_pos _).le⟩)
    fun z z' => ?_).continuous
  rw [mul_comm]; exact charFlow_dist_le hLip hΦ0 hΦ z z' ht

theorem charFlow_injective {L : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t)) (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : Function.Injective (Φ t) := by
  intro z z' hzz
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hc : ∀ y, ContinuousOn (fun u => Φ u y) (Icc 0 t) := fun y u hu =>
    (hΦ y u (hsub hu)).continuousWithinAt.mono hsub
  have hd : ∀ y, ∀ u ∈ Ioc (0 : ℝ) t, HasDerivWithinAt (fun u => Φ u y)
      ((fun u (p : Phase d) => (p.2, F u p.1)) u (Φ u y)) (Iic u) u := fun y u hu =>
    (hΦ y u (hsub (Ioc_subset_Icc_self hu))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ⟨hu.1, hu.2.trans ht.2⟩)
  have := ODE_solution_unique_of_mem_Icc_left (v := fun u (p : Phase d) => (p.2, F u p.1))
    (s := fun _ => univ) (K := max 1 L)
    (fun u hu => (phaseField_lipschitz (hLip u (hsub (Ioc_subset_Icc_self hu)))).lipschitzOnWith)
    (hc z) (hd z) (fun _ _ => trivial) (hc z') (hd z') (fun _ _ => trivial) hzz
    (left_mem_Icc.mpr ht.1)
  simpa [hΦ0] using this


/-- `t ↦ F t y` is interval integrable on `[a,s] ⊆ [0,T]`. -/
theorem force_intervalIntegrable {B : ℝ≥0}
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (y : Pos d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    IntervalIntegrable (fun r => F r y) volume a s := by
  have hsub : Ioc a s ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hs)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((hmeas y).mono_measure (Measure.restrict_mono hsub le_rfl)) B ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hB r (hsub hr) y

/-- Velocity increment against a frozen-position kick:
`‖V s - V a - ∫_a^s F r y dr‖ ≤ L M (s - a)` when `‖X r - y‖ ≤ M` on `[a,s]`. -/
theorem charFlow_vel_kick {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) (y : Pos d) {M : ℝ}
    (hM : ∀ r ∈ Icc a s, ‖(Φ r z).1 - y‖ ≤ M) :
    ‖(Φ s z).2 - (Φ a z).2 - ∫ r in a..s, F r y‖ ≤ L * M * (s - a) := by
  have hsub : Icc a s ⊆ Icc 0 T := Icc_subset_Icc ha hs
  set g : ℝ → Pos d := fun r => derivWithin (fun u => (Φ u z).2) (Ici r) r
  have hgm : Measurable g := measurable_derivWithin_Ici (fun u => (Φ u z).2)
  have hgeq : ∀ r ∈ Ioo a s, g r = F r (Φ r z).1 := by
    intro r hr
    have hmem : Icc (0 : ℝ) T ∈ 𝓝[Ici r] r :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt ha hr.1) (lt_of_lt_of_le hr.2 hs))
    exact ((charFlow_hasDeriv_snd hΦ z (hsub (Ioo_subset_Icc_self hr))).mono_of_mem_nhdsWithin
      hmem).derivWithin (uniqueDiffWithinAt_Ici r)
  have hae : ∀ᵐ r ∂(volume.restrict (Ioc a s)), g r = F r (Φ r z).1 := by
    have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ s := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with r hr hrs
    exact hgeq r ⟨hr.1, lt_of_le_of_ne hr.2 hrs⟩
  have hint : IntervalIntegrable (fun r => F r (Φ r z).1) volume a s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (hgm.aestronglyMeasurable.congr hae) B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hB r (hsub (Ioc_subset_Icc_self hr)) _
  have hftc : ∫ r in a..s, F r (Φ r z).1 = (Φ s z).2 - (Φ a z).2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le has
      (fun r hr => (charFlow_hasDeriv_snd hΦ z (hsub hr)).continuousWithinAt.mono hsub)
      (fun r hr => ?_) hint
    have hmem : Icc (0 : ℝ) T ∈ 𝓝[Ioi r] r :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt ha hr.1) (lt_of_lt_of_le hr.2 hs))
    exact (charFlow_hasDeriv_snd hΦ z (hsub (Ioo_subset_Icc_self hr))).mono_of_mem_nhdsWithin hmem
  rw [← hftc, ← intervalIntegral.integral_sub hint (force_intervalIntegrable hB hmeas y ha has hs)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := s) (C := L * M)
    (f := fun r => F r (Φ r z).1 - F r y) (fun r hr => by
      rw [uIoc_of_le has] at hr
      have hr' : r ∈ Icc a s := Ioc_subset_Icc_self hr
      calc ‖F r (Φ r z).1 - F r y‖ ≤ L * ‖(Φ r z).1 - y‖ := by
            rw [← dist_eq_norm, ← dist_eq_norm]; exact (hLip r (hsub hr')).dist_le_mul _ _
        _ ≤ L * M := mul_le_mul_of_nonneg_left (hM r hr') L.2)
  rwa [abs_of_nonneg (sub_nonneg.mpr has)] at this


/-! ### Splitting maps -/

/-- The free shear `(x, v) ↦ (x + h v, v)`. -/
def shearMap (h : ℝ) (p : Phase d) : Phase d := (p.1 + h • p.2, p.2)

/-- The kick `(x, v) ↦ (x, v + G x)`. -/
def kickMap (G : Pos d → Pos d) (p : Phase d) : Phase d := (p.1, p.2 + G p.1)

theorem kickMap_measurePreserving {G : Pos d → Pos d} (hG : Measurable G) :
    MeasurePreserving (kickMap G) (volume : Measure (Phase d)) volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure (Pos d))).skew_product
    (g := fun x v => v + G x) (measurable_snd.add (hG.comp measurable_fst))
    (Filter.Eventually.of_forall fun x => (measurePreserving_add_right volume (G x)).map_eq)

theorem shearMap_measurePreserving (h : ℝ) :
    MeasurePreserving (shearMap (d := d) h) (volume : Measure (Phase d)) volume := by
  rw [Measure.volume_eq_prod]
  have hS : MeasurePreserving (fun p : Pos d × Pos d => (p.1, p.2 + h • p.1))
      ((volume : Measure (Pos d)).prod volume) ((volume : Measure (Pos d)).prod volume) :=
    (MeasurePreserving.id (volume : Measure (Pos d))).skew_product
      (g := fun v x => x + h • v) (measurable_snd.add (measurable_fst.const_smul h))
      (Filter.Eventually.of_forall fun v => (measurePreserving_add_right volume (h • v)).map_eq)
  have e : shearMap (d := d) h = Prod.swap ∘ (fun p : Pos d × Pos d => (p.1, p.2 + h • p.1)) ∘
      Prod.swap := by funext p; rfl
  rw [e]
  exact Measure.measurePreserving_swap.comp (hS.comp Measure.measurePreserving_swap)


/-- The averaged kick of the `k`-th step of size `h`. -/
noncomputable def kickG (F : ℝ → Pos d → Pos d) (h : ℝ) (k : ℕ) (y : Pos d) : Pos d :=
  ∫ r in (k * h)..((k + 1) * h), F r y

/-- The Lie–Trotter scheme: `k` steps of shear-then-kick. -/
noncomputable def scheme (F : ℝ → Pos d → Pos d) (h : ℝ) : ℕ → Phase d → Phase d
  | 0 => id
  | k + 1 => fun p => kickMap (kickG F h k) (shearMap h (scheme F h k p))

theorem scheme_succ (F : ℝ → Pos d → Pos d) (h : ℝ) (k : ℕ) (p : Phase d) :
    scheme F h (k + 1) p = kickMap (kickG F h k) (shearMap h (scheme F h k p)) := by
  simp only [scheme]

/-- Step endpoints stay in `[0,T]`. -/
theorem step_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    0 ≤ (k : ℝ) * (t / n) ∧ (k : ℝ) * (t / n) ≤ ((k : ℝ) + 1) * (t / n) ∧
      ((k : ℝ) + 1) * (t / n) ≤ T := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 ≤ t / n := div_nonneg ht.1 hn'.le
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  refine ⟨mul_nonneg (Nat.cast_nonneg k) hh, by nlinarith, ?_⟩
  calc ((k : ℝ) + 1) * (t / n) ≤ n * (t / n) := mul_le_mul_of_nonneg_right hk' hh
    _ = t := by field_simp
    _ ≤ T := ht.2

theorem kickG_lipschitz {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    {h : ℝ} {k : ℕ} (h0 : 0 ≤ (k : ℝ) * h) (h1 : (k : ℝ) * h ≤ ((k : ℝ) + 1) * h)
    (h2 : ((k : ℝ) + 1) * h ≤ T) (y y' : Pos d) :
    ‖kickG F h k y - kickG F h k y'‖ ≤ L * ‖y - y'‖ * (((k : ℝ) + 1) * h - k * h) := by
  have hsub : Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) ⊆ Icc 0 T := Icc_subset_Icc h0 h2
  unfold kickG
  rw [← intervalIntegral.integral_sub (force_intervalIntegrable hB hmeas y h0 h1 h2)
    (force_intervalIntegrable hB hmeas y' h0 h1 h2)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (C := L * ‖y - y'‖)
    (f := fun r => F r y - F r y') (a := (k : ℝ) * h) (b := ((k : ℝ) + 1) * h) (fun r hr => by
      rw [uIoc_of_le h1] at hr
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (hLip r (hsub (Ioc_subset_Icc_self hr))).dist_le_mul _ _)
  rwa [abs_of_nonneg (sub_nonneg.mpr h1)] at this

theorem kickG_norm_le {B : ℝ≥0}
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    {h : ℝ} {k : ℕ} (h0 : 0 ≤ (k : ℝ) * h) (h1 : (k : ℝ) * h ≤ ((k : ℝ) + 1) * h)
    (h2 : ((k : ℝ) + 1) * h ≤ T) (y : Pos d) :
    ‖kickG F h k y‖ ≤ B * (((k : ℝ) + 1) * h - k * h) := by
  have hsub : Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) ⊆ Icc 0 T := Icc_subset_Icc h0 h2
  unfold kickG
  have := intervalIntegral.norm_integral_le_of_norm_le_const (C := (B : ℝ))
    (f := fun r => F r y) (a := (k : ℝ) * h) (b := ((k : ℝ) + 1) * h) (fun r hr => by
      rw [uIoc_of_le h1] at hr
      exact hB r (hsub (Ioc_subset_Icc_self hr)) y)
  rwa [abs_of_nonneg (sub_nonneg.mpr h1)] at this

theorem scheme_measurePreserving {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {n : ℕ} (hn : 0 < n) :
    ∀ k ≤ n, MeasurePreserving (scheme F (t / n) k) (volume : Measure (Phase d)) volume := by
  intro k
  induction k with
  | zero => intro _; exact MeasurePreserving.id volume
  | succ k ih =>
    intro hk
    obtain ⟨h0, h1, h2⟩ := step_mem ht hn (Nat.lt_of_succ_le hk)
    have hG : Measurable (kickG F (t / n) k) := by
      refine (LipschitzWith.of_dist_le' (K := L * (((k : ℝ) + 1) * (t / n) - k * (t / n)))
        fun y y' => ?_).continuous.measurable
      rw [dist_eq_norm, dist_eq_norm]
      have := kickG_lipschitz hLip hB hmeas h0 h1 h2 y y'
      linarith
    exact (kickMap_measurePreserving hG).comp ((shearMap_measurePreserving _).comp (ih (Nat.le_of_succ_le hk)))


/-- One Lie–Trotter step: local error recursion. -/
theorem scheme_err_step {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (z : Phase d) {h : ℝ} {k : ℕ} (h0 : 0 ≤ (k : ℝ) * h) (h1 : (k : ℝ) * h ≤ ((k : ℝ) + 1) * h)
    (h2 : ((k : ℝ) + 1) * h ≤ T) :
    ‖(scheme F h (k + 1) z).1 - (Φ (((k : ℝ) + 1) * h) z).1‖ ≤
        ‖(scheme F h k z).1 - (Φ ((k : ℝ) * h) z).1‖
          + h * ‖(scheme F h k z).2 - (Φ ((k : ℝ) * h) z).2‖ + B * h * h ∧
      ‖(scheme F h (k + 1) z).2 - (Φ (((k : ℝ) + 1) * h) z).2‖ ≤
        ‖(scheme F h k z).2 - (Φ ((k : ℝ) * h) z).2‖
          + L * ‖(scheme F h (k + 1) z).1 - (Φ (((k : ℝ) + 1) * h) z).1‖ * h
          + L * ((‖z.2‖ + B * T) * h) * h := by
  have hs : ((k : ℝ) + 1) * h - k * h = h := by ring
  have hh : 0 ≤ h := by linarith
  have hT : 0 ≤ T := h0.trans (h1.trans h2)
  have hV : 0 ≤ ‖z.2‖ + B * T := add_nonneg (norm_nonneg _) (mul_nonneg (NNReal.coe_nonneg B) hT)
  set P := scheme F h k z with hP
  set Q := Φ ((k : ℝ) * h) z with hQ
  set Q' := Φ (((k : ℝ) + 1) * h) z with hQ'
  have e1 : (scheme F h (k + 1) z).1 = P.1 + h • P.2 := by
    rw [scheme_succ]; rfl
  have e2 : (scheme F h (k + 1) z).2 = P.2 + kickG F h k (scheme F h (k + 1) z).1 := by
    rw [e1, scheme_succ]; rfl
  have tay := charFlow_pos_taylor hB hΦ z h0 h1 h2
  rw [hs] at tay
  have hx : ‖(scheme F h (k + 1) z).1 - Q'.1‖ ≤ ‖P.1 - Q.1‖ + h * ‖P.2 - Q.2‖ + B * h * h := by
    rw [e1]
    have : P.1 + h • P.2 - Q'.1 = (P.1 - Q.1) + h • (P.2 - Q.2) - (Q'.1 - Q.1 - h • Q.2) := by
      rw [smul_sub]; abel
    rw [this]
    have n1 := norm_sub_le ((P.1 - Q.1) + h • (P.2 - Q.2)) (Q'.1 - Q.1 - h • Q.2)
    have n2 := norm_add_le (P.1 - Q.1) (h • (P.2 - Q.2))
    rw [norm_smul, Real.norm_of_nonneg hh] at n2
    linarith
  refine ⟨hx, ?_⟩
  have kick := charFlow_vel_kick hLip hB hmeas hΦ z h0 h1 h2 Q'.1
    (M := (‖z.2‖ + B * T) * h) (fun r hr => by
      have := charFlow_pos_sub hB hΦ0 hΦ z (h0.trans hr.1) hr.2 h2
      rw [norm_sub_rev]
      calc ‖Q'.1 - (Φ r z).1‖ ≤ (‖z.2‖ + B * T) * (((k : ℝ) + 1) * h - r) := this
        _ ≤ (‖z.2‖ + B * T) * h := mul_le_mul_of_nonneg_left (by linarith [hr.1]) hV)
  rw [hs] at kick
  have kick' : ‖Q'.2 - Q.2 - kickG F h k Q'.1‖ ≤ L * ((‖z.2‖ + B * T) * h) * h := kick
  have lip := kickG_lipschitz hLip hB hmeas h0 h1 h2 (scheme F h (k + 1) z).1 Q'.1
  rw [hs] at lip
  rw [e2]
  set X := (scheme F h (k + 1) z).1
  have : P.2 + kickG F h k X - Q'.2 =
      (P.2 - Q.2) + (kickG F h k X - kickG F h k Q'.1) - (Q'.2 - Q.2 - kickG F h k Q'.1) := by
    abel
  rw [this]
  have n1 := norm_sub_le ((P.2 - Q.2) + (kickG F h k X - kickG F h k Q'.1))
    (Q'.2 - Q.2 - kickG F h k Q'.1)
  have n2 := norm_add_le (P.2 - Q.2) (kickG F h k X - kickG F h k Q'.1)
  linarith

/-- Discrete Gronwall for the Lie–Trotter scheme. -/
theorem scheme_err {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {n : ℕ} (hn : 0 < n) :
    ∀ k ≤ n, ‖(scheme F (t / n) k z).1 - (Φ ((k : ℝ) * (t / n)) z).1‖
        + ‖(scheme F (t / n) k z).2 - (Φ ((k : ℝ) * (t / n)) z).2‖ ≤
      (B + L * B * T + L * (‖z.2‖ + B * T)) * (t / n) * (t / n) * k *
        (1 + (1 + L + L * T) * (t / n)) ^ k := by
  set h := t / n with hhdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 ≤ h := div_nonneg ht.1 hn'.le
  have hhT : h ≤ T := by
    calc h ≤ t := div_le_self ht.1 (by exact_mod_cast hn)
      _ ≤ T := ht.2
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hL := NNReal.coe_nonneg L
  have hBn := NNReal.coe_nonneg B
  have hV : 0 ≤ ‖z.2‖ + B * T := add_nonneg (norm_nonneg _) (mul_nonneg hBn hT)
  set A : ℝ := 1 + L + L * T with hA
  set D : ℝ := B + L * B * T + L * (‖z.2‖ + B * T) with hD
  have hA0 : 0 ≤ A := by positivity
  have hD0 : 0 ≤ D := by positivity
  intro k
  induction k with
  | zero =>
    intro _
    simp [scheme, hΦ0]
  | succ k ih =>
    intro hk
    obtain ⟨h0, h1, h2⟩ := step_mem ht hn (Nat.lt_of_succ_le hk)
    have ih := ih (Nat.le_of_succ_le hk)
    obtain ⟨hx, hv⟩ := scheme_err_step hLip hB hmeas hΦ0 hΦ z h0 h1 h2
    push_cast
    set ex := ‖(scheme F h k z).1 - (Φ ((k : ℝ) * h) z).1‖
    set ev := ‖(scheme F h k z).2 - (Φ ((k : ℝ) * h) z).2‖
    set ex' := ‖(scheme F h (k + 1) z).1 - (Φ (((k : ℝ) + 1) * h) z).1‖
    set ev' := ‖(scheme F h (k + 1) z).2 - (Φ (((k : ℝ) + 1) * h) z).2‖
    have hex : 0 ≤ ex := norm_nonneg _
    have hev : 0 ≤ ev := norm_nonneg _
    have i1 : ex' * (L * h) ≤ (ex + h * ev + B * h * h) * (L * h) :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    have i2 : L * h * ev * h ≤ L * h * ev * T := mul_le_mul_of_nonneg_left hhT (by positivity)
    have i3 : L * B * h * h * h ≤ L * B * h * h * T :=
      mul_le_mul_of_nonneg_left hhT (by positivity)
    have i4 : 0 ≤ h * ex * (1 + L * T) := by positivity
    have i5 : 0 ≤ L * h * ev := by positivity
    have hrec : ex' + ev' ≤ (1 + A * h) * (ex + ev) + D * h * h := by
      rw [hA, hD]; linarith
    have hq : 1 ≤ 1 + A * h := by nlinarith
    have hpow : 1 ≤ (1 + A * h) ^ (k + 1) := one_le_pow₀ hq
    have hDh : 0 ≤ D * h * h := by positivity
    calc ex' + ev' ≤ (1 + A * h) * (ex + ev) + D * h * h := hrec
      _ ≤ (1 + A * h) * (D * h * h * k * (1 + A * h) ^ k) + D * h * h * (1 + A * h) ^ (k + 1) := by
          exact add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
            (le_mul_of_one_le_right hDh hpow)
      _ = D * h * h * ((k : ℝ) + 1) * (1 + A * h) ^ (k + 1) := by ring


/-- Pointwise convergence of the Lie–Trotter scheme to the flow. -/
theorem scheme_tendsto {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Tendsto (fun n : ℕ => scheme F (t / ((n : ℝ) + 1)) (n + 1) z) atTop (𝓝 (Φ t z)) := by
  set A : ℝ := 1 + L + L * T with hA
  set D : ℝ := B + L * B * T + L * (‖z.2‖ + B * T) with hD
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hA0 : 0 ≤ A := by positivity
  have hD0 : 0 ≤ D := by
    have : 0 ≤ ‖z.2‖ + B * T := by positivity
    positivity
  have key : ∀ n : ℕ, ‖scheme F (t / ((n : ℝ) + 1)) (n + 1) z - Φ t z‖ ≤
      (D * t * t * Real.exp (A * t)) * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e := scheme_err hLip hB hmeas hΦ0 hΦ z ht (n := n + 1) (Nat.succ_pos n) (n + 1) le_rfl
    push_cast at e
    have ec : ((n : ℝ) + 1) * (t / ((n : ℝ) + 1)) = t := by field_simp
    rw [ec] at e
    set h := t / ((n : ℝ) + 1) with hh
    have hh0 : 0 ≤ h := div_nonneg ht.1 hN.le
    have hq : (1 + A * h) ^ (n + 1) ≤ Real.exp (A * t) := by
      calc (1 + A * h) ^ (n + 1) ≤ (Real.exp (A * h)) ^ (n + 1) := by
            gcongr
            linarith [Real.add_one_le_exp (A * h)]
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (A * h)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (A * t) := by
            congr 1; push_cast; rw [hh]; field_simp
    have hnorm : ‖scheme F h (n + 1) z - Φ t z‖ ≤
        ‖(scheme F h (n + 1) z).1 - (Φ t z).1‖ + ‖(scheme F h (n + 1) z).2 - (Φ t z).2‖ :=
      norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _),
        le_add_of_nonneg_left (norm_nonneg _)⟩
    calc ‖scheme F h (n + 1) z - Φ t z‖ ≤ _ := hnorm
      _ ≤ D * h * h * ((n : ℝ) + 1) * (1 + A * h) ^ (n + 1) := e
      _ ≤ D * h * h * ((n : ℝ) + 1) * Real.exp (A * t) := by gcongr
      _ = (D * t * t * Real.exp (A * t)) * (1 / ((n : ℝ) + 1)) := by
          rw [hh]; field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) key ?_
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (D * t * t * Real.exp (A * t))

/-- Displacement of the scheme from the free shear. -/
theorem scheme_disp {B : ℝ≥0}
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {n : ℕ} (hn : 0 < n) :
    ∀ k ≤ n, ‖(scheme F (t / n) k z).2 - z.2‖ ≤ B * (k * (t / n)) ∧
      ‖(scheme F (t / n) k z).1 - z.1 - ((k : ℝ) * (t / n)) • z.2‖ ≤
        B * (k * (t / n)) * (k * (t / n)) := by
  set h := t / n with hhdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 ≤ h := div_nonneg ht.1 hn'.le
  have hBn := NNReal.coe_nonneg B
  intro k
  induction k with
  | zero => intro _; simp [scheme]
  | succ k ih =>
    intro hk
    obtain ⟨h0, h1, h2⟩ := step_mem ht hn (Nat.lt_of_succ_le hk)
    obtain ⟨iv, ix⟩ := ih (Nat.le_of_succ_le hk)
    have hG := kickG_norm_le hB h0 h1 h2 ((scheme F h k z).1 + h • (scheme F h k z).2)
    have hs : ((k : ℝ) + 1) * h - k * h = h := by ring
    rw [hs] at hG
    rw [scheme_succ]
    simp only [kickMap, shearMap]
    push_cast
    constructor
    · have : (scheme F h k z).2 + kickG F h k ((scheme F h k z).1 + h • (scheme F h k z).2) - z.2
          = ((scheme F h k z).2 - z.2) +
            kickG F h k ((scheme F h k z).1 + h • (scheme F h k z).2) := by abel
      rw [this]
      have := norm_add_le ((scheme F h k z).2 - z.2)
        (kickG F h k ((scheme F h k z).1 + h • (scheme F h k z).2))
      nlinarith
    · have : (scheme F h k z).1 + h • (scheme F h k z).2 - z.1 - (((k : ℝ) + 1) * h) • z.2
          = ((scheme F h k z).1 - z.1 - ((k : ℝ) * h) • z.2) + h • ((scheme F h k z).2 - z.2) := by
        rw [smul_sub, add_mul, add_smul, one_mul, mul_comm]; abel
      rw [this]
      have n1 := norm_add_le ((scheme F h k z).1 - z.1 - ((k : ℝ) * h) • z.2)
        (h • ((scheme F h k z).2 - z.2))
      rw [norm_smul, Real.norm_of_nonneg hh] at n1
      have i1 : h * ‖(scheme F h k z).2 - z.2‖ ≤ h * (B * (k * h)) :=
        mul_le_mul_of_nonneg_left iv hh
      have i2 : 0 ≤ B * h * h * k := by positivity
      have i3 : 0 ≤ B * h * h := by positivity
      nlinarith

/-- A point whose image under a near-shear lies in a ball lies in a bigger ball. -/
theorem norm_le_of_near_shear {p z : Phase d} {t T B R : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hB : 0 ≤ B) (h2 : ‖p.2 - z.2‖ ≤ B * T) (h1 : ‖p.1 - z.1 - t • z.2‖ ≤ B * T * T)
    (hp : ‖p‖ ≤ R) : ‖z‖ ≤ R + B * T + T * (R + B * T) + B * T * T := by
  have hT : 0 ≤ T := ht0.trans htT
  have hp1 : ‖p.1‖ ≤ R := (norm_fst_le p).trans hp
  have hp2 : ‖p.2‖ ≤ R := (norm_snd_le p).trans hp
  have hR : 0 ≤ R := (norm_nonneg _).trans hp
  have hz2 : ‖z.2‖ ≤ R + B * T := by
    have := norm_sub_norm_le z.2 p.2
    rw [norm_sub_rev] at this; linarith
  have hz1 : ‖z.1‖ ≤ R + T * (R + B * T) + B * T * T := by
    have e : z.1 = p.1 - t • z.2 - (p.1 - z.1 - t • z.2) := by abel
    have n1 := norm_sub_le (p.1 - t • z.2) (p.1 - z.1 - t • z.2)
    have n2 := norm_sub_le p.1 (t • z.2)
    rw [norm_smul, Real.norm_of_nonneg ht0] at n2
    have i : t * ‖z.2‖ ≤ T * (R + B * T) :=
      mul_le_mul htT hz2 (norm_nonneg _) hT
    rw [e]; linarith
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have : 0 ≤ B * T := mul_nonneg hB hT
    linarith
  · have : 0 ≤ T * (R + B * T) := by positivity
    have : 0 ≤ B * T * T := by positivity
    linarith

/-- A:charFlow (shared transport node, part 1). The characteristic flow from time zero of the
field `(x, v) ↦ (v, F t x)` on `[0,T]`, with `F t` uniformly Lipschitz and bounded and
`t ↦ F t x` measurable on `[0,T]`, is continuous, injective and Lebesgue-measure-preserving at
every `t ∈ [0,T]` (the field is divergence free: `∇_x · v + ∇_v · F t x = 0`; l.8649-8650
"invertible and preserve volume by zero divergence"). -/
theorem charFlow_measurePreserving {d : ℕ} {T : ℝ} {F : ℝ → Pos d → Pos d} {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    {Φ : ℝ → Phase d → Phase d} (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t) :
    ∀ t ∈ Icc (0 : ℝ) T, Continuous (Φ t) ∧ Function.Injective (Φ t) ∧
      MeasurePreserving (Φ t) volume volume := by
  intro t ht
  have hc := charFlow_continuous hLip hΦ0 hΦ ht
  refine ⟨hc, charFlow_injective hLip hΦ0 hΦ ht, hc.measurable, ?_⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hBn := NNReal.coe_nonneg B
  have hBtt : (B : ℝ) * t * t ≤ B * T * T :=
    mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hBn) ht.2 ht.1 (by positivity)
  have dispΦ : ∀ z, ‖(Φ t z).2 - z.2‖ ≤ B * T ∧ ‖(Φ t z).1 - z.1 - t • z.2‖ ≤ B * T * T := by
    intro z
    have v := charFlow_vel_sub hB hΦ z le_rfl ht.1 ht.2
    have x := charFlow_pos_taylor hB hΦ z le_rfl ht.1 ht.2
    rw [hΦ0, sub_zero] at v x
    exact ⟨v.trans (mul_le_mul_of_nonneg_left ht.2 hBn), x.trans hBtt⟩
  have hmp : ∀ n : ℕ, MeasurePreserving (scheme F (t / ((n : ℝ) + 1)) (n + 1))
      (volume : Measure (Phase d)) volume := by
    intro n
    have := scheme_measurePreserving hLip hB hmeas ht (n := n + 1) (Nat.succ_pos n) (n + 1) le_rfl
    push_cast at this
    exact this
  have dispS : ∀ n : ℕ, ∀ z, ‖(scheme F (t / ((n : ℝ) + 1)) (n + 1) z).2 - z.2‖ ≤ B * T ∧
      ‖(scheme F (t / ((n : ℝ) + 1)) (n + 1) z).1 - z.1 - t • z.2‖ ≤ B * T * T := by
    intro n z
    have e := scheme_disp hB z ht (n := n + 1) (Nat.succ_pos n) (n + 1) le_rfl
    push_cast at e
    have ec : ((n : ℝ) + 1) * (t / ((n : ℝ) + 1)) = t := by field_simp
    rw [ec] at e
    exact ⟨e.1.trans (mul_le_mul_of_nonneg_left ht.2 hBn), e.2.trans hBtt⟩
  have ball_pre : ∀ M : Phase d → Phase d,
      (∀ z, ‖(M z).2 - z.2‖ ≤ B * T ∧ ‖(M z).1 - z.1 - t • z.2‖ ≤ B * T * T) →
      ∀ R : ℝ, M ⁻¹' Metric.closedBall 0 R ⊆
        Metric.closedBall 0 (R + B * T + T * (R + B * T) + B * T * T) := by
    intro M hM R z hz
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right] at hz ⊢
    exact norm_le_of_near_shear ht.1 ht.2 hBn (hM z).1 (hM z).2 hz
  have : IsFiniteMeasureOnCompacts (Measure.map (Φ t) (volume : Measure (Phase d))) :=
    ⟨fun K hK => by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      rw [Measure.map_apply hc.measurable hK.measurableSet]
      exact (measure_mono ((preimage_mono hR).trans (ball_pre _ dispΦ R))).trans_lt
        measure_closedBall_lt_top⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  rw [integral_map hc.measurable.aemeasurable (map_continuous φ).aestronglyMeasurable]
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous (map_continuous φ)
  set R' := R + B * T + T * (R + B * T) + B * T * T with hR'
  have hdom : ∀ M : Phase d → Phase d,
      (∀ z, ‖(M z).2 - z.2‖ ≤ B * T ∧ ‖(M z).1 - z.1 - t • z.2‖ ≤ B * T * T) →
      ∀ z, ‖φ (M z)‖ ≤ (Metric.closedBall (0 : Phase d) R').indicator (fun _ => C) z := by
    intro M hM z
    by_cases hz : z ∈ Metric.closedBall (0 : Phase d) R'
    · rw [indicator_of_mem hz]; exact hC _
    · rw [indicator_of_notMem hz]
      have : M z ∉ tsupport φ := fun hm => hz (ball_pre M hM R (hR hm))
      rw [image_eq_zero_of_notMem_tsupport this, norm_zero]
  have hint : Integrable ((Metric.closedBall (0 : Phase d) R').indicator (fun _ => C)) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have lim := tendsto_integral_of_dominated_convergence _
    (F := fun (n : ℕ) z => φ (scheme F (t / ((n : ℝ) + 1)) (n + 1) z))
    (f := fun z => φ (Φ t z))
    (fun n => ((map_continuous φ).measurable.comp (hmp n).measurable).aestronglyMeasurable) hint
    (fun n => Eventually.of_forall (hdom _ (dispS n)))
    (Eventually.of_forall fun z =>
      ((map_continuous φ).tendsto _).comp (scheme_tendsto hLip hB hmeas hΦ0 hΦ z ht))
  have heq : ∀ n : ℕ, ∫ z, φ (scheme F (t / ((n : ℝ) + 1)) (n + 1) z) = ∫ z, φ z := fun n => by
    rw [← integral_map (hmp n).measurable.aemeasurable (map_continuous φ).aestronglyMeasurable,
      (hmp n).map_eq]
  have lim2 : Tendsto (fun _ : ℕ => ∫ z, φ z) atTop (𝓝 (∫ z, φ (Φ t z))) := lim.congr heq
  exact tendsto_nhds_unique lim2 tendsto_const_nhds


/-- Transport identity, pointwise part: if `f t` is continuous and nonnegative and `Φ t` pushes
`f₀ dz` to `f t dz`, then `f t ∘ Φ t = f 0` everywhere. -/
theorem charFlow_transport_eq {d : ℕ} {T : ℝ} {F : ℝ → Pos d → Pos d} {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    {Φ : ℝ → Phase d → Phase d} (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    {f : ℝ → Phase d → ℝ} {f₀ : Phase d → ℝ}
    (hcont : ∀ t ∈ Icc (0 : ℝ) T, Continuous (f t))
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, 0 ≤ f t z)
    (hpush : ∀ t ∈ Icc (0 : ℝ) T,
      (volume.withDensity (fun z => ENNReal.ofReal (f₀ z))).map (Φ t) =
        volume.withDensity (fun z => ENNReal.ofReal (f t z))) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z, f t (Φ t z) = f 0 z := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hp0 := hpush 0 h0
  rw [show Φ 0 = id from funext hΦ0, Measure.map_id] at hp0
  have hpt := hpush t ht
  rw [hp0] at hpt
  obtain ⟨hc, hinj, hmp⟩ := charFlow_measurePreserving hLip hB hmeas hΦ0 hΦ t ht
  have emb : MeasurableEmbedding (Φ t) := hc.measurableEmbedding hinj
  have hgt : Measurable (fun z => ENNReal.ofReal (f t z)) :=
    ENNReal.measurable_ofReal.comp (hcont t ht).measurable
  have hg0 : Measurable (fun z => ENNReal.ofReal (f 0 z)) :=
    ENNReal.measurable_ofReal.comp (hcont 0 h0).measurable
  -- `Φ t` pushes `(f t ∘ Φ t) dz` to `f t dz`
  have hmap : (volume.withDensity (fun z => ENNReal.ofReal (f t (Φ t z)))).map (Φ t) =
      volume.withDensity (fun z => ENNReal.ofReal (f t z)) := by
    ext S hS
    rw [Measure.map_apply hc.measurable hS, withDensity_apply _ (hc.measurable hS),
      withDensity_apply _ hS]
    exact hmp.setLIntegral_comp_preimage hS hgt
  have hwd : volume.withDensity (fun z => ENNReal.ofReal (f 0 z)) =
      volume.withDensity (fun z => ENNReal.ofReal (f t (Φ t z))) := by
    rw [← emb.comap_map (volume.withDensity (fun z => ENNReal.ofReal (f 0 z))), hpt, ← hmap,
      emb.comap_map]
  have hae := (withDensity_eq_iff_of_sigmaFinite hg0.aemeasurable
    (hgt.comp hc.measurable).aemeasurable).1 hwd
  have hae' : (fun z => f 0 z) =ᵐ[volume] (fun z => f t (Φ t z)) := by
    filter_upwards [hae] with z hz
    exact (ENNReal.ofReal_eq_ofReal_iff (hnonneg 0 h0 z) (hnonneg t ht _)).1 hz
  intro z
  exact (congrFun (Measure.eq_of_ae_eq hae' (hcont 0 h0) ((hcont t ht).comp hc)) z).symm


/-! ### Discharge of the transport-node hypothesis `hmeas` for the class -/

/-- The characteristic flow is jointly continuous on `[0,T] × 𝔻`. -/
theorem charFlow_jointContinuousOn {L : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t)) (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t) :
    ContinuousOn (fun p : ℝ × Phase d => Φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun p : ℝ × Phase d => Φ p.1 p.2)
    (Real.toNNReal (Real.exp ((max 1 L : ℝ≥0) * T))) (fun t ht => ?_)
    (fun z _ t ht => (hΦ z t ht).continuousWithinAt)
  refine (LipschitzWith.of_dist_le' fun z z' => ?_).lipschitzOnWith
  have h1 := charFlow_dist_le hLip hΦ0 hΦ z z' ht
  have h2 : Real.exp ((max 1 L : ℝ≥0) * t) ≤ Real.exp ((max 1 L : ℝ≥0) * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg _))
  calc dist (Φ t z) (Φ t z') ≤ dist z z' * Real.exp ((max 1 L : ℝ≥0) * t) := h1
    _ ≤ dist z z' * Real.exp ((max 1 L : ℝ≥0) * T) :=
        mul_le_mul_of_nonneg_left h2 dist_nonneg
    _ = Real.exp ((max 1 L : ℝ≥0) * T) * dist z z' := mul_comm _ _

/-- Lagrangian representation of the class's force through the pushforward clause. -/
theorem weightedCharSol_force_rep {K : Pos d → Pos d} (hKm : Measurable K)
    {w f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (h : IsWeightedCharSol K w f₀ T f Φ) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      vlasovForce K (f t) x = ∫ z, f 0 z • K (x - (Φ t z).1) := by
  intro t ht x
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hp0 := h.pushforward 0 h0
  rw [show Φ 0 = id from funext h.flow_zero, Measure.map_id] at hp0
  have hpt := h.pushforward t ht
  rw [hp0] at hpt
  have hm : ∀ u ∈ Icc (0 : ℝ) T, Measurable (fun z => ENNReal.ofReal (f u z)) := fun u hu =>
    ENNReal.measurable_ofReal.comp (h.regular u hu).1.continuous.measurable
  have hK' : Measurable (fun p : Phase d => K (x - p.1)) :=
    hKm.comp (measurable_const.sub measurable_fst)
  have e1 : vlasovForce K (f t) x =
      ∫ p, K (x - p.1) ∂(volume.withDensity (fun z => ENNReal.ofReal (f t z))) := by
    rw [integral_withDensity_eq_integral_toReal_smul (hm t ht)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    unfold vlasovForce
    congr 1; funext p
    rw [ENNReal.toReal_ofReal (h.nonneg t ht p)]
  have e2 : ∫ z, f 0 z • K (x - (Φ t z).1) =
      ∫ z, K (x - (Φ t z).1) ∂(volume.withDensity (fun z => ENNReal.ofReal (f 0 z))) := by
    rw [integral_withDensity_eq_integral_toReal_smul (hm 0 h0)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext z
    rw [ENNReal.toReal_ofReal (h.nonneg 0 h0 z)]
  rw [e1, e2, ← hpt, integral_map (h.flow_continuous t ht).measurable.aemeasurable
    hK'.aestronglyMeasurable]

/-- The class's force is measurable in time on `[0,T]` (transport-node hypothesis `hmeas`). -/
theorem weightedCharSol_force_meas {K : Pos d → Pos d} (hKm : Measurable K)
    {w f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (h : IsWeightedCharSol K w f₀ T f Φ)
    {L : ℝ≥0} (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f t))) :
    ∀ x, AEStronglyMeasurable (fun t => vlasovForce K (f t) x)
      (volume.restrict (Icc (0 : ℝ) T)) := by
  intro x
  by_cases hT : 0 ≤ T
  swap
  · rw [Icc_eq_empty (by linarith), Measure.restrict_empty]
    exact aestronglyMeasurable_zero_measure _
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hjc := charFlow_jointContinuousOn hLip h.flow_zero h.flow_ode
  have hH : AEStronglyMeasurable (fun p : ℝ × Phase d => f 0 p.2 • K (x - (Φ p.1 p.2).1))
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume : Measure (Phase d))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (Phase d))), Measure.prod_restrict]
    have hΦm : AEMeasurable (fun p : ℝ × Phase d => Φ p.1 p.2)
        (((volume : Measure ℝ).prod (volume : Measure (Phase d))).restrict
          (Icc (0 : ℝ) T ×ˢ univ)) :=
      hjc.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    have hKc : AEMeasurable (fun p : ℝ × Phase d => K (x - (Φ p.1 p.2).1))
        (((volume : Measure ℝ).prod (volume : Measure (Phase d))).restrict
          (Icc (0 : ℝ) T ×ˢ univ)) :=
      (hKm.comp (measurable_const.sub measurable_fst)).comp_aemeasurable hΦm
    exact (((h.regular 0 h0).1.continuous.comp continuous_snd).aestronglyMeasurable).smul
      hKc.aestronglyMeasurable
  refine (hH.integral_prod_right').congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (weightedCharSol_force_rep hKm h t ht x).symm


/-- A continuous linear map on a finite-dimensional space is the sum of rank-one maps along a
basis. -/
theorem clm_eq_sum_smulRight {ι E G : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (b : Module.Basis ι ℝ E)
    (A : E →L[ℝ] G) :
    A = ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (A (b i)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

/-- The spatial derivative of the class's force, evaluated along any measurable curve, is
measurable in time on `[0,T]` (for the variational equation of the two-time flow). -/
theorem weightedCharSol_forceDeriv_meas {K : Pos d → Pos d} (hKm : Measurable K)
    {w f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (h : IsWeightedCharSol K w f₀ T f Φ)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) T, Differentiable ℝ (vlasovForce K (f t)))
    {γ : ℝ → Pos d} (hγ : Measurable γ) :
    AEStronglyMeasurable (fun u => fderiv ℝ (vlasovForce K (f u)) (γ u))
      (volume.restrict (Icc (0 : ℝ) T)) := by
  by_cases hT : 0 ≤ T
  swap
  · rw [Icc_eq_empty (by linarith), Measure.restrict_empty]
    exact aestronglyMeasurable_zero_measure _
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  -- the flow, extended constantly outside `[0,T]`, is jointly measurable
  set Ψ : ℝ → Phase d → Phase d := fun u z => Φ (projIcc 0 T hT u) z with hΨ
  have hΨm : Measurable (Function.uncurry Ψ) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun z => (show ContinuousOn (fun u => Φ u z) (Icc 0 T) from fun u hu =>
        (h.flow_ode z u hu).continuousWithinAt).comp_continuous
          (continuous_subtype_val.comp continuous_projIcc) (fun u => (projIcc 0 T hT u).2))
      (fun u => (h.flow_continuous _ (projIcc 0 T hT u).2).measurable)
  -- a jointly measurable version of the force
  set H : ℝ × Pos d → Pos d := fun p => ∫ z, f 0 z • K (p.2 - (Ψ p.1 z).1) with hH
  have hHm : StronglyMeasurable H := by
    refine StronglyMeasurable.integral_prod_right
      (f := fun (p : ℝ × Pos d) (z : Phase d) => f 0 z • K (p.2 - (Ψ p.1 z).1)) ?_
    refine Measurable.stronglyMeasurable ?_
    exact (((h.regular 0 h0).1.continuous.measurable.comp measurable_snd)).smul
      (hKm.comp (measurable_fst.snd.sub
        (measurable_fst.comp (hΨm.comp (measurable_fst.fst.prodMk measurable_snd)))))
  have hHeq : ∀ u ∈ Icc (0 : ℝ) T, ∀ x, H (u, x) = vlasovForce K (f u) x := by
    intro u hu x
    simp only [hH, hΨ, projIcc_of_mem hT hu]
    exact (weightedCharSol_force_rep hKm h u hu x).symm
  -- each directional derivative along the curve is measurable
  have hdir : ∀ e : Pos d, AEStronglyMeasurable
      (fun u => fderiv ℝ (vlasovForce K (f u)) (γ u) e) (volume.restrict (Icc (0 : ℝ) T)) := by
    intro e
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) u => ((n : ℝ) + 1) • (H (u, γ u + ((n : ℝ) + 1)⁻¹ • e) - H (u, γ u)))
      (fun n => ?_) ?_
    · exact ((hHm.measurable.comp (measurable_id.prodMk (hγ.add_const _))).sub
        (hHm.measurable.comp (measurable_id.prodMk hγ))).const_smul ((n : ℝ) + 1) |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hlim := ((hdiff u hu) (γ u)).hasFDerivAt.lim e (c := fun n : ℕ => (n : ℝ) + 1)
        (l := atTop) (by
          refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
          rw [Real.norm_of_nonneg (by positivity)]; linarith)
      simpa only [hHeq u hu] using hlim
  -- assemble the operator from a basis
  let b := Module.finBasis ℝ (Pos d)
  have hsum : (fun u => fderiv ℝ (vlasovForce K (f u)) (γ u)) = fun u =>
      ∑ i, ContinuousLinearMap.smulRightL ℝ (Pos d) (Pos d)
        (LinearMap.toContinuousLinearMap (b.coord i))
        (fderiv ℝ (vlasovForce K (f u)) (γ u) (b i)) := by
    funext u
    refine (clm_eq_sum_smulRight b _).trans
      (Finset.sum_congr rfl fun i _ => ContinuousLinearMap.ext fun v => ?_)
    simp only [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]
  rw [hsum]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (ContinuousLinearMap.continuous _).comp_aestronglyMeasurable (hdir (b i))

/-! ### Uniqueness core: two flows whose forces are close in terms of the flow gap coincide -/

theorem hasDerivAt_powFact (D0 A : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => D0 * (A * s) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (A * (D0 * (A * s) ^ n / (n.factorial : ℝ))) s := by
  have h := (((hasDerivAt_pow (n + 1) (A * s)).comp s
    ((hasDerivAt_id s).const_mul A)).const_mul D0).div_const ((n + 1).factorial : ℝ)
  refine h.congr_deriv ?_
  simp only [Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem charFlow_eq_of_force_close {F' : ℝ → Pos d → Pos d} {Φ' : ℝ → Phase d → Phase d}
    {L : ℝ≥0} {K1 D0 : ℝ} (hK1 : 0 ≤ K1)
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (hΦ0' : ∀ z, Φ' 0 z = z)
    (hΦ' : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ' u z) ((Φ' t z).2, F' t (Φ' t z).1) (Icc 0 T) t)
    (hD0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φ' t z‖ ≤ D0)
    (hclose : ∀ g : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φ' t z‖ ≤ g t) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x - F' t x‖ ≤ K1 * g t) :
    ∀ t ∈ Icc (0 : ℝ) T, Φ t = Φ' t := by
  by_cases hT : 0 ≤ T
  swap
  · intro t ht; exact absurd (ht.1.trans ht.2) hT
  have hL := NNReal.coe_nonneg L
  set A : ℝ := 1 + L + K1 with hAdef
  have hA : 1 ≤ A := by linarith
  have hD0n : 0 ≤ D0 := (norm_nonneg _).trans (hD0 0 ⟨le_rfl, hT⟩ 0)
  have gnn : ∀ (n : ℕ) (s : ℝ), 0 ≤ s → 0 ≤ D0 * (A * s) ^ n / (n.factorial : ℝ) :=
    fun n s hs => div_nonneg (mul_nonneg hD0n (pow_nonneg (mul_nonneg (by linarith) hs) n))
      (Nat.cast_nonneg _)
  have ind : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖Φ t z - Φ' t z‖ ≤ D0 * (A * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero => intro t ht z; simpa using hD0 t ht z
    | succ n ih =>
      have hc := hclose (fun s => D0 * (A * s) ^ n / (n.factorial : ℝ)) ih
      intro t ht z
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun s => Φ s z - Φ' s z)
        (f' := fun s => ((Φ s z).2, F s (Φ s z).1) - ((Φ' s z).2, F' s (Φ' s z).1))
        (B' := fun s => A * (D0 * (A * s) ^ n / (n.factorial : ℝ)))
        (fun s hs => (hΦ z s hs).continuousWithinAt.sub (hΦ' z s hs).continuousWithinAt)
        (fun s hs => ((hΦ z s (Ico_subset_Icc_self hs)).sub
          (hΦ' z s (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGE_of_mem hs))
        (by simp [hΦ0, hΦ0'])
        (fun s => hasDerivAt_powFact D0 A n s) (fun s hs => ?_) ht
      have hs' := Ico_subset_Icc_self hs
      have he := ih s hs' z
      have hg := gnn n s hs.1
      set g := D0 * (A * s) ^ n / (n.factorial : ℝ)
      set e := ‖Φ s z - Φ' s z‖
      have hX : ‖(Φ s z).1 - (Φ' s z).1‖ ≤ e := norm_fst_le (Φ s z - Φ' s z)
      have hV : ‖(Φ s z).2 - (Φ' s z).2‖ ≤ e := norm_snd_le (Φ s z - Φ' s z)
      have hF1 : ‖F s (Φ s z).1 - F s (Φ' s z).1‖ ≤ L * ‖(Φ s z).1 - (Φ' s z).1‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]; exact (hLip s hs').dist_le_mul _ _
      have hF2 := hc s hs' (Φ' s z).1
      have hF : ‖F s (Φ s z).1 - F' s (Φ' s z).1‖ ≤ L * e + K1 * g := by
        have := norm_add_le (F s (Φ s z).1 - F s (Φ' s z).1) (F s (Φ' s z).1 - F' s (Φ' s z).1)
        rw [sub_add_sub_cancel] at this
        have := mul_le_mul_of_nonneg_left hX hL
        linarith
      rw [Prod.mk_sub_mk]
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · nlinarith
      · have : L * e ≤ L * g := mul_le_mul_of_nonneg_left he hL
        nlinarith
  intro t ht
  funext z
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (A * t)).const_mul D0
  rw [mul_zero] at hlim
  have hle : ‖Φ t z - Φ' t z‖ ≤ 0 := ge_of_tendsto' hlim fun n => by
    rw [← mul_div_assoc]; exact ind n t ht z
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)


/-! ### Uniqueness for the weighted characteristic class -/

/-- Chaining the local weight comparison along a segment. -/
theorem weight_chain {w : Phase d → ℝ} {C : ℝ}
    (hC : ∀ z z' : Phase d, ‖z - z'‖ ≤ 1 → w z ≤ Real.exp C * w z') {n : ℕ} (hn : 1 ≤ n)
    {z z' : Phase d} (hzz : ‖z - z'‖ ≤ n) : w z ≤ Real.exp (C * n) * w z' := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ k ≤ n, w (z' + ((k : ℝ) / n) • (z - z')) ≤ Real.exp (C * k) * w z' := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hstep := hC (z' + (((k + 1 : ℕ) : ℝ) / n) • (z - z')) (z' + ((k : ℝ) / n) • (z - z'))
        (by
          rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
          have : ((k + 1 : ℕ) : ℝ) / n - k / n = 1 / n := by push_cast; ring
          rw [this, Real.norm_of_nonneg (by positivity)]
          rw [div_mul_eq_mul_div, one_mul, div_le_one hn']
          exact hzz)
      calc w (z' + (((k + 1 : ℕ) : ℝ) / n) • (z - z'))
          ≤ Real.exp C * w (z' + ((k : ℝ) / n) • (z - z')) := hstep
        _ ≤ Real.exp C * (Real.exp (C * k) * w z') :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (Real.exp_pos _).le
        _ = Real.exp (C * ((k + 1 : ℕ) : ℝ)) * w z' := by
            rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  have := key n le_rfl
  rwa [div_self hn'.ne', one_smul, add_sub_cancel] at this

/-- Chained comparison of the sheared weight. -/
theorem shearWeight_chain {w : Phase d → ℝ} {C : ℝ}
    (hC : ∀ z z' : Phase d, ‖z - z'‖ ≤ 1 → w z ≤ Real.exp C * w z') {t : ℝ} (ht0 : 0 ≤ t)
    {n : ℕ} (hn : 1 ≤ n) {a b : Phase d} (hab : (1 + t) * ‖a - b‖ ≤ n) :
    shearWeight w t a ≤ Real.exp (C * n) * shearWeight w t b := by
  unfold shearWeight
  refine weight_chain hC hn (le_trans ?_ hab)
  have e : ((a.1 - t • a.2, a.2) : Phase d) - (b.1 - t • b.2, b.2)
      = ((a - b).1 - t • (a - b).2, (a - b).2) := by
    simp only [Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub, smul_sub]; abel_nf
  rw [e]
  have h1 := norm_fst_le (a - b)
  have h2 := norm_snd_le (a - b)
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have := norm_sub_le (a - b).1 (t • (a - b).2)
    rw [norm_smul, Real.norm_of_nonneg ht0] at this
    have := mul_le_mul_of_nonneg_left h2 ht0
    nlinarith
  · nlinarith [norm_nonneg (a - b)]

/-- Mean value with a weighted gradient bound. -/
theorem sub_le_of_grad_weight {g : Phase d → ℝ} (hg : Differentiable ℝ g) {C E : ℝ}
    {W : Phase d → ℝ} (hgrad : ∀ p, ‖fderiv ℝ g p‖ ≤ C * W p) (hC : 0 ≤ C) {a b : Phase d}
    (hW : ∀ p ∈ segment ℝ b a, W p ≤ E * W b) :
    |g a - g b| ≤ C * E * W b * ‖a - b‖ := by
  have hb : ∀ p ∈ segment ℝ b a, ‖fderiv ℝ g p‖ ≤ C * E * W b := fun p hp =>
    (hgrad p).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hW p hp) hC)
  have := (convex_segment b a).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hg z) hb
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rwa [Real.norm_eq_abs] at this

/-- A measure-preserving continuous injection has full-measure range. -/
theorem ae_mem_range_of_mp {e : Phase d → Phase d} (hc : Continuous e)
    (hinj : Function.Injective e) (hmp : MeasurePreserving e volume volume) :
    ∀ᵐ y, y ∈ range e := by
  have hr : MeasurableSet (range e) := (hc.measurableEmbedding hinj).measurableSet_range
  have := hmp.measure_preimage hr.compl.nullMeasurableSet
  rw [preimage_compl, preimage_range, compl_univ, measure_empty] at this
  exact measure_mono_null (fun y hy => hy) this.symm

/-- Uniqueness core for the weighted characteristic class; the kernel/weight estimates enter as
premises (they are discharged in `KernelGradBound.lean`). -/
theorem weightedCharSol_eqOn_of {K : Pos d → Pos d} (hKm : Measurable K)
    {w f₀ : Phase d → ℝ} (hwpos : ∀ z, 0 < w z) {Cw : ℝ}
    (hwl : ∀ z z' : Phase d, ‖z - z'‖ ≤ 1 → w z ≤ Real.exp Cw * w z') {Cc : ℝ≥0}
    (hconv : ∀ (t : ℝ) (g : Phase d → ℝ) (M : ℝ), (∀ᵐ z, |g z| ≤ M * shearWeight w t z) →
      ∀ x : Pos d, AEStronglyMeasurable g volume → ‖vlasovForce K g x‖ ≤ Cc * M)
    {f f' : ℝ → Phase d → ℝ} {Φ' : ℝ → Phase d → Phase d}
    (h : IsWeightedCharSol K w f₀ T f Φ) (h' : IsWeightedCharSol K w f₀ T f' Φ')
    {L B L' B' : ℝ≥0}
    (hL : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f t)))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f t) x‖ ≤ B)
    (hL' : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L' (vlasovForce K (f' t)))
    (hB' : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f' t) x‖ ≤ B') :
    ∀ t ∈ Icc (0 : ℝ) T, f t = f' t ∧ Φ t = Φ' t := by
  by_cases hT : 0 ≤ T
  swap
  · intro t ht; exact absurd (ht.1.trans ht.2) hT
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have cont : ∀ t ∈ Icc (0 : ℝ) T, Continuous (f t) := fun t ht => (h.regular t ht).1.continuous
  have cont' : ∀ t ∈ Icc (0 : ℝ) T, Continuous (f' t) := fun t ht =>
    (h'.regular t ht).1.continuous
  have hm := weightedCharSol_force_meas hKm h hL
  have hm' := weightedCharSol_force_meas hKm h' hL'
  have tr := charFlow_transport_eq hL hB hm h.flow_zero h.flow_ode cont h.nonneg h.pushforward
  have tr' := charFlow_transport_eq hL' hB' hm' h'.flow_zero h'.flow_ode cont' h'.nonneg
    h'.pushforward
  -- equal initial data
  have hf0 : f 0 = f' 0 := by
    have p := h.pushforward 0 h0
    have p' := h'.pushforward 0 h0
    rw [show Φ 0 = id from funext h.flow_zero, Measure.map_id] at p
    rw [show Φ' 0 = id from funext h'.flow_zero, Measure.map_id] at p'
    rw [p] at p'
    have hae := (withDensity_eq_iff_of_sigmaFinite
      (ENNReal.measurable_ofReal.comp (cont 0 h0).measurable).aemeasurable
      (ENNReal.measurable_ofReal.comp (cont' 0 h0).measurable).aemeasurable).1 p'
    have hae' : f 0 =ᵐ[volume] f' 0 := by
      filter_upwards [hae] with z hz
      exact (ENNReal.ofReal_eq_ofReal_iff (h.nonneg 0 h0 z) (h'.nonneg 0 h0 z)).1 hz
    exact Measure.eq_of_ae_eq hae' (cont 0 h0) (cont' 0 h0)
  -- a priori gap bound
  set D0 : ℝ := (B + B') * T + (B + B') * T * T with hD0def
  have hBn := NNReal.coe_nonneg B
  have hBn' := NNReal.coe_nonneg B'
  have hD0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φ' t z‖ ≤ D0 := by
    intro t ht z
    have v := charFlow_vel_sub hB h.flow_ode z le_rfl ht.1 ht.2
    have x := charFlow_pos_taylor hB h.flow_ode z le_rfl ht.1 ht.2
    have v' := charFlow_vel_sub hB' h'.flow_ode z le_rfl ht.1 ht.2
    have x' := charFlow_pos_taylor hB' h'.flow_ode z le_rfl ht.1 ht.2
    rw [h.flow_zero, sub_zero] at v x
    rw [h'.flow_zero, sub_zero] at v' x'
    have hBT : ((B : ℝ) + B') * t ≤ (B + B') * T :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have hBTT : ((B : ℝ) + B') * t * t ≤ (B + B') * T * T :=
      mul_le_mul hBT ht.2 ht.1 (by positivity)
    have hTT : 0 ≤ ((B : ℝ) + B') * T * T := by positivity
    have hT1 : 0 ≤ ((B : ℝ) + B') * T := by positivity
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · have e : (Φ t z - Φ' t z).1 = ((Φ t z).1 - z.1 - t • z.2) - ((Φ' t z).1 - z.1 - t • z.2) := by
        simp only [Prod.fst_sub]; abel
      rw [e]
      have := norm_sub_le ((Φ t z).1 - z.1 - t • z.2) ((Φ' t z).1 - z.1 - t • z.2)
      nlinarith
    · have e : (Φ t z - Φ' t z).2 = ((Φ t z).2 - z.2) - ((Φ' t z).2 - z.2) := by
        simp only [Prod.snd_sub]; abel
      rw [e]
      have := norm_sub_le ((Φ t z).2 - z.2) ((Φ' t z).2 - z.2)
      nlinarith
  -- force gap in terms of the flow gap
  obtain ⟨C, hC⟩ := h.weighted
  have hCn : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans ((hC 0 h0).2.1 0)
    have h2 := hwpos ((0 : Phase d).1 - (0 : ℝ) • (0 : Phase d).2, (0 : Phase d).2)
    unfold shearWeight at h1
    by_contra hneg; push Not at hneg; nlinarith
  set N : ℕ := ⌈(1 + T) * D0⌉₊ + 1 with hNdef
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hNge : (1 + T) * D0 ≤ N := by
    rw [hNdef]; push_cast
    linarith [Nat.le_ceil ((1 + T) * D0)]
  set E : ℝ := Real.exp (Cw * N) with hEdef
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hclose : ∀ g : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φ' t z‖ ≤ g t) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
        ‖vlasovForce K (f t) x - vlasovForce K (f' t) x‖ ≤ (Cc * C * E) * g t := by
    intro g hg t ht x
    obtain ⟨hc', hinj', hmp'⟩ := charFlow_measurePreserving hL' hB' hm' h'.flow_zero
      h'.flow_ode t ht
    have hdiff : Differentiable ℝ (f t) := (h.regular t ht).1.differentiable one_ne_zero
    have hbound : ∀ᵐ y, |(f t - f' t) y| ≤ (C * E * g t) * shearWeight w t y := by
      filter_upwards [ae_mem_range_of_mp hc' hinj' hmp'] with y hy
      obtain ⟨z, rfl⟩ := hy
      have e1 : f' t (Φ' t z) = f t (Φ t z) := by rw [tr' t ht z, ← hf0, tr t ht z]
      simp only [Pi.sub_apply]
      rw [e1, abs_sub_comm]
      have hW : ∀ p ∈ segment ℝ (Φ' t z) (Φ t z),
          shearWeight w t p ≤ E * shearWeight w t (Φ' t z) := by
        intro p hp
        refine shearWeight_chain hwl ht.1 hN1 (le_trans ?_ hNge)
        rw [segment_eq_image'] at hp
        obtain ⟨θ, hθ, rfl⟩ := hp
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
        have h1 : θ * ‖Φ t z - Φ' t z‖ ≤ D0 :=
          (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (hD0 t ht z)
        have h2 : 0 ≤ θ * ‖Φ t z - Φ' t z‖ := mul_nonneg hθ.1 (norm_nonneg _)
        have h3 : 1 + t ≤ 1 + T := by linarith [ht.2]
        exact mul_le_mul h3 h1 h2 (by linarith [ht.1, ht.2])
      have hmv := sub_le_of_grad_weight hdiff (hC t ht).2.1 hCn hW
      have hw0 : 0 ≤ shearWeight w t (Φ' t z) := (hwpos _).le
      have := mul_le_mul_of_nonneg_left (hg t ht z)
        (mul_nonneg (mul_nonneg hCn hE) hw0)
      linarith
    have hgm : AEStronglyMeasurable (f t - f' t) volume :=
      ((cont t ht).sub (cont' t ht)).aestronglyMeasurable
    have hcv := hconv t (f t - f' t) (C * E * g t) hbound x hgm
    have e : vlasovForce K (f t) x - vlasovForce K (f' t) x = vlasovForce K (f t - f' t) x := by
      unfold vlasovForce
      rw [← integral_sub (h.force_integrable t ht x) (h'.force_integrable t ht x)]
      congr 1; funext p
      simp only [Pi.sub_apply, sub_smul]
    rw [e]
    calc ‖vlasovForce K (f t - f' t) x‖ ≤ Cc * (C * E * g t) := hcv
      _ = (Cc * C * E) * g t := by ring
  have hK1 : 0 ≤ (Cc : ℝ) * C * E := by positivity
  have hΦeq := charFlow_eq_of_force_close (F := fun t => vlasovForce K (f t))
    (F' := fun t => vlasovForce K (f' t)) hK1 hL h.flow_zero h.flow_ode h'.flow_zero h'.flow_ode
    hD0 hclose
  intro t ht
  refine ⟨?_, hΦeq t ht⟩
  obtain ⟨hc, hinj, hmp⟩ := charFlow_measurePreserving hL hB hm h.flow_zero h.flow_ode t ht
  have hae : f t =ᵐ[volume] f' t := by
    filter_upwards [ae_mem_range_of_mp hc hinj hmp] with y hy
    obtain ⟨z, rfl⟩ := hy
    rw [tr t ht z, hf0, ← tr' t ht z, hΦeq t ht]
  exact Measure.eq_of_ae_eq hae (cont t ht) (cont' t ht)

end KineticRiesz.LaneA
