module

public import KineticRiesz.Impl.LaneH.GibbsUltra.ExchangeMoments
public import KineticRiesz.Frozen.Shared.EnergyCond
public import KineticRiesz.LaneG.FailureEnergy

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory Filter Topology KineticRiesz
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

def particleKinetic {N : ℕ} (Z : Config d N) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2

def particlePotential {N : ℕ} (s : ℝ) (Z : Config d N) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p => p.1 < p.2), rieszPotential s ((Z p.1).1 - (Z p.2).1)

theorem measurable_particleKinetic {N : ℕ} : Measurable (particleKinetic (d := d) (N := N)) := by
  unfold particleKinetic
  exact (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).snd.norm).pow_const 2).const_mul _

theorem measurable_particlePotential {N : ℕ} (s : ℝ) :
    Measurable (particlePotential (d := d) (N := N) s) := by
  unfold particlePotential
  exact (Finset.measurable_sum _ fun p _ =>
    (KineticRiesz.Impl.LaneF.restore_measurable_rieszPotential s).comp
      ((measurable_pi_apply p.1).fst.sub (measurable_pi_apply p.2).fst)).const_mul _

theorem particleKinetic_nonneg {N : ℕ} (Z : Config d N) : 0 ≤ particleKinetic Z := by
  unfold particleKinetic
  positivity

theorem particlePotential_nonneg {N : ℕ} {s : ℝ} (hs : 0 < s) (Z : Config d N) :
    0 ≤ particlePotential s Z := by
  unfold particlePotential
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ =>
    neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp (by
      simpa only [add_zero] using KineticRiesz.Impl.LaneF.restore_rieszPotential_neg_pos hs
        (Z p.1) (Z p.2)))))

theorem energyComponents {s : ℝ} (hs : 0 < s) {f₀ : Phase d → ℝ}
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hE : EnergyCond s f₀ Q) :
    (∀ᶠ N in atTop, Integrable (particleEnergy (d := d) (N := N) s) (Q N) ∧
      Integrable (particleKinetic (d := d) (N := N)) (Q N) ∧
      Integrable (particlePotential (d := d) (N := N) s) (Q N)) ∧
    Tendsto (fun N => ∫ Z, particleEnergy s Z ∂(Q N)) atTop (𝓝 (vlasovEnergy s f₀)) := by
  set H := vlasovEnergy s f₀
  set e := fun N => ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - H| ∂(Q N)
  have hf : ∀ᶠ N in atTop, e N ≠ ⊤ := by
    filter_upwards [hE.2.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with N hN
    exact ne_top_of_lt hN
  have hmE : ∀ N, Measurable (particleEnergy (d := d) (N := N) s) :=
    fun _ => measurable_particleKinetic.add (measurable_particlePotential s)
  have he : ∀ᶠ N in atTop, Integrable (fun Z : Config d N => particleEnergy s Z - H) (Q N) := by
    filter_upwards [hf] with N hN
    refine ⟨((hmE N).sub measurable_const).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simpa only [Real.enorm_eq_ofReal_abs] using hN.lt_top
  constructor
  · filter_upwards [he] with N hN
    have hH : Integrable (particleEnergy (N := N) s) (Q N) :=
      (hN.add (integrable_const H)).congr (Eventually.of_forall fun Z => sub_add_cancel _ _)
    refine ⟨hH, hH.mono' measurable_particleKinetic.aestronglyMeasurable ?_,
      hH.mono' (measurable_particlePotential s).aestronglyMeasurable ?_⟩
    · exact Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (particleKinetic_nonneg Z)]
        exact le_add_of_nonneg_right (particlePotential_nonneg hs Z)
    · exact Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (particlePotential_nonneg hs Z)]
        exact le_add_of_nonneg_left (particleKinetic_nonneg Z)
  · have ht : Tendsto (fun N => (e N).toReal) atTop (𝓝 0) := by
      have he' : Tendsto e atTop (𝓝 0) := hE.2.2
      have hg : Tendsto (fun N => (e N).toReal) atTop (𝓝 ((0 : ℝ≥0∞).toReal)) :=
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he').congr fun _ => rfl
      rwa [ENNReal.toReal_zero] at hg
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [he, ht.eventually (gt_mem_nhds hε)] with N hN htN
    have hH : Integrable (particleEnergy (N := N) s) (Q N) :=
      (hN.add (integrable_const H)).congr (Eventually.of_forall fun Z => sub_add_cancel _ _)
    have hsub : (∫ Z, particleEnergy s Z ∂(Q N)) - H =
        ∫ Z, (particleEnergy s Z - H) ∂(Q N) := by
      rw [integral_sub hH (integrable_const H)]
      simp
    rw [Real.dist_eq, hsub, ← Real.norm_eq_abs]
    refine lt_of_le_of_lt (norm_integral_le_lintegral_norm _) ?_
    simpa only [Real.norm_eq_abs, e] using htN

theorem kinetic_clip_lower {s : ℝ}
    {f₀ : Phase d → ℝ} [IsProbabilityMeasure (densMeas f₀)]
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hP : ∀ N, IsSymmetric (Q N)) (hi : KineticRiesz.LaneH.InitEntropyCond f₀ Q)
    (hEfin : ∀ᶠ N in atTop, Integrable (particleEnergy (d := d) (N := N) s) (Q N) ∧
      Integrable particleKinetic (Q N) ∧ Integrable (particlePotential s) (Q N))
    (h1I : Integrable (fun W : Config d 1 => ‖(W 0).2‖ ^ 2) (prodLaw f₀ 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      (∫ W : Config d 1, ‖(W 0).2‖ ^ 2 ∂(prodLaw f₀ 1)) / 2 - ε <
        ∫ Z, particleKinetic Z ∂(Q N) := by
  intro ε hε
  refine eventually_gt_projected_lower Q hi (by decide : 1 ≤ 1)
    (((measurable_pi_apply (0 : Fin 1)).snd.norm).pow_const 2)
    h1I (fun _ => sq_nonneg _) tendsto_const_nhds ?_ hε
  intro j
  filter_upwards [hEfin, eventually_ge_atTop (1 : ℕ)] with N hEn hN
  set g : Phase d → ℝ := fun z => min (‖z.2‖ ^ 2) (j : ℝ)
  have hgm : Measurable g := (measurable_snd.norm.pow_const 2).min measurable_const
  have hgi : ∀ i : Fin N, Integrable (fun Z : Config d N => g (Z i)) (Q N) := fun i =>
    Integrable.of_bound (hgm.comp (measurable_pi_apply i)).aestronglyMeasurable j
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
        exact min_le_right _ _)
  have hle := integral_mono ((integrable_finsetSum _ fun i _ => hgi i).const_mul
    (2 * (N : ℝ))⁻¹) hEn.2.1 (fun Z => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => min_le_left (‖(Z i).2‖ ^ 2) (j : ℝ)) (by positivity))
  rw [one_expectation hN (hP N) hgm hgi] at hle
  simpa only [projection_of_le f₀ Q hN, one_mul, div_eq_mul_inv, mul_comm, g] using hle

theorem potential_clip_lower {s : ℝ} (hs : 0 < s)
    {f₀ : Phase d → ℝ} [IsProbabilityMeasure (densMeas f₀)]
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hP : ∀ N, IsSymmetric (Q N)) (hi : KineticRiesz.LaneH.InitEntropyCond f₀ Q)
    (hEfin : ∀ᶠ N in atTop, Integrable (particleEnergy (d := d) (N := N) s) (Q N) ∧
      Integrable particleKinetic (Q N) ∧ Integrable (particlePotential s) (Q N))
    (h2I : Integrable (fun W : Config d 2 => rieszPotential s ((W 0).1 - (W 1).1)) (prodLaw f₀ 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      (∫ W : Config d 2, rieszPotential s ((W 0).1 - (W 1).1) ∂(prodLaw f₀ 2)) / 2 - ε <
        ∫ Z, particlePotential s Z ∂(Q N) := by
  intro ε hε
  set g : Phase d × Phase d → ℝ := fun z =>
    rieszPotential s (z.1.1 - z.2.1)
  have hgm : Measurable g :=
    (KineticRiesz.Impl.LaneF.restore_measurable_rieszPotential s).comp (by fun_prop)
  have hg0 : ∀ z, 0 ≤ g z := fun z =>
    neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp (by
      simpa only [add_zero] using KineticRiesz.Impl.LaneF.restore_rieszPotential_neg_pos hs z.1 z.2)))
  have hpair : Measurable (fun W : Config d 2 => (W (0 : Fin 2), W (1 : Fin 2))) :=
    (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
  refine eventually_gt_projected_lower Q hi (by decide : 1 ≤ 2)
    (hgm.comp hpair) h2I (fun W => hg0 (W 0, W 1)) tendsto_pair_factor ?_ hε
  intro j
  filter_upwards [hEfin, eventually_ge_atTop (2 : ℕ)] with N hEn hN
  set g' := fun z => min (g z) (j : ℝ)
  have hg'm : Measurable g' := hgm.min measurable_const
  have hf : ∀ i k : Fin N, i < k → Integrable (fun Z : Config d N => g' (Z i, Z k)) (Q N) :=
    fun i k _ => Integrable.of_bound
      (hg'm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))).aestronglyMeasurable j
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg0 _) (Nat.cast_nonneg _))]
        exact min_le_right _ _)
  have hIc : Integrable (fun Z : Config d N =>
      ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
        (fun p => p.1 < p.2), g' (Z p.1, Z p.2)) (Q N) :=
    (integrable_finsetSum _ fun p hp => hf p.1 p.2 (Finset.mem_filter.1 hp).2).const_mul _
  have hle := integral_mono hIc hEn.2.2 fun Z => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun p _ => min_le_left (g (Z p.1, Z p.2)) (j : ℝ)) (by positivity)
  rw [pair_expectation hN (hP N) hg'm hf] at hle
  simpa only [projection_of_le f₀ Q hN, g', g, Function.comp_apply] using hle

/-- Mean kinetic energy converges under the literal `InitEntropyCond` and `EnergyCond`.
The two lower-limit bounds use bounded kinetic and potential truncations in the first and
second marginals; convergence of total energy supplies the matching kinetic upper limit. -/
theorem tendsto_particleKinetic {s : ℝ} (hs : 0 < s) {f₀ : Phase d → ℝ}
    [IsProbabilityMeasure (densMeas f₀)]
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hP : ∀ N, IsSymmetric (Q N)) (hi : KineticRiesz.LaneH.InitEntropyCond f₀ Q)
    (he : EnergyCond s f₀ Q)
    {g₁ : Config d 1 → ℝ} {g₂ : Config d 2 → ℝ}
    (hg₁ : g₁ = fun W => ‖(W 0).2‖ ^ 2)
    (hg₂ : g₂ = fun W => rieszPotential s ((W 0).1 - (W 1).1))
    (h1I : Integrable g₁ (prodLaw f₀ 1)) (h2I : Integrable g₂ (prodLaw f₀ 2))
    (hH : vlasovEnergy s f₀ =
      (∫ W, g₁ W ∂(prodLaw f₀ 1)) / 2 + (∫ W, g₂ W ∂(prodLaw f₀ 2)) / 2) :
    Tendsto (fun N => ∫ Z, particleKinetic Z ∂(Q N)) atTop
      (𝓝 ((∫ W, g₁ W ∂(prodLaw f₀ 1)) / 2)) := by
  subst g₁
  subst g₂
  obtain ⟨hEfin, hEw⟩ := energyComponents hs Q he
  rw [hH] at hEw
  refine tendsto_fst_of_energy_split (v := fun N => ∫ Z, particlePotential s Z ∂(Q N)) hEw ?_ ?_ ?_
  · filter_upwards [hEfin] with N hf
    exact integral_add hf.2.1 hf.2.2
  · exact kinetic_clip_lower Q hP hi hEfin h1I
  · exact potential_clip_lower hs Q hP hi hEfin h2I

end KineticRiesz.Impl.LaneH.GibbsUltra
