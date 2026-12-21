module
public import KineticRiesz.Pro.CutTransverse
public import KineticRiesz.Impl.LaneE.C4EasyExport
public import KineticRiesz.Impl.LaneF.EstBasic

/-! Profile approximation after angular exclusion, lines 5471ff. The slab estimates
specialize the argument of EstBasic.bump_isRotationAdmissible to compact smooth data. -/
set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set Metric Filter Topology
open KineticRiesz.LaneF
open scoped NNReal ENNReal
variable {d q : ℕ}

open KineticRiesz.Impl.LaneF in
theorem compact_slabs {f₀ : Phase d → ℝ} (hcd : ContDiff ℝ 1 f₀) (hcs : HasCompactSupport f₀) :
    (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) < ⊤ ∧
    (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
       edist (f₀ z) (f₀ z') / edist z z') < ⊤ := by
  obtain ⟨R,hR'⟩ := hcs.isBounded.subset_closedBall 0
  have hR : ∀ z, R < ‖z‖ → f₀ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz.not_ge (mem_closedBall_zero_iff.mp (hR' h))
  obtain ⟨Cb, hCb⟩ := hcd.continuous.bounded_above_of_compact_support hcs
  obtain ⟨K,hK⟩ := hcd.lipschitzWith_of_hasCompactSupport hcs one_ne_zero
  constructor
  · refine tsum_slab_lt_top R (B := ENNReal.ofReal Cb) ENNReal.ofReal_lt_top _ ?_ ?_
    · intro ν
      refine iSup₂_le (fun z _ => ENNReal.ofReal_le_ofReal ?_)
      have := hCb z; rw [Real.norm_eq_abs] at this; exact (le_abs_self _).trans this
    · intro ν hν
      refine le_antisymm (iSup₂_le (fun z hz => ?_)) zero_le
      rw [hR z (far_slab_norm hν hz), ENNReal.ofReal_zero]
  · refine tsum_slab_lt_top R (B := (K : ℝ≥0∞)) ENNReal.coe_lt_top _ ?_ ?_
    · intro ν
      refine iSup₂_le (fun z _ => iSup₂_le (fun z' _ => iSup_le (fun _ => ?_)))
      exact ENNReal.div_le_of_le_mul (by rw [edist_comm z z', edist_comm (f₀ z)]; exact hK z' z)
    · intro ν hν
      refine le_antisymm (iSup₂_le (fun z hz => iSup₂_le (fun z' hz' => iSup_le (fun _ => ?_))))
        zero_le
      rw [hR z (far_slab_norm hν hz), hR z' (far_slab_norm hν hz'), edist_self, ENNReal.zero_div]

theorem profile_life {s : ℝ} (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) {F : Phase d → ℝ} (hp : IsProbDensity F)
    (hsF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hcF : HasCompactSupport F)
    (hiF : ∀ α z, F (phaseRotation q hq α z) = F z)
    (hnF : ∀ z, F z ≠ 0 → ∀ k, angMom q hq k z ≠ 0)
    {T : ℝ} (hT : ENNReal.ofReal T < smoothLifespanFwd s 1 F) {a : ℝ} (ha : a < 1) :
    ∃ u : Phase d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ HasCompactSupport u ∧
      (∀ α z, u (phaseRotation q hq α z) = u z) ∧ (∀ z, 0 ≤ u z) ∧ (∀ z, u z ≤ F z) ∧
      a < (∫ z, u z) ∧ 0 < (∫ z, u z) ∧
      BumpForm q hq (fun z => u z / ∫ z, u z) ∧
      ENNReal.ofReal T < smoothLifespanFwd s 1 (fun z => u z / ∫ z, u z) := by
  obtain ⟨hsup, hlip⟩ := compact_slabs (hsF.of_le (by simp)) hcF
  have had : IsRotationAdmissible s q hq F := by
    refine ⟨hp, ?_, F, hsF.continuous.lowerSemicontinuous, EventuallyEq.rfl, hiF, hsup, fun _ => hlip⟩
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hcF.mul_left
  let u := fun (j : ℕ) z => phi ((j : ℝ) + 1) (F z)
  have hu : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j) ∧ HasCompactSupport (u j) ∧
      (∀ α z, u j (phaseRotation q hq α z) = u j z) ∧ (∀ z, 0 ≤ u j z) ∧ (∀ z, u j z ≤ F z) :=
    fun j => ⟨(contDiff_phi _).comp hsF, hcF.comp_left (phi_zero _),
      fun α z => by simp only [u,hiF], fun z => phi_nonneg _ (hp.1 z), fun z => phi_le _ (hp.1 z)⟩
  have hmass : Tendsto (fun j => ∫ z, u j z) atTop (𝓝 1) := by
    rw [← hp.2.2]
    exact tendsto_integral_of_dominated_convergence F
      (fun j => (hu j).1.continuous.aestronglyMeasurable) hp.2.1
      (fun j => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hu j).2.2.2.1 z)]; exact (hu j).2.2.2.2 z)
      (ae_of_all _ fun z => tendsto_phi_nat (hp.1 z))
  obtain ⟨Ψ, hΨ, -⟩ := X5s.exists_good hs0 (by linarith) hp.1 hcF hT
  obtain ⟨K,hK⟩ := phi_lipschitz
  have hl := X5s.x5s_lifespan hd hs0 hs hq had F u
    ⟨hsF.continuous.lowerSemicontinuous, EventuallyEq.rfl, hp.1, hiF, hsup, hu,
      tendsto_loss_phi hsF.continuous hcF hp.1, hmass, fun _ =>
        ⟨⟨_, ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := K)) hlip,
          Eventually.of_forall fun j => slabLip_comp_le (hK ((j : ℝ) + 1) (by positivity)) F⟩, hlip⟩⟩ T Ψ hΨ
  obtain ⟨j, hj, hja, hjp⟩ := (hl.and ((hmass.eventually (lt_mem_nhds ha)).and
    (hmass.eventually (lt_mem_nhds zero_lt_one)))).exists
  obtain ⟨C,hC⟩ := hcF.exists_bound_of_continuous hsF.continuous
  have hC' : ∀ z, F z < C + 1 := fun z =>
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs, abs_of_nonneg (hp.1 z)] using hC z) (lt_add_one C)
  have hne : ∃ z, 1 < ((j : ℝ) + 1) * F z := by
    by_contra! h
    have hu' : u j = fun _ => 0 := funext fun z => phi_eq_zero (h z)
    simp [hu'] at hjp
  have hsupp : closure {z | 1 < ((j : ℝ) + 1) * F z} ⊆ {z | ∀ k, angMom q hq k z ≠ 0} := by
    refine (closure_minimal (s := {z | 1 < ((j : ℝ) + 1) * F z}) (t := {z | 1 ≤ ((j : ℝ) + 1) * F z}) (fun z h => (show 1 < ((j : ℝ) + 1) * F z from h).le)
      (isClosed_le continuous_const (continuous_const.mul hsF.continuous))).trans ?_
    intro z hz
    exact hnF z (fun h => by norm_num [h] at hz)
  exact ⟨u j, (hu j).1, (hu j).2.1, (hu j).2.2.1, (hu j).2.2.2.1, (hu j).2.2.2.2, hja, hjp,
    (bumpForm_of_profile hq hsF hcF hp.1 hiF (by positivity) hC' hne hsupp).2, hj⟩

end KineticRiesz.Impl.LaneE.C4
