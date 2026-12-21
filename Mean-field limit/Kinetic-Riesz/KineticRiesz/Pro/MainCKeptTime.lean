module
public import KineticRiesz.Pro.MainCKeptPoint
public import KineticRiesz.Pro.MainCJointStat
/-! Split the costs with precisely the measurability needed for two successive
lower integrals. The cutoff statistic is last and needs no measurability. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats






theorem stat_slab (N : ℕ) {V : ℝ → Phase d → Phase d → ℝ}
    (hV : Measurable (fun p : ℝ × Phase d × Phase d =>
      V (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × Config d N => ustat (V (projIcc 0 (T:ℝ) T.2 p.1)) p.2) := by
  have hx (i : Fin N) : Measurable (fun p : ℝ × Config d N => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  unfold ustat
  exact measurable_const.mul (Finset.measurable_sum _ fun r _ =>
    hV.comp (measurable_fst.prodMk ((hx r.1).prodMk (hx r.2))))

noncomputable def extraCost (K : Pos d → Pos d) (D₀ D₁ : Finset ℕ)
    (l : ℕ → ℝ) (P Y : ℕ → ℝ × Config d N → ℝ)
    (V G J : ℕ → ℝ → Config d N → ℝ) (t : ℝ) (z : Config d N) :=
  (∑ n ∈ D₁, ‖J n t z‖ₑ) + ∑ n ∈ D₁ \ D₀,
    (‖G n t z + material K (Y n) t z‖ₑ +
      clipLoss (l n) (V n t z) ((P n + Y n) (t,z)))

theorem kept_bound_time (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {D₀ D₁ : Finset ℕ} (hsub : D₀ ⊆ D₁) (l : ℕ → ℝ)
    (P Y : ℕ → ℝ × Config d N → ℝ) (V A E G J : ℕ → ℝ → Config d N → ℝ)
    (hP : ∀ n ∈ D₁, LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (P n))
    (hY : ∀ n ∈ D₁ \ D₀, LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (Y n))
    (hV : ∀ n ∈ D₁, Measurable (fun p : ℝ × Config d N => V n (projIcc 0 (T:ℝ) T.2 p.1) p.2))
    (hE : ∀ n ∈ D₁, Measurable (fun p : ℝ × Config d N => E n (projIcc 0 (T:ℝ) T.2 p.1) p.2))
    (hG : ∀ n ∈ D₁, Measurable (fun p : ℝ × Config d N => G n (projIcc 0 (T:ℝ) T.2 p.1) p.2))
    (hJ : ∀ n ∈ D₁, Measurable (fun p : ℝ × Config d N => J n (projIcc 0 (T:ℝ) T.2 p.1) p.2))

    (hid : ∀ n ∈ D₁, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ z ∂prodLaw (f t) N,
      V n t z - material K (P n) t z = A n t z - E n t z - (G n t z + J n t z)) :
    let S := fun n => if n ∈ D₀ then P n else P n + Y n
    let cost := fun U : ℝ → Config d N → ℝ≥0∞ =>
      ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, U t z ∂prodLaw (f t) N
    cost (keptCost K D₁ l S V) ≤
    cost (fun t z => ∑ n ∈ D₁, ‖E n t z‖ₑ) +
    (cost (fun t z => ∑ n ∈ D₀, ‖G n t z‖ₑ) +
    (cost (fun t z => ∑ n ∈ D₀, clipLoss (l n) (V n t z) (P n (t,z))) +
    (cost (extraCost K D₀ D₁ l P Y V G J) +
    cost (fun t z => ∑ n ∈ D₁, ‖A n t z‖ₑ)))) := by
  intro S cost
  let π := fun t => (projIcc 0 (T:ℝ) T.2 t : ℝ)
  have hπ : Continuous (fun p : ℝ × Config d N => (π p.1,p.2)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hm {g : ℝ × Config d N → ℝ} (hg : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) g) :
      Measurable (fun p : ℝ × Config d N => g (π p.1,p.2)) :=
    (hg.continuousOn.comp_continuous hπ
      (fun p => ⟨(projIcc 0 (T:ℝ) T.2 p.1).2,mem_univ _⟩)).measurable
  let X := fun U : ℕ → ℝ → Config d N → ℝ => fun D : Finset ℕ => fun t z => ∑ n ∈ D, ‖U n t z‖ₑ
  let B := fun t z => ∑ n ∈ D₀, clipLoss (l n) (V n t z) (P n (t,z))
  let R := extraCost K D₀ D₁ l P Y V G J
  have he : Measurable (fun p : ℝ × Config d N => X E D₁ (π p.1) p.2) :=
    Finset.measurable_sum _ (fun n hn => (hE n hn).enorm)
  have hg : Measurable (fun p : ℝ × Config d N => X G D₀ (π p.1) p.2) :=
    Finset.measurable_sum _ (fun n hn => (hG n (hsub hn)).enorm)
  have hb : Measurable (fun p : ℝ × Config d N => B (π p.1) p.2) :=
    Finset.measurable_sum _ (fun n hn => clipLoss_meas (hm (hP n (hsub hn))) (hV n (hsub hn)))
  have hr : Measurable (fun p : ℝ × Config d N => R (π p.1) p.2) := by
    refine (Finset.measurable_sum D₁ (fun n hn => (hJ n hn).enorm)).add
      (Finset.measurable_sum _ fun n hn => ?_)
    have hn' := (Finset.mem_sdiff.mp hn).1
    have hM : Measurable (fun p : ℝ × Config d N => material K (Y n) (π p.1) p.2) :=
      (measurable_fderiv_apply_field (Y n) (measurable_pairField ((N:ℝ)-1)⁻¹ hK2)).comp hπ.measurable
    exact ((hG n hn').add hM).enorm.add
      (clipLoss_meas ((hm (hP n hn')).add (hm (hY n hn))) (hV n hn'))
  have ha (n) (hn : n ∈ D₁ \ D₀) := material_add_ae hf₀ hsol
    (hP n (Finset.mem_sdiff.mp hn).1) (hY n hn)
  change cost _ ≤ cost (X E D₁) + (cost (X G D₀) + (cost B + (cost R + cost (X A D₁))))
  unfold cost
  rw [← add_time_cost hsol hf₀ (U := R) hr (X A D₁),
      ← add_time_cost hsol hf₀ (U := B) hb (fun t z => R t z + X A D₁ t z),
      ← add_time_cost hsol hf₀ (U := X G D₀) hg (fun t z => B t z + (R t z + X A D₁ t z)),
      ← add_time_cost hsol hf₀ (U := X E D₁) he
        (fun t z => X G D₀ t z + (B t z + (R t z + X A D₁ t z)))]
  apply lintegral_mono_ae
  filter_upwards [(Filter.eventually_all_finset D₁).2 hid,
    (Filter.eventually_all_finset (D₁ \ D₀)).2 ha] with t ht hu
  apply lintegral_mono_ae
  filter_upwards [(Filter.eventually_all_finset D₁).2 ht,
    (Filter.eventually_all_finset (D₁ \ D₀)).2 hu] with z hz hi
  refine (kept_bound_point K D₀ D₁ hsub l P Y V (fun n => A n t z)
    (fun n => E n t z) (fun n => G n t z) (fun n => J n t z) t z hz hi).trans ?_
  refine add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun n hn => ?_)) le_rfl)))
  dsimp only
  rw [ite_eq_right (Finset.mem_sdiff.mp hn).2]

#print axioms kept_bound_time
end KineticRiesz.Pro.MainC
