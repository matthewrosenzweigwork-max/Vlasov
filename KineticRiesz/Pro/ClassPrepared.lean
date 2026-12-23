module
public import KineticRiesz.Pro.ClassBadRate
public import KineticRiesz.Pro.ClassOverlap
public import KineticRiesz.Pro.ThMainData

/-! All finite-size bounds for the same probability measure on DataSp. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneA.ThClassFbAsym KineticRiesz.Impl.LaneA.ThClassFbGrowth
attribute [local instance] phaseHaar configHaar
variable {d q n N k : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {c θ β η lam : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}


open ThMain
variable {sd : Fin n → Fin q → ℕ} {W : ℝ}

structure Prepared (hq : 2*q ≤ d) (μ : Phase d → ℝ) (θ W : ℝ) (N : ℕ)
    (P : Measure (DataSp d q n sd)) : Prop where
  prob : IsProbabilityMeasure P
  pos : 0 < massKept μ (trimScale n)
  lt : massKept μ (trimScale n) < 1
  raw : rawQ μ (massKept μ (trimScale n)) (arrayLaw hq N P)
  pair : between_cap hq ((4 : ℝ≥0∞) • (densMeas μ).prod (densMeas μ)) P
  reps : P.map Prod.fst ≤ (2 : ℝ≥0∞) • prodLaw μ n
  jit : ∀ᵐ ξ ∂P, NoiseOK θ ξ.2.1 ξ.2.2
  entropy : ∀ k (hk : k ≤ N), ∃ p : ℝ≥0∞, p * n ≤ repeatCost k W ∧
    klDiv (margLE k hk (arrayLaw hq N P)) (prodLaw μ k) ≤
      normalCost μ n k + p * ENNReal.ofReal (Real.log (noisyRatio d n N k θ).toReal)

theorem prepared_of_small (hb : BumpWith q hq c h μ) (hn : 0 < (n:ℝ))
    (hN : 2 ≤ N) (hs : ∀ i l, 0 < sd i l) (hsum : (∑ i, ∏ l, sd i l) = N)
    (hW : ∀ i, (n:ℝ) * gridWeight N sd i ≤ W)
    (hmp : 1/2 ≤ massKept μ (trimScale n)) (hpow : 1/2 ≤ massKept μ (trimScale n)^n)
    (hsh : ∀ z v, ‖v‖ ≤ 2*jitScale n θ → |μ z - μ (z+v)| ≤ trimScale n/2) :
    ∃ P : Measure (DataSp d q n sd), Prepared hq μ θ W N P := by
  have : Nonempty (Fin n) := ⟨⟨0, by exact_mod_cast hn⟩⟩
  have hu : 0 < trimScale n := by unfold trimScale; positivity
  have ht : 0 < jitScale n θ := by unfold jitScale; positivity
  have hm : 0 < massKept μ (trimScale n) := by linarith
  obtain ⟨⟨e⟩,hmax⟩ := vertex_size hs hsum
  obtain ⟨f,hf⟩ := exists_goodNoise (d := d) e hs ht
  refine ⟨experiment e μ (trimScale n) f,experiment_prob e hb hu hm hf,
    hm,(mass_bounds hb hu).2,raw_experiment e (by omega) hs hb hu hm hf ht hsh,?_,
    experiment_rep_bound e hb hu hm hf hpow,
    experiment_noise e hf ht (by unfold jitScale; linarith) μ _,?_⟩
  · intro a b hab
    refine (display_pair e hs hb hu hm hf ht hsh a b hab).trans ?_
    have h2 : ENNReal.ofReal (massKept μ (trimScale n))⁻¹ ≤ 2 := by
      exact (ENNReal.ofReal_le_ofReal
        (show (massKept μ (trimScale n))⁻¹ ≤ 2 by
          rw [inv_le_iff_one_le_mul₀ hm]; linarith)).trans (by norm_num)
    have h4 : (ENNReal.ofReal (massKept μ (trimScale n))⁻¹)^2 ≤ 4 :=
      (pow_le_pow_left₀ (by positivity) h2 2).trans (by norm_num)
    exact fun _ => mul_le_mul_left h4 _
  · intro k hk
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => Fintype.card (GridIdx (sd i))) Finset.univ_nonempty
    obtain ⟨p,hp,hkl⟩ := entropy_experiment e hs hb hu hm hf ht hsh (by omega) hmax
      (fun j => hi j (Finset.mem_univ j)) hk
    exact ⟨p,overlap_rate hN (hW i) hp,hkl⟩

theorem prepared_ev (hb : BumpWith q hq c h μ) (hG : IsGridFamily q β η lam nG m side)
    (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop) (hη : η < 1) (hl : lam ≤ β/2) (hθ : 0 < θ) :
    ∃ W : ℝ, ∀ᶠ N in atTop, ∃ P : Measure (DataSp d q (nG N) (side N)),
        Prepared hq μ θ W N P := by
  obtain ⟨W,N₀,hW⟩ := nGridWeight_bound q β η lam hη hl nG m side hG
  refine ⟨W, ?_⟩
  filter_upwards [hG.2.choose_spec,eventually_ge_atTop N₀,eventually_ge_atTop 2,
      hn.eventually (eventually_gt_atTop 0),trim_power hb hn,trim_margin hb hn hθ,
      (trim_limit hb hn).eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with
    N hN hW' hN2 hn' hpow hsh hmp
  exact prepared_of_small hb hn' hN2 hN.1 hN.2.1 (fun i => (hW N hW' i).2) hmp hpow hsh

end KineticRiesz.Pro.Class
