module

public import KineticRiesz.Pro.ThMainMesh
public import KineticRiesz.Pro.ThMainUpper
public import KineticRiesz.Pro.ThMainWeighted
public import KineticRiesz.Pro.ThMainPush
public import KineticRiesz.Pro.ThMainPosition
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

theorem tracking_upgrade (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    (hi : InitCond f P) (hsym : ∀ N, IsSymmetric (P N))
    (hnc : ∀ N, ∀ᵐ Z ∂P N, NoCollision Z)
    (he : Tendsto (fun N => error s (vlasovEnergy s f) (P N)) atTop (𝓝 0))
    (ha : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun N => P N {Z | η ≤ avgPath s T Φ Z})
      atTop (𝓝 0))
    (hE : ∀ t : Icc (0:ℝ) T, ∃ u, Continuous u ∧ (∀ z, 0 ≤ u z) ∧
      pushDensity f Φ t = densMeas u ∧ vlasovEnergy s f = vlasovEnergy s u) :
    Tracking (fun N => N) (fun _ => odeField s 1) T P (fun t => Φ t) := by
  obtain ⟨R,hR,hR0,hRK,hU⟩ := slab_compact hfs hΦ
  obtain ⟨A,C,hA,hbd⟩ := track_bound hd hs0 hs hf hT hΦ
  let E := vlasovEnergy s f
  let B := A + (1+T^2)*4
  let D := A*(E + 2*R)+C
  have hB : 0 ≤ B := by unfold B; positivity
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hsmall : Tendsto (fun δ : ℝ => ENNReal.ofReal ((1+T^2)*5*δ)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun δ : ℝ => (1+T^2)*5*δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
        (tendsto_id (x:=𝓝 (0:ℝ)))).const_mul ((1+T^2)*5))
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  obtain ⟨δ,hδ,hδ'⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (hsmall.eventually_lt_const hε)).exists
  have htr (t : Icc (0:ℝ) T) : ∃ r, 0 < r ∧ r ≤ 2*R ∧
      Tendsto (fun N => P N {Z | trEnergy s r (2*R) (Φ t ∘ Z) < E - δ})
        atTop (𝓝 0) := by
    obtain ⟨u,hu,hu0,hm,heu⟩ := hE t
    have hψ : Measurable (Φ t) :=
      (hΦ.flow_continuous.comp_continuous (continuous_const.prodMk continuous_id)
        (fun z => ⟨t.property, mem_univ z⟩)).measurable
    obtain ⟨hr,hc,hp⟩ := push_compact hf hfc.measurable hψ hu hu0 hm (hRK t)
    unfold E
    rw [heu]
    exact tr_low hd hs0 hf hi hsym hψ hp hu.measurable hm (iid_energy hd hs0 hs hp hu hc).1
      hr le_rfl (by positivity) hδ


  obtain ⟨S,hS,hS0,hgood⟩ := mesh hs0 hR hδ hRK hU htr ha
  have ht := ((ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal B) he (Or.inr ENNReal.ofReal_ne_top)).add
    (tendsto_const_nhds (x:=ENNReal.ofReal ((1+T^2)*5*δ)))).add
    (ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal D) hS0 (Or.inr ENNReal.ofReal_ne_top))
  simp only [mul_zero,zero_add,add_zero] at ht
  filter_upwards [eventually_gt_atTop 0, ht.eventually_lt_const hδ'] with n hn hn'
  refine le_trans ?_ hn'.le
  obtain ⟨i,hi'⟩ := first_label (u:=fun _ => f) (fun _ => hf) hi.1 n hn
  refine track_ineq hB (hS n) ?_
  filter_upwards [hnc n, support_all (hsym n) i hi' hfc.measurable] with Z hZ hpos
  intro t
  by_cases hbad : Z ∈ S n
  · rw [indicator_of_mem hbad]
    refine (hbd n hn Z hZ t).trans ?_
    have hp := compact_energy hs0 hR (Z:=Z) (fun i => hR0 _ (hpos i)) E
    have hh := mul_le_mul_of_nonneg_left hp hA
    change A * modEnergy s Z + C ≤ B * |particleEnergy s Z - E| + (1+T^2)*5*δ + D
    unfold D B
    linarith only [hh,show 0 ≤ (1+T^2)*5*δ by positivity,
      show 0 ≤ (1+T^2)*4*|particleEnergy s Z-E| by positivity]
  rw [indicator_of_notMem hbad,add_zero]
  refine (position_le hs0 hT hΦ hn Z hZ (hgood n hn Z hZ hpos hbad) t).trans ?_
  change (1+T^2) * (4 * |particleEnergy s Z - E| + 5*δ) ≤
    B * |particleEnergy s Z - E| + (1+T^2)*5*δ
  unfold B
  linarith only [mul_nonneg hA (abs_nonneg (particleEnergy s Z-E))]

#print axioms tracking_upgrade

