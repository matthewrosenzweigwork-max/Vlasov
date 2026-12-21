module

public import KineticRiesz.Pro.ThMainOwn
public import KineticRiesz.Pro.ThMainArray
public import KineticRiesz.Pro.ThMainRestTail
public import KineticRiesz.Pro.ThMainTailEnergy
public import KineticRiesz.Pro.ThMainPositive
public import KineticRiesz.Pro.ThMainGridSum
public import KineticRiesz.Impl.LaneA.LemEstSelf
public import KineticRiesz.Pro.ClassLaw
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

open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.LemEstSelf
open KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneA.ThClassWithinGrid
open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassSubmult
variable {β η lam A A' A'' θ : ℝ} {nG m : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

variable {δ : ℝ}

variable {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}
    [∀ N, IsProbabilityMeasure (Ξ N)] {M C : ℝ≥0∞}
    {ν : Phase d → ℝ} {b : ℕ → ℝ} {w : ℕ → Measure (Phase d)}
    [∀ n, IsProbabilityMeasure (w n)]

omit [∀ N, IsProbabilityMeasure (P N)] in
theorem grid_small (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < (d:ℝ)-1)
    (hq0 : 0 < q) (hf : IsRotationAdmissible s q hq f)
    (hP : PowersCond (d-q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m side) (hδ : 0 < δ)
    (hnoise : ∀ᶠ N in atTop, ∀ᵐ ξ ∂Ξ N, NoiseOK θ ξ.2.1 ξ.2.2 ∧
      ∀ i j, δ ≤ planeRadius q hq j (ξ.1 i).1)
    (hν : IsProbDensity ν) (hνc : Continuous ν) (hνs : HasCompactSupport ν)
    (hM : M ≠ ⊤)
    (ho : ∀ᶠ N in atTop, between_cap hq (M • (densMeas ν).prod (densMeas ν)) (Ξ N))
    (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop (𝓝 0))
    (hr : ∀ n, ENNReal.ofReal (b n) • w n ≤ densMeas f)
    (hC : C ≠ ⊤)
    (hdom : ∀ᶠ N in atTop, P N ≤ C • arrayLaw hq N (Ξ N) +
      ENNReal.ofReal (b N) • Measure.pi (fun _ : Fin N => w N)) :
    tailSmall s P := by
  obtain ⟨e,he,hown⟩ := own_rate (hq:=hq) hq0 hs hδ hP hG
  have hνt := tailK_limit hs hν hνc.measurable (iid_energy hd hs.le hsd hν hνc hνs).1
  have hMt := ENNReal.Tendsto.const_mul (a:=M) hνt (Or.inr hM)
  have hCt := ENNReal.Tendsto.const_mul (a:=C) hMt (Or.inr hC)
  simp only [mul_zero] at hCt
  intro ε hε
  filter_upwards [hCt.eventually_lt_const hε] with r hr'
  let U := M * ∫⁻ p, tailK s r p ∂((densMeas ν).prod (densMeas ν))
  have hC' := (ENNReal.Tendsto.const_mul (a:=C)
    ((ENNReal.tendsto_ofReal he).add (tendsto_const_nhds (x:=U))) (Or.inr hC)).add
    (residual_tail hd hs hsd hf hb ht w hr r)
  simp only [ENNReal.ofReal_zero,zero_add,add_zero] at hC'
  filter_upwards [hC'.eventually_lt_const hr',eventually_gt_atTop 0,
    hdom,hown,hnoise,ho] with N hN' hn hdomn hownn hnoisen hon
  have hi : within_cap s hq N (e N) (Ξ N) := by
    filter_upwards [hnoisen] with ξ hξ
    exact hownn ξ hξ.1 hξ.2
  have hh := array_tail (r:=r) hs hn hi hon
  rw [lintegral_smul_measure, smul_eq_mul] at hh
  refine le_trans (lintegral_mono' hdomn le_rfl) ?_
  rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul]
  exact (add_le_add (mul_le_mul_right hh C) le_rfl).trans hN'.le

#print axioms grid_small


open KineticRiesz.Impl.LaneA.ThClassPathMeas KineticRiesz.Impl.LaneE.Criterion

theorem grid_positive (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < (d:ℝ)-1)
    (hq0 : 0 < q) (hbum : BumpForm q hq f) (hT : 0 < T)
    (hΦ : IsRieszCharSol s f T Φ)
    (Q : (N : ℕ) → Config d N → ℝ)
    (hQ : ∀ N, (∀ Z, 0 ≤ Q N Z) ∧ IsProbabilityMeasure (configMeas (Q N)) ∧
      IsSymmetric (configMeas (Q N)) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Q N) ∧
      HasCompactSupport (Q N))
    (hi : InitCond f (fun N => configMeas (Q N)))
    (hP : PowersCond (d-q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m side) (hδ : 0 < δ)
    (hnoise : ∀ᶠ N in atTop, ∀ᵐ ξ ∂Ξ N, NoiseOK θ ξ.2.1 ξ.2.2 ∧
      ∀ i j, δ ≤ planeRadius q hq j (ξ.1 i).1)
    (hν : IsProbDensity ν) (hνc : Continuous ν) (hνs : HasCompactSupport ν)
    (hM : M ≠ ⊤)
    (ho : ∀ᶠ N in atTop, between_cap hq (M • (densMeas ν).prod (densMeas ν)) (Ξ N))
    (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop (𝓝 0))
    (hr : ∀ n, ENNReal.ofReal (b n) • w n ≤ densMeas f)
    (hC : C ≠ ⊤)
    (hdom : ∀ᶠ N in atTop, configMeas (Q N) ≤ C • arrayLaw hq N (Ξ N) +
      ENNReal.ofReal (b N) • Measure.pi (fun _ : Fin N => w N))
    (ha : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto
      (fun N => arrayLaw hq N (Ξ N) {Z | ε ≤ avgPath s T Φ Z}) atTop (𝓝 0)) :
    row s q f T hΦ Q := by
  refine positive_row hd hs hsd hq0 hbum hT hΦ Q hQ hi ?_ ?_
  · have hprob N := (hQ N).2.1
    obtain ⟨hf,hfc,hfs⟩ := bump_props hbum
    obtain ⟨c,g,hg⟩ := hbum
    have ha' := bump_isRotationAdmissible (show BumpWith q hq c g f from hg) s
    have hnc (N) : ∀ᵐ Z ∂configMeas (Q N), NoCollision Z := by
      rw [ae_iff]
      exact withDensity_absolutelyContinuous _ _ (volume_collision (by omega : 1 ≤ d))
    exact energy_of_small hd hs hsd hf hfc.continuous hfs hi (fun N => (hQ N).2.2.1) hnc
      (grid_small hd hs hsd hq0 ha' hP hG hδ hnoise hν hνc hνs hM ho hb ht hr hC hdom)
  intro ε hε
  have h := (ENNReal.Tendsto.const_mul (a:=C) (ha ε hε) (Or.inr hC)).add (ENNReal.tendsto_ofReal ht)
  simp only [mul_zero, ENNReal.ofReal_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hdom] with N hn
  refine le_trans (hn _) ?_
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right zero_le prob_le_one)

#print axioms grid_positive

