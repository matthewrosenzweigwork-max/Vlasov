module

public import KineticRiesz.Impl.LaneE.N6TopStep
public import KineticRiesz.Impl.LaneE.N6TopField
public import KineticRiesz.Impl.LaneE.FlowKin
public import KineticRiesz.Impl.LaneE.X5b
public import KineticRiesz.Impl.LaneD.L4Flow

/-!
# B2 / N6-top, part 2: the order-`n` step along one smooth solution (route L, PRD-37), `n ≥ 2`

For a smooth solution `f` (κ = 1) on `[0,b]`, `0 < b`:
* `n6_setup`: the clamped field `F = extField s f` (D), the kinetic field `H = kinV F`, its global
  flow `Y` with inverse `Yi` (A's `flow_smooth`), and the backward characteristics `Z t u = Y u ∘ Yi t`
  (D's `l4_flow`), with `f t = f₀ ∘ Z t 0` on `[0,b]` (H's `charFlow_eq_flow`);
* `supD n g R`: the supremum of `‖D^n g‖` over `closedBall 0 R`; for the slices of `f` it is continuous
  on `[0,b]` (D's `continuous_iteratedFDeriv_slice` and compactness) and bounds `‖D^n (f t)‖`
  everywhere once `f t` vanishes off `closedBall 0 R`;
* `n6_flow_top`: the uniform order-`n` field bound, from `n6_closure` with `h r = fieldC · supD n (f r) R`
  and the field-side bound `N6TopField.norm_iteratedFDeriv_rieszFieldSmooth_le`. The constant depends
  only on `(n, T, K, C0, R)` and `(d, s)`, not on `b` or `f`.

Generic in the solution; no frozen statement.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.N6Top

open Set MeasureTheory Metric
open scoped ContDiff
open KineticRiesz.Impl.LaneD.JointCont

variable {d : ℕ}

/-- The Lagrangian objects along one smooth solution. -/
theorem n6_setup {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ} {b : ℝ}
    (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) :
    ∃ Z : ℝ → ℝ → Phase d → Phase d,
      JC (FlowFin.kinV (LaneD.LocalKappa.extField s hb.le f)) ∧ (∀ t, JC (Z t)) ∧
      (∀ t u z, fderiv ℝ (Z t u) z = 1 - ∫ r in u..t,
        (fderiv ℝ (FlowFin.kinV (LaneD.LocalKappa.extField s hb.le f) r) (Z t r z)).comp
          (fderiv ℝ (Z t r) z)) ∧
      ∀ t ∈ Icc (0 : ℝ) b, ∀ z, f t z = f₀ (Z t 0 z) := by
  obtain ⟨hJC, hbd⟩ := LaneD.LocalKappa.extField_reg (κ := 1) hs hb hf
  set F := LaneD.LocalKappa.extField s hb.le f with hFdef
  have hHk : LaneD.LocalKappa.kinF 1 F = FlowFin.kinV F := by
    funext t p; simp [LaneD.LocalKappa.kinF, FlowFin.kinV]
  have hH := LaneD.LocalKappa.kinF_bdd hJC hbd 1
  rw [hHk] at hH
  obtain ⟨Y, Yi, hYeq, -, hinv, hYs, hYc, -, hDY, -⟩ := LaneA.LocalFlow.flow_smooth hH
  have hHJ : JC (FlowFin.kinV F) := ⟨hH.1, hH.2.1⟩
  have hYJ : JC Y := ⟨fun t => (hYs t).1, hYc⟩
  have hL := fun t => LaneD.L4Flow.l4_flow hHJ hYJ hinv hYs hDY t
  refine ⟨fun t u => Y u ∘ Yi t, hHJ, fun t => (hL t).1, fun t => (hL t).2.1, ?_⟩
  have hG : LaneA.LocalFlow.IsGFlow (LaneD.LocalKappa.kinF 1 F) Y := by
    rw [hHk]
    exact ⟨fun z => hYJ.continuous.comp (continuous_id.prodMk continuous_const), hYeq⟩
  have hΦ := LaneD.LocalKappa.charFlow_of_gflow hJC.continuous
    (fun t ht => LaneD.LocalKappa.extField_of_mem s hb.le f ht) hG
  obtain ⟨Y', -, -, -, -, hconst, hΦY⟩ := LaneH.charFlow_eq_flow hs hb le_rfl hb.le hf hΦ
  intro t ht z
  have h0 : Y 0 (Yi t z) = Yi t z := by
    rw [hYeq 0 (Yi t z), intervalIntegral.integral_same, add_zero]
  show f t z = f₀ (Y 0 (Yi t z))
  rw [h0]
  calc f t z = f t (Y t (Yi t z)) := by rw [(hinv t).2 z]
    _ = f t (Y' t (Yi t z)) := by rw [hΦY t ht]
    _ = f₀ (Yi t z) := hconst t ht _

/-- The supremum of `‖D^n g‖` over `closedBall 0 R`. -/
noncomputable def supD (n : ℕ) (g : Phase d → ℝ) (R : ℝ) : ℝ :=
  sSup ((fun z => ‖iteratedFDeriv ℝ n g z‖) '' closedBall 0 R)

theorem le_supD (n : ℕ) {g : Phase d → ℝ} (hg : ContDiff ℝ ∞ g) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) (z : Phase d) : ‖iteratedFDeriv ℝ n g z‖ ≤ supD n g R := by
  have hc : Continuous (fun z => ‖iteratedFDeriv ℝ n g z‖) :=
    (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  have hbdd : BddAbove ((fun z => ‖iteratedFDeriv ℝ n g z‖) '' closedBall 0 R) :=
    ((isCompact_closedBall (0 : Phase d) R).image hc).bddAbove
  by_cases hz : ‖z‖ ≤ R
  · exact le_csSup hbdd (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz))
  · have hts : tsupport g ⊆ closedBall 0 R :=
      closure_minimal (fun y hy => mem_closedBall_zero_iff.2 (hR y hy)) isClosed_closedBall
    have hzs : z ∉ tsupport g := fun h => hz (mem_closedBall_zero_iff.1 (hts h))
    have h0 : iteratedFDeriv ℝ n g z = 0 :=
      Function.notMem_support.1 fun h => hzs (support_iteratedFDeriv_subset n h)
    rw [h0, norm_zero]
    exact (norm_nonneg _).trans
      (le_csSup hbdd (mem_image_of_mem _ (mem_closedBall_self hR0)))

theorem supD_le (n : ℕ) {g : Phase d → ℝ} {R : ℝ} (hR0 : 0 ≤ R) {A : ℝ}
    (hA : ∀ z, ‖iteratedFDeriv ℝ n g z‖ ≤ A) : supD n g R ≤ A :=
  csSup_le ((nonempty_closedBall.2 hR0).image _) (by rintro _ ⟨z, -, rfl⟩; exact hA z)

theorem continuousOn_supD (n : ℕ) {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc 0 b ×ˢ univ)) (R : ℝ) :
    ContinuousOn (fun t => supD n (f t) R) (Icc 0 b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc := LaneD.TimeCont.continuous_iteratedFDeriv_slice hb hf n
  exact (isCompact_closedBall (0 : Phase d) R).continuous_sSup
    (f := fun (p : Icc (0 : ℝ) b) z => ‖iteratedFDeriv ℝ n (f p) z‖) (continuous_norm.comp hc)

/-- Kinetic field, lower orders: `‖D^j (kinV E)‖ ≤ 1 + ‖D^j E‖` for `1 ≤ j ≤ n`. -/
theorem norm_iteratedFDeriv_kinV_le {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    {E : ℝ → P → P} (hE : FlowFin.IsJCn n E) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ n) (t : ℝ)
    (p : P × P) :
    ‖iteratedFDeriv ℝ j (FlowFin.kinV E t) p‖ ≤ 1 + ‖iteratedFDeriv ℝ j (E t) p.1‖ := by
  rw [FlowFin.iteratedFDeriv_kinV hE hj]
  exact (norm_add_le _ _).trans (add_le_add (FlowFin.norm_iteratedFDeriv_kinL0_le h1 p)
    (FlowFin.norm_iteratedFDeriv_inr_fst_le hE hj t p))

/-- Kinetic field, orders `≥ 2`: `‖D^j (kinV E)‖ ≤ ‖D^j E‖`. -/
theorem norm_iteratedFDeriv_kinV_le_top {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {E : ℝ → P → P} (hE : FlowFin.IsJCn n E) {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ n) (t : ℝ)
    (p : P × P) :
    ‖iteratedFDeriv ℝ j (FlowFin.kinV E t) p‖ ≤ ‖iteratedFDeriv ℝ j (E t) p.1‖ := by
  rw [FlowFin.iteratedFDeriv_kinV hE hj, FlowFin.iteratedFDeriv_kinL0_eq_zero h2, zero_add]
  exact FlowFin.norm_iteratedFDeriv_inr_fst_le hE hj t p

/-- Uniform support: a function vanishing off `closedBall 0 R` has compact support. -/
theorem hasCompactSupport_of_le {g : Phase d → ℝ} {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) :
    HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) R) fun z hz => by
    by_contra hne
    exact hz (mem_closedBall_zero_iff.2 (hR z hne))

/-- **N6-top, order `n ≥ 2` step.** Uniform bound on `D^n` of the field along every smooth solution
on `[0,b]`, `b ≤ T`, with support in `closedBall 0 R` and field orders `1 … n-1` bounded by `K`. -/
theorem n6_flow_top {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) (n : ℕ) (hn : 2 ≤ n)
    {T K C0 R : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hC0 : 0 ≤ C0) (hR0 : 0 ≤ R)
    {f₀ : Phase d → ℝ} (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hf₀b : ∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j f₀ z‖ ≤ C0) :
    ∃ M : ℝ, ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 b f →
      (∀ t ∈ Icc (0 : ℝ) b, ∀ z, f t z ≠ 0 → ‖z‖ ≤ R) →
      (∀ t ∈ Icc (0 : ℝ) b, ∀ j, 1 ≤ j → j < n → ∀ x,
        ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ K) →
      ∀ t ∈ Icc (0 : ℝ) b, ∀ x, ‖iteratedFDeriv ℝ n (rieszFieldSmooth s (f t)) x‖ ≤ M := by
  obtain ⟨M, hM⟩ := n6_closure (B := Phase d) n hn hT (by positivity : (0 : ℝ) ≤ 1 + K) hC0
    (fieldC_nonneg hsd R) le_rfl
  refine ⟨M, fun b hb hbT f hf hR hlow t ht x => ?_⟩
  have hs := X5b.lemRange_of hs0 hsd
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨Z, hHJ, hZ, hvar, hft⟩ := n6_setup hs hb hf
  obtain ⟨hJC, -⟩ := LaneD.LocalKappa.extField_reg (κ := 1) hs hb hf
  set F := LaneD.LocalKappa.extField s hb.le f with hFdef
  have hJn : FlowFin.IsJCn n F :=
    ⟨fun r => (hJC.1 r).of_le (by exact_mod_cast le_top), fun j _ => hJC.2 j⟩
  have hFr : ∀ r ∈ Icc (0 : ℝ) b, F r = rieszFieldSmooth s (f r) := fun r hr =>
    LaneD.LocalKappa.extField_of_mem s hb.le f hr
  have hsl : ∀ r ∈ Icc (0 : ℝ) b, ContDiff ℝ ∞ (f r) := fun r hr =>
    LaneD.SpatialDecay.contDiff_slice hr hf'.smooth
  set h : ℝ → ℝ := fun r => fieldC d s R * supD n (f r) R with hh
  have hFn : ∀ r ∈ Icc (0 : ℝ) b, ∀ y,
      ‖iteratedFDeriv ℝ n (rieszFieldSmooth s (f r)) y‖ ≤ h r := fun r hr y =>
    norm_iteratedFDeriv_rieszFieldSmooth_le hs0 hsd n (hsl r hr) (hasCompactSupport_of_le (hR r hr))
      (hR r hr) (le_supD n (hsl r hr) hR0 (hR r hr)) y
  have key := hM (FlowFin.kinV F) Z f₀ h b hb.le hbT hHJ hZ hvar hf₀ hf₀b
    (fun r hr y j h1 hj => (norm_iteratedFDeriv_kinV_le hJn h1 hj.le r y).trans (by
      have h3 := hlow r hr j h1 hj y.1
      rw [hFr r hr]; linarith))
    (continuousOn_const.mul (continuousOn_supD n hb hf'.smooth R))
    (fun r hr y => (norm_iteratedFDeriv_kinV_le_top hJn hn le_rfl r y).trans
      (by rw [hFr r hr]; exact hFn r hr _))
    (fun r hr A hA => by
      have he : f r = f₀ ∘ Z r 0 := funext (hft r hr)
      rw [add_zero]
      refine mul_le_mul_of_nonneg_left (supD_le n hR0 fun z => ?_) (fieldC_nonneg hsd R)
      rw [he]; exact hA z)
    t ht
  exact (hFn t ht x).trans key

end KineticRiesz.Impl.LaneE.N6Top
