module
public import KineticRiesz.Pro.CorEqualTracking
public import KineticRiesz.Pro.CorEqualPaths
public import KineticRiesz.Impl.LaneF.ThClass

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid

open MeasureTheory Set Filter Topology
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain KineticRiesz.Pro.TC
open KineticRiesz.Impl.LaneA.ThClassPathMeas KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal NNReal

variable {d q : ℕ} {hq : 2*q ≤ d} {β θ s : ℝ}

abbrev ClassPaths (s : ℝ) (hq : 2*q ≤ d) (β : ℝ) (T : ℝ)
    (f : Phase d → ℝ) {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f T Φ)
    (P : (n : ℕ) → Measure (DataSp d q n (side β n q))) : Prop :=
  EqPaths (count β q) (fun _ => odeField s 1) T
    (fun n => arrayLaw hq (count β q n) (P n)) (densMeas f) (charPathOf hΦ.flow_continuous)

/-- Restriction in time uses the actual particle paths and the same data at every n. -/
theorem eqPaths_equal_restrict {S T : ℝ} {f : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hs0 : 0 ≤ s) (hTS : T ≤ S) (hΦ : IsRieszCharSol s f S Φ)
    {P : (n : ℕ) → Measure (DataSp d q n (side β n q))}
    (hP : ClassPaths s hq β S f hΦ P) :
    ClassPaths s hq β T f (LaneA.rieszCharSol_mono hΦ hTS) P := by
  intro φ ε hε
  let ι : C(Icc (0:ℝ) T,Icc (0:ℝ) S) :=
    ⟨fun t => ⟨t,t.2.1,t.2.2.trans hTS⟩,by fun_prop⟩
  let ψ : BoundedContinuousFunction (Trace d S) ℝ :=
    { toFun := fun u => φ (u.comp ι)
      continuous_toFun := φ.continuous.comp (by fun_prop)
      map_bounded' := ⟨2 * ‖φ‖,fun u v => by
        rw [Real.dist_eq,two_mul]
        exact (abs_sub _ _).trans (add_le_add (φ.norm_coe_le_norm _) (φ.norm_coe_le_norm _))⟩ }
  have he (N) (Z : Config d N) (i : Fin N) :
      ψ (pathOf (odeField s 1) S Z i) = φ (pathOf (odeField s 1) T Z i) := by
    apply congrArg φ
    ext t : 1
    exact congrFun (particle_restrict hs0 hTS Z t).symm i
  have h := hP ψ ε hε
  simp_rw [he] at h
  exact h

/-- No hypothesis T>0 is added to the frozen class conclusion: work at a
larger positive U and restrict. The small-KL branch uses the original
representative marginal, not entropy of the full grid law. -/
theorem equal_class_from_like
    (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hc : ∀ (f : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ), BumpWith q hq c h f →
      ∀ U, 0 < U → ENNReal.ofReal U < rieszTMax s f →
      ∀ Φ (hΦ : IsRieszCharSol s f U Φ), ∃ κ : ℝ, 0 < κ ∧
        ∀ P, AdmData hq θ id (fun n => side β n q) P →
          LikeCond f κ id (fun n => side β n q) P → ClassPaths s hq β U f hΦ P) :
    ∀ μ : Phase d → ℝ, BumpForm q hq μ → ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s μ →
      ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s μ T Φ,
        (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ' →
          ∀ t ∈ Icc (0:ℝ) T, Φ' t = Φ t) ∧
        ∃ κ : ℝ, 0 < κ ∧
          (∀ P, AdmData hq θ id (fun n => side β n q) P →
            LikeCond μ κ id (fun n => side β n q) P →
            (∀ n : ℕ, AEMeasurable (particlePathC (odeField s 1) T)
              (arrayLaw hq (count β q n) (P n))) ∧ ClassPaths s hq β T μ hΦ P) ∧
          (∀ P, AdmData hq θ id (fun n => side β n q) P →
            Tendsto (fun n => InformationTheory.klDiv ((P n).map Prod.fst)
              (Measure.pi fun _ : Fin n => densMeas μ) / ENNReal.ofReal (Real.log n)) atTop (𝓝 0) →
            (∀ n : ℕ, AEMeasurable (particlePathC (odeField s 1) T)
              (arrayLaw hq (count β q n) (P n))) ∧ ClassPaths s hq β T μ hΦ P) := by
  rintro μ ⟨c,h,hb⟩ T hT
  obtain ⟨U,_,hTU,hU⟩ := ENNReal.lt_iff_exists_real_btwn.mp hT
  have hU0 := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal T) hTU)
  have ht := (ENNReal.ofReal_lt_ofReal_iff hU0).mp hTU
  obtain ⟨Φ,hΦ⟩ := Impl.LaneE.TMax.exists_of_lt_rieszTMax hU
  have hΦT := LaneA.rieszCharSol_mono hΦ ht.le
  obtain ⟨κ,hκ,H⟩ := hc μ c h hb U hU0 hU Φ hΦ
  have hMeas {P : (n : ℕ) → Measure (DataSp d q n (side β n q))} (n : ℕ) :
      AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq (count β q n) (P n)) :=
    (measurable_particlePathC_ode hs0 T).aemeasurable
  refine ⟨Φ,hΦT,fun _ h' => LaneA.rieszCharSol_eqOn_of_bump hd hs0 hs hb h' hΦT,
    κ,hκ,fun P ha hl => ⟨fun n => hMeas n,eqPaths_equal_restrict hs0 ht.le hΦ (H P ha hl)⟩,?_⟩
  intro P ha hkl
  obtain ⟨hf,_,_⟩ := bump_props (show BumpForm q hq μ from ⟨c,h,hb⟩)
  have := restore_densMeas_isProb hf
  let Q := fun n : ℕ => Measure.pi fun _ : Fin n => densMeas μ
  let : ∀ n, IsProbabilityMeasure (Q n) := fun n => by unfold Q; infer_instance
  let : ∀ n, IsProbabilityMeasure ((P n).map Prod.fst) := fun n =>
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr (ha.1 n)
  have hl : LikeCond μ κ id (fun n => side β n q) P :=
    KineticRiesz.Impl.LaneA.ThClass.exists_sublaw_of_klDiv (fun n => (P n).map Prod.fst) Q id tendsto_natCast_atTop_atTop hkl hκ
  exact ⟨fun n => hMeas n,eqPaths_equal_restrict hs0 ht.le hΦ (H P ha hl)⟩

end KineticRiesz.Pro.EqualGrid
