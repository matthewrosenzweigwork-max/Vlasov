import Mathlib
import TerminalFieldCoulomb.Existence.Uniqueness
import TerminalFieldCoulomb.Recovery.Permutation

/-!
# Exchangeability, part 1: the solution relation (`rec_space_extension`, law determination)

Launch data `LData N = (X₀, V₀, W)` (with continuous noise path) and solution paths
`SPath N = (X, V)` live in the Polish spaces `C(ℝ≥0, Fin N → Space)`.  `SolRel N ν` is the Borel set
of pairs `(d, z)` such that `z` is a global collision-free solution of `eq:system` driven by `d`
(`measurableSet_solRel`).  It is functional (`solRel_functional`: pathwise uniqueness, deterministic
ODE uniqueness), invariant under relabelling (`solRel_perm`), and a Borel set with functional fibres
carries at most one measure with a given first marginal (`measure_eq_of_functional`,
Lusin–Souslin).
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Existence

variable {N : ℕ}

/-- Launch data: initial positions, initial velocities and the (continuous) noise path. -/
abbrev LData (N : ℕ) := Cfg N × Cfg N × C(ℝ≥0, Cfg N)

/-- Solution data: position and velocity paths. -/
abbrev SPath (N : ℕ) := C(ℝ≥0, Cfg N) × C(ℝ≥0, Cfg N)

/-- A position path is collision free on every compact time interval, with a uniform margin. -/
def NoCollPath (x : C(ℝ≥0, Cfg N)) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ t : ℝ≥0, (t : ℝ) ≤ n → ∀ i j, i ≠ j →
    1 / ((m : ℝ) + 1) ≤ ‖x t i - x t j‖

/-- The integral equation of `eq:system` at time `t`, particle `i`. -/
def EqAt (ν : ℝ) (p : LData N × SPath N) (t : ℝ≥0) (i : Fin N) : Prop :=
  p.2.1 t i = p.2.1 0 i + ∫ s in Icc (0 : ℝ) t, p.2.2 s.toNNReal i ∧
  p.2.2 t i = p.2.2 0 i + (∫ s in Icc (0 : ℝ) t, pairForce N (p.2.1 s.toNNReal) i) +
    Real.sqrt (2 * ν) • p.1.2.2 t i

/-- A countable dense set of times. -/
noncomputable def qseq : ℕ → ℝ≥0 := denseSeq ℝ≥0

/-- The solution relation between launch data and solution paths. -/
def SolRel (N : ℕ) (ν : ℝ) : Set (LData N × SPath N) :=
  {p | p.2.1 0 = p.1.1 ∧ p.2.2 0 = p.1.2.1 ∧ NoCollPath p.2.1 ∧ ∀ k i, EqAt ν p (qseq k) i}

theorem measurable_pairForce (N : ℕ) (i : Fin N) : Measurable fun x : Fin N → Space => pairForce N x i := by
  unfold pairForce coulombForce
  fun_prop

theorem measurable_eval_toNNReal {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    Measurable fun a : C(ℝ≥0, E) × ℝ => a.1 a.2.toNNReal :=
  (continuous_eval.comp
    (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))).measurable

theorem measurable_path_coord (i : Fin N) (s : ℝ≥0) :
    Measurable fun z : C(ℝ≥0, Cfg N) => z s i :=
  (measurable_pi_apply i).comp (continuous_eval_const s).measurable

theorem measurable_setIntegral {α : Type*} [MeasurableSpace α] {F : α → ℝ → Space}
    (hF : Measurable fun q : α × ℝ => F q.1 q.2) (S : Set ℝ) :
    Measurable fun a => ∫ s in S, F a s :=
  (hF.stronglyMeasurable.integral_prod_right (ν := volume.restrict S)).measurable

theorem measurableSet_noCollPath :
    MeasurableSet {x : C(ℝ≥0, Cfg N) | NoCollPath x} := by
  have e : {x : C(ℝ≥0, Cfg N) | NoCollPath x} = ⋂ n : ℕ, ⋃ m : ℕ, ⋂ t : ℝ≥0, ⋂ (_ : (t : ℝ) ≤ n),
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x : C(ℝ≥0, Cfg N) | 1 / ((m : ℝ) + 1) ≤ ‖x t i - x t j‖} := by
    ext x; simp [NoCollPath]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => IsClosed.measurableSet ?_
  refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le continuous_const ?_
  have h1 : Continuous fun x : C(ℝ≥0, Cfg N) => x t := continuous_eval_const t
  fun_prop

theorem measurableSet_eqAt (ν : ℝ) (t : ℝ≥0) (i : Fin N) :
    MeasurableSet {p : LData N × SPath N | EqAt ν p t i} := by
  have cX : Continuous fun p : LData N × SPath N => p.2.1 := continuous_fst.comp continuous_snd
  have cV : Continuous fun p : LData N × SPath N => p.2.2 := continuous_snd.comp continuous_snd
  have cW : Continuous fun p : LData N × SPath N => p.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hX : ∀ s, Measurable fun p : LData N × SPath N => p.2.1 s i := fun s =>
    (measurable_path_coord i s).comp cX.measurable
  have hV : ∀ s, Measurable fun p : LData N × SPath N => p.2.2 s i := fun s =>
    (measurable_path_coord i s).comp cV.measurable
  have hW : ∀ s, Measurable fun p : LData N × SPath N => p.1.2.2 s i := fun s =>
    (measurable_path_coord i s).comp cW.measurable
  have hI1 : Measurable fun p : LData N × SPath N => ∫ s in Icc (0 : ℝ) t, p.2.2 s.toNNReal i := by
    refine measurable_setIntegral (F := fun (p : LData N × SPath N) (s : ℝ) => p.2.2 s.toNNReal i) ?_ _
    have : Continuous fun q : (LData N × SPath N) × ℝ => q.1.2.2 q.2.toNNReal i :=
      (continuous_apply i).comp (continuous_eval.comp
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_real_toNNReal.comp continuous_snd)))
    exact this.measurable
  have hI2 : Measurable fun p : LData N × SPath N =>
      ∫ s in Icc (0 : ℝ) t, pairForce N (p.2.1 s.toNNReal) i := by
    refine measurable_setIntegral (F := fun (p : LData N × SPath N) (s : ℝ) => pairForce N (p.2.1 s.toNNReal) i) ?_ _
    have : Measurable fun q : (LData N × SPath N) × ℝ => q.1.2.1 q.2.toNNReal := by
      have : Continuous fun q : (LData N × SPath N) × ℝ => q.1.2.1 q.2.toNNReal :=
        continuous_eval.comp
          (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk
            (continuous_real_toNNReal.comp continuous_snd))
      exact this.measurable
    exact (measurable_pairForce N i).comp this
  exact (measurableSet_eq_fun (hX t) ((hX 0).add hI1)).inter
    (measurableSet_eq_fun (hV t) (((hV 0).add hI2).add ((hW t).const_smul (Real.sqrt (2 * ν)) : Measurable fun p : LData N × SPath N => Real.sqrt (2 * ν) • p.1.2.2 t i)))

theorem measurableSet_solRel (ν : ℝ) : MeasurableSet (SolRel N ν) := by
  have h1 : MeasurableSet {p : LData N × SPath N | p.2.1 0 = p.1.1} := by
    refine measurableSet_eq_fun ?_ ?_
    · exact (continuous_eval_const (0 : ℝ≥0)).measurable.comp
        (continuous_fst.comp continuous_snd).measurable
    · exact (continuous_fst.measurable).comp measurable_fst
  have h2 : MeasurableSet {p : LData N × SPath N | p.2.2 0 = p.1.2.1} := by
    refine measurableSet_eq_fun ?_ ?_
    · exact (continuous_eval_const (0 : ℝ≥0)).measurable.comp
        (continuous_snd.comp continuous_snd).measurable
    · exact (continuous_fst.comp continuous_snd).measurable.comp measurable_fst
  have h3 : MeasurableSet {p : LData N × SPath N | NoCollPath p.2.1} :=
    measurableSet_noCollPath.preimage (continuous_fst.comp continuous_snd).measurable
  have h4 : MeasurableSet {p : LData N × SPath N | ∀ k i, EqAt ν p (qseq k) i} := by
    have : {p : LData N × SPath N | ∀ k i, EqAt ν p (qseq k) i} =
        ⋂ k, ⋂ i, {p | EqAt ν p (qseq k) i} := by ext p; simp
    rw [this]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun i => measurableSet_eqAt ν _ i
  exact h1.inter (h2.inter (h3.inter h4))

/-! ### Deterministic uniqueness -/

theorem continuous_setIntegral_Icc {f : ℝ → Space} (hf : Continuous f) :
    Continuous fun t : ℝ≥0 => ∫ s in Icc (0 : ℝ) t, f s := by
  have e : (fun t : ℝ≥0 => ∫ s in Icc (0 : ℝ) t, f s) =
      fun t : ℝ≥0 => ∫ s in (0 : ℝ)..t, f s := by
    funext t
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le t.2).symm
  rw [e]
  exact (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0).comp
    NNReal.continuous_coe

theorem NoCollPath.ne {x : C(ℝ≥0, Cfg N)} (h : NoCollPath x) (t : ℝ≥0) (i j : Fin N)
    (hij : i ≠ j) : x t i ≠ x t j := by
  obtain ⟨m, hm⟩ := h ⌈(t : ℝ)⌉₊
  intro heq
  have := hm t (Nat.le_ceil _) i j hij
  rw [heq, sub_self, norm_zero] at this
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  linarith

theorem NoCollPath.continuous_force {x : C(ℝ≥0, Cfg N)} (h : NoCollPath x) :
    Continuous fun s : ℝ => pairForce N (x s.toNNReal) :=
  (continuousOn_pairForce N).comp_continuous (x.continuous.comp continuous_real_toNNReal)
    (fun _ => fun i j hij => h.ne _ i j hij)

theorem eqAt_all {ν : ℝ} {p : LData N × SPath N} (hc : NoCollPath p.2.1)
    (h : ∀ k i, EqAt ν p (qseq k) i) : ∀ t i, EqAt ν p t i := by
  intro t i
  have hd : DenseRange qseq := denseRange_denseSeq ℝ≥0
  have hV : Continuous fun s : ℝ => p.2.2 s.toNNReal :=
    p.2.2.continuous.comp continuous_real_toNNReal
  have hVi : Continuous fun s : ℝ => p.2.2 s.toNNReal i := (continuous_apply i).comp hV
  have hFi : Continuous fun s : ℝ => pairForce N (p.2.1 s.toNNReal) i :=
    (continuous_apply i).comp hc.continuous_force
  have c1 := continuous_setIntegral_Icc hVi
  have c2 := continuous_setIntegral_Icc hFi
  have cX : Continuous fun t : ℝ≥0 => p.2.1 t i := (continuous_apply i).comp p.2.1.continuous
  have cV : Continuous fun t : ℝ≥0 => p.2.2 t i := (continuous_apply i).comp p.2.2.continuous
  have cW : Continuous fun t : ℝ≥0 => p.1.2.2 t i := (continuous_apply i).comp p.1.2.2.continuous
  have e1 := hd.equalizer (g := fun t : ℝ≥0 => p.2.1 t i)
    (h := fun t : ℝ≥0 => p.2.1 0 i + ∫ s in Icc (0 : ℝ) t, p.2.2 s.toNNReal i) cX
    (continuous_const.add c1) (funext fun k => (h k i).1)
  have e2 := hd.equalizer (g := fun t : ℝ≥0 => p.2.2 t i)
    (h := fun t : ℝ≥0 => p.2.2 0 i + (∫ s in Icc (0 : ℝ) t, pairForce N (p.2.1 s.toNNReal) i) +
      Real.sqrt (2 * ν) • p.1.2.2 t i) cV
    ((continuous_const.add c2).add
      (cW.const_smul (Real.sqrt (2 * ν)))) (funext fun k => (h k i).2)
  exact ⟨congrFun e1 t, congrFun e2 t⟩

theorem solRel_functional {ν : ℝ} {d : LData N} {z z' : SPath N}
    (h : (d, z) ∈ SolRel N ν) (h' : (d, z') ∈ SolRel N ν) : z = z' := by
  obtain ⟨h1, h2, hc, he⟩ := h
  obtain ⟨h1', h2', hc', he'⟩ := h'
  have he := eqAt_all hc he
  have he' := eqAt_all hc' he'
  simp only at h1 h2 hc h1' h2' hc' he he'
  have hFE : ∀ (z : SPath N), NoCollPath z.1 → (∀ t i, EqAt ν (d, z) t i) →
      FrozenEq N ν (fun t => z.1 t) (fun t => z.2 t) (fun t => d.2.2 t) := by
    intro z hc he t i
    refine ⟨?_, (he t i).1, (he t i).2⟩
    exact ((continuous_apply i).comp hc.continuous_force).integrableOn_Icc
  have hF := hFE z hc he
  have hF' := hFE z' hc' he'
  have hw : Continuous fun t => noisePath (fun t i => d.2.2 t i) t := by
    refine continuous_pi fun ik => ?_
    exact (PiLp.continuous_apply 2 _ ik.2).comp ((continuous_apply ik.1).comp d.2.2.continuous)
  have hy := isPathSolution_of_frozenEq (ν := ν) (g := fun t i => d.2.2 t i) z.1.continuous
    z.2.continuous (fun t => hc.ne t) hF
  have hy' := isPathSolution_of_frozenEq (ν := ν) (g := fun t i => d.2.2 t i) z'.1.continuous
    z'.2.continuous (fun t => hc'.ne t) hF'
  have e0 : (z.1 0, z.2 0) = (z'.1 0, z'.2 0) := by rw [h1, h2, h1', h2']
  rw [e0] at hy
  have key := HRS.ode_additive_unique (noColl N) (isOpen_noColl N) (drift N)
    (isLocLipschitzDrift_drift N) (noiseVec N ν) _ hw _ hy hy'
    (fun _ _ _ => fun i j hij => hc.ne _ i j hij) (fun _ _ _ => fun i j hij => hc'.ne _ i j hij)
  have hz : ∀ t : ℝ≥0, z.1 t = z'.1 t ∧ z.2 t = z'.2 t := fun t => by
    have := key t t.2 (by simp)
    simpa [toPath] using this
  exact Prod.ext (ContinuousMap.ext fun t => (hz t).1) (ContinuousMap.ext fun t => (hz t).2)

/-! ### Relabelling -/

/-- Relabel the particles of a continuous configuration path. -/
def permPath (σ : Equiv.Perm (Fin N)) (w : C(ℝ≥0, Cfg N)) : C(ℝ≥0, Cfg N) :=
  ⟨fun t j => w t (σ j), continuous_pi fun j => (continuous_apply (σ j)).comp w.continuous⟩

@[simp] theorem permPath_apply (σ : Equiv.Perm (Fin N)) (w : C(ℝ≥0, Cfg N)) (t : ℝ≥0)
    (j : Fin N) : permPath σ w t j = w t (σ j) := rfl

theorem permPath_apply' (σ : Equiv.Perm (Fin N)) (w : C(ℝ≥0, Cfg N)) (t : ℝ≥0) :
    permPath σ w t = fun j => w t (σ j) := rfl

theorem measurable_permPath (σ : Equiv.Perm (Fin N)) : Measurable (permPath σ) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact measurable_pi_iff.2 fun j => measurable_path_coord (σ j) t

/-- Relabelled launch data. -/
def permLData (σ : Equiv.Perm (Fin N)) (d : LData N) : LData N :=
  ((fun j => d.1 (σ j)), (fun j => d.2.1 (σ j)), permPath σ d.2.2)

/-- Relabelled solution paths. -/
def permSPath (σ : Equiv.Perm (Fin N)) (z : SPath N) : SPath N :=
  (permPath σ z.1, permPath σ z.2)

theorem measurable_permLData (σ : Equiv.Perm (Fin N)) : Measurable (permLData σ) :=
  ((measurable_perm_pi σ).comp measurable_fst).prodMk
    (((measurable_perm_pi σ).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_permPath σ).comp (measurable_snd.comp measurable_snd)))

theorem measurable_permSPath (σ : Equiv.Perm (Fin N)) : Measurable (permSPath σ) :=
  ((measurable_permPath σ).comp measurable_fst).prodMk ((measurable_permPath σ).comp measurable_snd)

theorem solRel_perm (σ : Equiv.Perm (Fin N)) {ν : ℝ} {d : LData N} {z : SPath N}
    (h : (d, z) ∈ SolRel N ν) : (permLData σ d, permSPath σ z) ∈ SolRel N ν := by
  obtain ⟨h1, h2, hc, he⟩ := h
  simp only at h1 h2 hc he
  refine ⟨?_, ?_, ?_, fun k i => ?_⟩
  · show (fun j => z.1 0 (σ j)) = fun j => d.1 (σ j)
    rw [h1]
  · show (fun j => z.2 0 (σ j)) = fun j => d.2.1 (σ j)
    rw [h2]
  · intro n
    obtain ⟨m, hm⟩ := hc n
    exact ⟨m, fun t ht i j hij => hm t ht (σ i) (σ j) (fun e => hij (σ.injective e))⟩
  · obtain ⟨e1, e2⟩ := he k (σ i)
    refine ⟨?_, ?_⟩
    · simpa [permSPath, permLData] using e1
    · simpa [permSPath, permLData, permPath_apply', pairForce_perm] using e2

/-- Two measures on a standard Borel product, both concentrated on a Borel set `R` meeting every
vertical fibre in at most one point and with the same first marginal, coincide (Lusin–Souslin). -/
theorem measure_eq_of_functional {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β] [MeasurableSpace.CountablySeparated α]
    {R : Set (α × β)} (hR : MeasurableSet R)
    (hinj : ∀ p ∈ R, ∀ q ∈ R, p.1 = q.1 → p = q)
    {Λ Λ' : Measure (α × β)} (hΛ : Λ Rᶜ = 0) (hΛ' : Λ' Rᶜ = 0)
    (hm : Λ.map Prod.fst = Λ'.map Prod.fst) : Λ = Λ' := by
  have key : ∀ (M : Measure (α × β)), M Rᶜ = 0 → ∀ A, MeasurableSet A →
      M A = (M.map Prod.fst) (Prod.fst '' (A ∩ R)) := by
    intro M hM A hA
    have hB : MeasurableSet (Prod.fst '' (A ∩ R)) :=
      MeasurableSet.image_of_measurable_injOn (hA.inter hR) measurable_fst
        (fun p hp q hq h => hinj p hp.2 q hq.2 h)
    rw [Measure.map_apply measurable_fst hB]
    have e : Prod.fst ⁻¹' (Prod.fst '' (A ∩ R)) ∩ R = A ∩ R := by
      ext p
      constructor
      · rintro ⟨⟨q, hq, hqp⟩, hpR⟩
        have := hinj q hq.2 p hpR hqp
        rw [← this]; exact hq
      · rintro ⟨hpA, hpR⟩
        exact ⟨⟨p, ⟨hpA, hpR⟩, rfl⟩, hpR⟩
    calc M A = M (A ∩ R) := (measure_inter_conull hM).symm
      _ = M (Prod.fst ⁻¹' (Prod.fst '' (A ∩ R)) ∩ R) := by rw [e]
      _ = M (Prod.fst ⁻¹' (Prod.fst '' (A ∩ R))) := measure_inter_conull hM
  ext A hA
  rw [key Λ hΛ A hA, key Λ' hΛ' A hA, hm]


end TerminalFieldCoulomb.Recovery
