module

public import KineticRiesz.Pro.ThMainIIDRows
public import KineticRiesz.Pro.ThMainReduction
public import KineticRiesz.Impl.LaneA.LemEstCloseQ0
public import KineticRiesz.Pro.ClassSurvivalClose
public import KineticRiesz.Impl.LaneE.CriterionC4
public import KineticRiesz.Pro.ClassSurvival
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

open KineticRiesz.Impl.LaneA KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneA.ThClassPathMeas KineticRiesz.Impl.LaneE.Criterion
variable {β η lam A A' A'' R θ : ℝ} {nG m : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}
    {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClass
variable {c Tst : ℝ} {h : Phase d → ℝ} {ζ : Pos d → ℝ}

def singleSide (N : ℕ) (_ : Fin N) : Fin 0 → ℕ := Fin.elim0

theorem singleFamily : IsGridFamily 0 4 0 (1/2) id (fun n => n^4) singleSide := by
  constructor
  · have e : (fun N : ℕ => ((N^4:ℕ):ℝ)) = fun N : ℕ => (id N : ℝ)^(4:ℝ) := by
      funext N
      norm_num
    rw [e]
    exact Asymptotics.IsEquivalent.refl
  refine ⟨1,Eventually.of_forall fun N => ⟨fun _ j => Fin.elim0 j,?_,∅,∅,?_,?_,?_,
    fun _ _ j => Fin.elim0 j,fun _ _ j => Fin.elim0 j,fun _ _ j => Fin.elim0 j⟩⟩ <;> simp

theorem singlePowers (hd : 2 ≤ d) : PowersCond d 0 0 0 4 0 (1/2) 3 2 (3/2) (2/3) (3/4) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-1 := by linarith
  norm_num [PowersCond]
  refine ⟨(div_lt_iff₀ hp).mpr (by linarith),?_,?_,fun _ => ?_⟩
  · rw [← one_div,div_lt_iff₀ hp]; linarith
  · rw [← one_div,div_lt_iff₀ hp]; linarith
  · rw [← one_div,div_lt_iff₀ (by linarith : 0 < (d:ℝ))]; linarith

#print axioms singleFamily
#print axioms singlePowers


open KineticRiesz.Impl.LaneA.ThClassStab
variable {h0 : 2*0 ≤ d}

theorem rotate_single (α : Fin 0 → ℝ) (x : Pos d) :
    planeRotation 0 h0 α x = x := by
  ext
  simp [planeRotation]

theorem angular_single (x y : Pos d) :
    angAvgForce s 0 h0 x y = rieszForce s (x-y) := by
  simp only [angAvgForce,rotate_single,setIntegral_const,Measure.real,volume_pi,
    Measure.pi_pi,Fintype.prod_empty,pow_zero,inv_one,ENNReal.toReal_one,one_smul]

theorem weight_single (sd : Fin N → Fin 0 → ℕ) (i : Fin N) :
    gridWeight N sd i = (N:ℝ)⁻¹ := by
  simp [gridWeight]

theorem acc_single (sd : Fin N → Fin 0 → ℕ) (exc : Finset (Fin N))
    (X : Fin N → Pos d) (i : Fin N) :
    accR s h0 N sd exc X i = (N:ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, rieszForce s (X i - X j) := by
  rw [accR,LemEstSelf.selfForce_eq_zero_of_q_eq_zero _ _ _ rfl,Pi.zero_apply,zero_add,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [weight_single]
  split
  · simp [rotate_single]
  · rw [angular_single]


variable {Y : ℝ → Config d N → Config d N} {S : Set (Config d N)}
  {acc : ℝ → Config d N → Fin N → Pos d} {K : Set (Pos d)}
  {δ Csp : ℝ} {sd : Fin N → Fin 0 → ℕ} {m₀ : ℕ}

theorem survivor_path (hs : 0 ≤ s)
    (hsu : survivors s h0 lam A A' A'' K δ T Csp N m₀ sd Y S acc)
    {Z : Config d N} (hz : Z ∈ S) (t : Icc (0:ℝ) T) :
    particlePath (odeField s 1) T Z t = Y t Z := by
  obtain ⟨_,exc,_,_,_,_,h⟩ := hsu
  obtain ⟨h0',hder,hacc,_,hsep,_⟩ := h Z hz
  have hy : IsCFSolution (odeField s 1) T Z (fun u => Y u Z) := by
    refine ⟨h0',?_,?_⟩
    · intro u hu i j hij he
      have hc := hsep u hu i j hij
      rw [he] at hc
      simp [gridDist] at hc
      exact not_lt_of_ge (Real.rpow_nonneg (Nat.cast_nonneg N) _) hc
    · intro u hu
      apply hasDerivWithinAt_pi.mpr
      intro i
      have he : acc u Z i = accR s h0 N sd exc (fun j => (Y u Z j).1) i := hacc i u hu
      have hd := hder i u hu
      rw [he,acc_single] at hd
      have hfi : (Finset.univ.filter (fun j : Fin N => j ≠ i)) = Finset.univ.erase i := by
        ext; simp [Finset.mem_erase]
      simpa only [odeField,pairField,one_div,hfi] using hd
  obtain ⟨_, -, hKb⟩ := Impl.LaneG.Failure.kernelBounds_rieszForce (d := d) hs
  exact particlePath_eq_of_isCFSolution (1 / N)
    (Impl.LaneG.Failure.contDiffOn_rieszForce s) hKb hs hy t

#print axioms survivor_path

theorem survivor_error (hs : 0 ≤ s)
    (hsu : survivors s h0 lam A A' A'' K δ T Csp N m₀ sd Y S acc)
    {Z : Config d N} (hz : Z ∈ S) :
    avgPath s T Φ Z = repError N sd T Φ (fun t => Y t Z) := by
  have hsu' := hsu
  obtain ⟨_,_,_,_,_,_,h⟩ := hsu'
  have hh := (h Z hz).1
  simp only [avgPath,repError,Fintype.sum_sigma,hh]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [survivor_path hs hsu hz]

theorem survivor_law (hs : 0 ≤ s)
    (hsu : survivors s h0 lam A A' A'' K δ T Csp N m₀ sd Y S acc)
    (_hS : MeasurableSet S)
    (hY : Measurable (fun p : Config d N × ℝ => Y p.2 p.1))
    {P ν : Measure (Config d N)}
    {t : Icc (0:ℝ) T}
    (hdom : (P.restrict S).map (Y t) ≤ ν) :
    ∀ U, MeasurableSet U → lawAt (odeField s 1) T P t U ≤ P Sᶜ + ν U := by
  intro U hU
  have hmeas : Measurable (fun Z : Config d N => particlePath (odeField s 1) T Z t) :=
    ContinuousMap.measurable_iff_eval.1 (measurable_particlePathC_ode hs T) t
  rw [lawAt, Measure.map_apply hmeas hU]
  have hm : Measurable (Y t) := hY.comp (show Measurable (fun x : Config d N => (x,(t:ℝ))) by fun_prop)
  refine le_trans ?_ (add_le_add le_rfl (hdom U))
  rw [Measure.map_apply hm hU,Measure.restrict_apply (hm hU)]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro z hz
  by_cases h : z ∈ S
  · exact Or.inr ⟨by simpa only [Set.mem_preimage, survivor_path hs hsu h] using hz,h⟩
  · exact Or.inl h

#print axioms survivor_error
#print axioms survivor_law

