module
public import KineticRiesz.Pro.ClassProjectAverage
/-! Averaging the pair contractions in both label orders. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {d n : ℕ}
variable {μ ν ρ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

lemma project_stat (P : Fin n → Fin n → Fin n → E → E → ℝ) (x : Fin n → E) :
    triple (fun i j k => P i j k (x j) (x k)) =
      ustatNonident (symAverage P) (fun i x => x i) x := by
  have hh := both_orders (fun j k => average P j k (x j) (x k))
  refine Eq.trans ?_ hh
  unfold triple ordered average
  simp only [Finset.sum_filter,Fintype.sum_prod_type,← Finset.mul_sum,← mul_assoc,
    sq,mul_inv]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm,← Finset.filter_ne', Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j = k
  · subst k; simp
  simp [h,Ne.symm h]

def contracted (m : Fin n → Measure E) (K : Fin n → E → E → Pos d)
    (L : Fin n → Fin n → E → E → Pos d →L[ℝ] ℝ) (i j k : Fin n) :=
  project (m i) (act (K j) (L i k))

def scalarTriple (K : Fin n → E → E → Pos d)
    (L : Fin n → Fin n → E → E → Pos d →L[ℝ] ℝ) (x : Fin n → E) :=
  triple (fun i j k => L i k (x i) (x k) (K j (x i) (x j)))

def pairStat (W : Fin n → Fin n → E → E → ℝ) (x : Fin n → E) :=
  ustatNonident W (fun i x => x i) x

lemma scalar_split (m : Fin n → Measure E) (K : Fin n → E → E → Pos d)
    (L : Fin n → Fin n → E → E → Pos d →L[ℝ] ℝ) :
    (fun x => scalarTriple K L x - pairStat (symAverage (contracted m K L)) x) =
    (fun x => triple (fun i j k => rest (m i) (act (K j) (L i k)) (x i) (x j) (x k))) := by
  funext x
  rw [pairStat,←project_stat,scalarTriple]
  simp only [triple,rest,contracted,act,Finset.sum_sub_distrib,mul_sub]

lemma scalar_meas (K : Fin n → E → E → Pos d)
    (L : Fin n → Fin n → E → E → Pos d →L[ℝ] ℝ)
    (hK : ∀ j, Measurable (Function.uncurry (K j)))
    (hL : ∀ i k, i ≠ k → Measurable (Function.uncurry (L i k))) :
    Measurable (scalarTriple K L) := by
  refine measurable_const.mul (Finset.measurable_fun_sum _ (fun p hp => ?_))
  have h := act_meas (hK p.2.1) (hL p.1 p.2.2 (Finset.mem_filter.mp hp).2.2.2)
  exact h.comp ((measurable_pi_apply p.1).prodMk
    ((measurable_pi_apply p.2.1).prodMk (measurable_pi_apply p.2.2))
    : Measurable (fun x : Fin n → E => (x p.1,x p.2.1,x p.2.2)))

#print axioms scalar_split
end KineticRiesz.Pro.Class.Triple
