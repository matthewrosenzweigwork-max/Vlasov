module
public import KineticRiesz.Pro.ClassProjectIdentity
public import KineticRiesz.Pro.ClassDyadControl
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

variable {b p a C J ξ η : ℝ}

lemma scalar_sum (K : Fin n → E → E → Pos d)
    (L : ℕ → Fin n → Fin n → E → E → Pos d →L[ℝ] ℝ) (S : Finset ℕ) (x : Fin n → E) :
    scalarTriple K (fun i j u v => ∑ k ∈ S, L k i j u v) x =
      ∑ k ∈ S, scalarTriple K (L k) x := by
  simp only [scalarTriple,triple,ContinuousLinearMap.sum_apply,← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

lemma pair_sum (W : ℕ → Fin n → Fin n → E → E → ℝ) (S : Finset ℕ) (x : Fin n → E) :
    statSum S W x = ∑ k ∈ S, pairStat (W k) x := by
  simp only [pairStat,statSum,ustatNonident,← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm


theorem triple_dyad (E : Type*) [MeasurableSpace E] (d : ℕ)
    (hb : 0 < b) (hp : 0 < p) (ha : 0 ≤ a) (hC : 0 < C) (hJ : 0 ≤ J)
    (hη : 0 < η) (hηa : η*a < 1) (hξ : ξ ≤ η*(p/2)) (hξ' : ξ ≤ 1/8) :
    ∃ D L ε : ℝ, 0 < D ∧ 0 < L ∧ 0 < ε ∧
    ∀ᶠ n : ℕ in atTop, ∀ (m : Fin n → Measure E) [∀ i, IsProbabilityMeasure (m i)]
      (K : Fin n → E → E → Pos d) (G : ℕ → Fin n → Fin n → E → E → Pos d →L[ℝ] ℝ)
      (U : ℕ → Fin n → Fin n → E → E → ℝ),
      DyadData m U b p a C →
      (∀ k, Measurable (scalarTriple K (G k)) ∧
        eLpNorm (fun x => scalarTriple K (G k) x - pairStat (U k) x) 1 (Measure.pi m) ≤
          ENNReal.ofReal (J * (b/2^k)^p * (n:ℝ)^((-1:ℝ)/8))) →
      ∀ S : Finset ℕ, ∃ W : Fin n → Fin n → E → E → ℝ,
        PairData m W D (L*(1+Real.log n)^L) ((n:ℝ)^(1-ε)) ∧
        ∃ R : (Fin n → E) → ℝ, Measurable R ∧ (∀ x, 0 ≤ R x) ∧
          (∫⁻ x, ENNReal.ofReal (R x) ∂Measure.pi m) ≤ ENNReal.ofReal (D*(n:ℝ)^(-ξ)) ∧
          ∀ x, |scalarTriple K (fun i j y z => ∑ k ∈ S, G k i j y z) x - pairStat W x| ≤ R x := by
  obtain ⟨D,L,ε,hD,hL,hε,hbig⟩ := retained_data E hb hp ha hη hηa hC
  obtain ⟨B,hB,hsmall⟩ := dyad_small hb hp
  obtain ⟨A,hA,hmass⟩ := dyad_mass hb hp
  let D' := max (D*b^(p/2)) (J*A+C*B)
  have hD' : 0 < D' := by unfold D'; positivity
  refine ⟨D',L,ε,hD',hL,hε,?_⟩
  filter_upwards [hbig,eventually_ge_atTop 1] with n hbig hn
  intro m _ K G U hd ht S
  classical
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  let P := fun k : ℕ => (n:ℝ)^(-η) ≤ b/2^k
  let S₁ := S.filter P
  let S₂ := S.filter (fun k => ¬ P k)
  let W := fun i j y z => ∑ k ∈ S₁, U k i j y z
  have hW : PairData m W D' (L*(1+Real.log n)^L) ((n:ℝ)^(1-ε)) :=
    (hbig m U hd S₁ b hb.le fun k hk => ⟨(Finset.mem_filter.mp hk).2,
      div_le_self hb.le (one_le_pow₀ (by norm_num))⟩).mono (le_max_left _ _) le_rfl le_rfl
  have hc : ∑ k ∈ S₂, C * (b/2^k)^p ≤ C*B * (n:ℝ)^(-ξ) := by
    rw [← Finset.mul_sum,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hsmall _ S₂ (by positivity : 0 ≤ (n:ℝ)^(-η))
      (fun k hk => le_of_not_ge (Finset.mem_filter.mp hk).2)).trans ?_) hC.le
    rw [← Real.rpow_mul hn'.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hB.le
  have hsmall' := (hd.sum hb hC S₂).mono hc le_rfl le_rfl
  have hs : eLpNorm (statSum S₂ U) 1 (Measure.pi m) ≤ ENNReal.ofReal (C*B * (n:ℝ)^(-ξ)) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      (ustat_second_moment m _ hsmall'.centered (by positivity) hsmall'.normB hn)
  let R := fun x => scalarTriple K (fun i j y z => ∑ k ∈ S, G k i j y z) x - pairStat W x
  let F := fun k x => scalarTriple K (G k) x - pairStat (U k) x
  have hR : R = (fun x => ∑ k ∈ S, F k x) + statSum S₂ U := by
    funext x
    change scalarTriple K _ x - statSum S₁ U x = (∑ k ∈ S, F k x) + statSum S₂ U x
    unfold F
    rw [scalar_sum, Finset.sum_sub_distrib,←pair_sum,statSum_split S P]
    unfold S₁ S₂; ring
  have hm : Measurable R := by
    rw [hR]
    have hF (k) : Measurable (F k) := (ht k).1.sub (hd k).stat_meas
    exact (Finset.measurable_fun_sum S fun k _ => hF k).add hsmall'.stat_meas
  refine ⟨W,hW,fun x => |R x|,hm.abs,fun x => abs_nonneg _,?_,fun _ => le_rfl⟩
  simp_rw [← Real.enorm_eq_ofReal_abs]
  rw [← eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable,hR]
  have ht' : eLpNorm (fun x => ∑ k ∈ S, F k x) 1 (Measure.pi m) ≤
      ENNReal.ofReal (J*A * (n:ℝ)^(-ξ)) := by
    refine (bound_sum (Measure.pi m) le_rfl S (B:=F)
      (C := fun k => J*(b/2^k)^p * (n:ℝ)^((-1:ℝ)/8))
      (fun _ _ => by positivity) (fun k _ => (ht k).2)).trans ?_
    rw [← Finset.sum_mul,←Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_mul_of_nonneg_left (hmass S) hJ)
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity) (by positivity))
  refine (eLpNorm_add_le le_rfl).trans ((add_le_add ht' hs).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),←add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms triple_dyad
end KineticRiesz.Pro.Class.Triple
