module
public import KineticRiesz.Pro.ClassOmitNear
public import KineticRiesz.Pro.ClassQExpand
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}

open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA
variable {φ φf χ : ℝ → ℝ} {bst t H : ℝ}
variable {β η lam A A' A'' R θ : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

theorem omit_choice (hb : 0 < bst) (hφ : IsDyadicPartition bst φ φf) {r₀ : ℝ} (hr : 0 < r₀) :
    ∃ (ψ : ℝ → ℝ) (U : Finset ℕ), Continuous ψ ∧ (∃ δ, 0 < δ ∧ ∀ x < δ, ψ x = 0) ∧
    (∀ z, 0 < z → ψ z + ∑' k : ℕ, φ (z/(bst/2^k)) = 1 + ∑ k ∈ U, φ (z/(bst/2^k))) ∧
    ∀ r : ℝ, 0 < r → ∃ S : Finset ℕ, (∀ k ∈ S, r ≤ bst/2^k ∧ bst/2^k ≤ r₀) ∧
      Disjoint U S ∧ (∀ k, k ∉ U ∪ S → bst/2^k ≤ r) := by
  have hset (u : ℝ) (hu : 0 < u) : ∃ V : Finset ℕ, ∀ k, k ∈ V ↔ u < bst/2^k := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (bst/u) (one_lt_two : (1:ℝ) < 2)
    refine ⟨(Finset.range m).filter fun k => u < bst/2^k, fun k => ?_⟩
    rw [Finset.mem_filter]
    refine ⟨And.right,fun hk => ⟨Finset.mem_range.mpr ?_,hk⟩⟩
    by_contra! h
    have he := (div_lt_iff₀ hu).mp (hm.trans_le (pow_le_pow_right₀ one_le_two h))
    rw [lt_div_iff₀ (by positivity : 0 < (2:ℝ)^k)] at hk
    linarith
  obtain ⟨U,hU⟩ := hset r₀ hr
  obtain ⟨hφc,hφs,hfc,⟨δ,hδ,hδ'⟩,hpart⟩ := hφ
  let ψ := fun x => φf x + ∑ k ∈ U, φ (x/(bst/2^k))
  refine ⟨ψ,U,hfc.continuous.add (continuous_finsetSum _ fun k _ =>
    hφc.continuous.comp (continuous_id.div_const _)),⟨min δ (r₀/2),by positivity,?_⟩,?_,?_⟩
  · intro x hx
    unfold ψ
    rw [hδ' x (lt_of_lt_of_le hx (min_le_left _ _)),zero_add]
    refine Finset.sum_eq_zero fun k hk => ?_
    by_contra h
    have h₁ := (le_div_iff₀ (by positivity : 0 < bst/2^k)).mp (hφs _ h).1
    linarith [(hU k).mp hk,lt_of_lt_of_le hx (min_le_right _ _)]
  · intro x hx
    unfold ψ
    rw [add_right_comm,hpart x hx]
  · intro r hr'
    obtain ⟨V,hV⟩ := hset r hr'
    refine ⟨V \ U,fun k hk => ⟨((hV k).mp (Finset.mem_sdiff.mp hk).1).le,
      not_lt.mp (fun h => (Finset.mem_sdiff.mp hk).2 ((hU k).mpr h))⟩,
      Finset.disjoint_left.mpr fun k hk hk' => (Finset.mem_sdiff.mp hk').2 hk,fun k hk => ?_⟩
    exact not_lt.mp (fun h => hk (Finset.mem_union_right _
      (Finset.mem_sdiff.mpr ⟨(hV k).mpr h,fun hu => hk (Finset.mem_union_left _ hu)⟩)))

theorem omit_rate {ξ B a C U : ℝ} (h : 1-B*a < -ξ) (hU : 0 ≤ U) (hC : 0 ≤ C) (H : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * (U * (2*(H*Real.log n))^2 *
      (C * ((n:ℝ)^(-B))^a)) ≤ (n:ℝ)^(-ξ) := by
  let A := U*(2*H)^2*C + 1
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [log_power_budget (C := 2) hA (by norm_num) h,eventually_ge_atTop 1] with n hn hn'
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hl := Real.log_natCast_nonneg n
  rw [Real.rpow_two,Real.rpow_sub hn0,Real.rpow_one] at hn
  rw [← Real.rpow_mul hn0.le,neg_mul,Real.rpow_neg hn0.le]
  refine le_trans ?_ hn
  calc
    _ = U*(2*H)^2*C * (Real.log n)^2 * ((n:ℝ) / (n:ℝ)^(B*a)) := by ring
    _ ≤ _ := by unfold A; gcongr <;> linarith

theorem quad_sum {A : Fin n → Pos d →L[ℝ] ℝ} {F : Fin n → Fin n → Pos d →L[ℝ] ℝ}
    {v : Fin n → Pos d} {e : ℝ}
    (hn : 1 ≤ (n:ℝ)) (hA : ∀ i, ‖A i‖ ≤ (n:ℝ)^e)
    (hF : ∀ i j, i ≠ j → ‖F i j‖ ≤ (n:ℝ)^e)
    (hv : ∀ i, ‖v i‖ ≤ (n:ℝ)^(-(e+1))) :
    |∑ i, A i (v i)| ≤ 1 ∧ |ordered (fun i j => F i j (v i))| ≤ 1 := by
  have hn0 := zero_lt_one.trans_le hn
  have he (i : Fin n) (f : Pos d →L[ℝ] ℝ) (hf : ‖f‖ ≤ (n:ℝ)^e) :
      |f (v i)| ≤ (n:ℝ)⁻¹ := by
    rw [← Real.norm_eq_abs]
    refine (f.le_opNorm _).trans ((mul_le_mul hf (hv i) (norm_nonneg _) (by positivity)).trans ?_)
    rw [← Real.rpow_add hn0, show e + -(e+1) = (-1:ℝ) by ring,Real.rpow_neg hn0.le,Real.rpow_one]
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun i _ => he i _ (hA i))).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hn0.ne']
  · exact (ordered_bound (by positivity : 0 ≤ (n:ℝ)⁻¹)
      (fun i j hij => he i _ (hF i j hij))).trans_eq (mul_inv_cancel₀ hn0.ne')

#print axioms omit_choice
#print axioms omit_rate
#print axioms quad_sum
end KineticRiesz.Pro.Class
