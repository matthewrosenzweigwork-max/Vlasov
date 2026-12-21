module
public import KineticRiesz.Pro.MainCEqualSum
public import KineticRiesz.Pro.MainCEqualSlab
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.PairFlow

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b l R h t : ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ}

variable {E X Y : Phase d → Phase d → ℝ}

theorem sub_ae (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    (hX : Integrable (Function.uncurry X) (μ.prod μ))
    (hY : Integrable (Function.uncurry Y) (μ.prod μ))
    (he : Function.uncurry E =ᵐ[μ.prod μ] Function.uncurry (fun x y => X x y - Y x y)) :
    scalar N μ E = scalar N μ X - scalar N μ Y ∧
      ∀ᵐ Z ∂sameProd μ N, sameDev μ E Z = sameDev μ X Z - sameDev μ Y Z := by
  have hm : pairMean μ E = pairMean μ (fun x y => X x y - Y x y) := integral_congr_ae he
  have hm' : pairMean μ (fun x y => X x y - Y x y) = pairMean μ X - pairMean μ Y :=
    integral_sub hX hY
  refine ⟨by unfold scalar; rw [hm,hm']; ring,?_⟩
  filter_upwards [ustat_eq_ae μ N he] with Z hZ
  rw [← sameDev_sub μ hX hY,sameDev,hZ,hm]
  rfl

variable {S : ℕ → Finset ℕ}
    {F G D : ℕ → ℕ → ℝ → Phase d → Phase d → ℝ}

theorem combine (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hF : ∀ N, ∀ n ∈ S N, Measurable (fun p : ℝ × Phase d × Phase d =>
      F N n (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2))
    (h : ∀ N, ∀ n ∈ S N, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      let μ := densMeas (f t)
      Integrable (Function.uncurry (F N n t)) (μ.prod μ) ∧
      Integrable (Function.uncurry (G N n t)) (μ.prod μ) ∧
      Function.uncurry (D N n t) =ᵐ[μ.prod μ] Function.uncurry
        (fun x y => F N n t x y - G N n t x y))
    (hu : Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, ∑ n ∈ S N,
      ‖sameDev (densMeas (f t)) (F N n t) z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0))
    (hv : Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, ∑ n ∈ S N,
      ‖sameDev (densMeas (f t)) (G N n t) z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0)) :
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, ∑ n ∈ S N,
      ‖sameDev (densMeas (f t)) (D N n t) z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0) := by
  have hu' := hu.add hv
  rw [zero_add] at hu'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun N => ?_)
  let A := fun t (Z : Config d N) => ∑ n ∈ S N, ‖sameDev (densMeas (f t)) (F N n t) Z‖ₑ
  let B := fun t (Z : Config d N) => ∑ n ∈ S N, ‖sameDev (densMeas (f t)) (G N n t) Z‖ₑ
  have hA : Measurable (fun p : ℝ × Config d N => A (projIcc 0 (T:ℝ) T.2 p.1) p.2) :=
    Finset.measurable_sum _ fun n hn => (sameDev_slab N hf₀ hsol (hF N n hn)).enorm
  refine le_trans ?_ (add_time_cost hsol hf₀ hA B).le
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (Filter.eventually_all_finset (S N)).2 (h N)] with t ht he
  have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hdev (n) (hn : n ∈ S N) :=
    (sub_ae N (densMeas (f t)) (he n hn).1 (he n hn).2.1 (he n hn).2.2).2
  apply lintegral_mono_ae
  filter_upwards [(Filter.eventually_all_finset (S N)).2 hdev] with Z hZ
  unfold A B
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n hn => by rw [hZ n hn]; exact enorm_sub_le

/- Set the scalar to zero on the exceptional time slices. This gives a
pointwise clipping bound without changing the derivative identity a.e. -/
theorem scalar_envelope {c₁ : ℝ} (c₂ : ℝ) {i N₀ : ℕ}
    {A : ℕ → ℝ} (hA : Summable A) (hA0 : ∀ n, 0 ≤ A n)
    (hD : ∀ N, ∀ n ∈ kept i N₀ N c₁, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      |scalar N (densMeas (f t)) (D N n t)| ≤ A n) :
    ∃ m ≥ (0:ℝ), ∃ u : ℕ → ℕ → ℝ → ℝ,
      (∀ N, ∀ n ∈ kept i N₀ N c₁, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
        u N n t = scalar N (densMeas (f t)) (D N n t)) ∧
      (∀ N, ∀ n ∉ kept i N₀ N c₁, u N n = 0) ∧
      (∀ N n t, |u N n t| ≤ m) ∧
      (∀ N t, |∑ n ∈ kept i N₀ N c₂, u N n t| ≤ m) := by
  let v := fun (N n : ℕ) t => scalar N (densMeas (f t)) (D N n t)
  let u := fun (N n : ℕ) t =>
    if n ∈ kept i N₀ N c₁ ∧ |v N n t| ≤ A n then v N n t else 0
  have hu (N n t) : |u N n t| ≤ A n := by
    unfold u
    split
    · exact (by assumption : n ∈ kept i N₀ N c₁ ∧ |v N n t| ≤ A n).2
    · rw [abs_zero]; exact hA0 n
  refine ⟨∑' n, A n,tsum_nonneg hA0,u,?_,?_,?_,?_⟩
  · intro N n hn
    filter_upwards [hD N n hn] with t ht
    exact ite_eq_left ⟨hn,ht⟩
  · intro N n hn
    funext t
    simp [u,hn]
  · intro N n t
    exact (hu N n t).trans (hA.le_tsum n (fun j _ => hA0 j))
  · intro N t
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun n _ => hu N n t)).trans (hA.sum_le_tsum _ fun n _ => hA0 n))

#print axioms combine
#print axioms scalar_envelope
end KineticRiesz.Pro.MainC.Equal
