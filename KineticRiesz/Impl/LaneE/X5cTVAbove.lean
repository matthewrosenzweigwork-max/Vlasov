module

public import KineticRiesz.Impl.LaneE.X5cTV
public import KineticRiesz.Impl.LaneE.X5cTimeLip
public import KineticRiesz.Impl.LaneE.X5cApriori

/-!
# th:main approximation chain, X5c.3 above Coulomb: the TV part of eq:applimit

Source l.9353-9365 (`‖F_t^i - f_t‖₁ ≤ ‖F_0^i - f_0‖₁ + ‖f_0 ∘ Ψ_t^i - f_0 ∘ Ψ_t‖₁`), for `d - 2 < s`, where
both the rough flow and the approximant flows have Lipschitz fields (`IsRieszCharSol.lip_force`).

* `exists_measurable_probDensity`: a measurable representative of a probability density.
* `exists_inv_family`: a time family of inverses `Ψ_t` of the flow (Lipschitz uniformly in `t`,
  measure preserving), with `pushDensity g Φ t = (g ∘ Ψ_t) dz`, and the flow maps bounded sets to bounded sets.
* `x5c_tv_above`: if `μ_j → f₀` in `L¹` and `Φ^j → Φ` uniformly on `[0,T] × Phase d`, then
  `sup_t etvDist (μ_j by Φ^j, f₀ by Φ) → 0`, in the form of `pr_continuum`'s last clause.
  The inverses converge because `Ψ_t` is Lipschitz: `|Ψ^j_t z - Ψ_t z| ≤ Lip(Ψ_t) |Φ_t y - Φ^j_t y|`,
  `y = Ψ^j_t z`; no uniform-in-`j` Lipschitz bound of the approximant fields is used.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.Impl.LaneE.X5d

variable {d : ℕ}

/-- A probability density has a measurable representative which is a probability density. -/
theorem exists_measurable_probDensity {f : Phase d → ℝ} (hf : IsProbDensity f) :
    ∃ f' : Phase d → ℝ, Measurable f' ∧ IsProbDensity f' ∧ f =ᵐ[volume] f' := by
  obtain ⟨h0, hi, h1⟩ := hf
  have hm := hi.aemeasurable
  have hae : f =ᵐ[volume] fun z => max (hm.mk f z) 0 := by
    filter_upwards [hm.ae_eq_mk] with z hz
    rw [← hz]
    exact (max_eq_left (h0 z)).symm
  refine ⟨fun z => max (hm.mk f z) 0, hm.measurable_mk.max measurable_const,
    ⟨fun z => le_max_right _ _, hi.congr hae, ?_⟩, hae⟩
  rw [← integral_congr_ae hae]
  exact h1

/-- Composition with a measure-preserving map keeps a probability density. -/
theorem isProbDensity_comp_mp {f : Phase d → ℝ} (hf : IsProbDensity f) {Ψ : Phase d → Phase d}
    (hm : MeasurePreserving Ψ volume volume) : IsProbDensity fun z => f (Ψ z) := by
  obtain ⟨h0, hi, h1⟩ := hf
  exact ⟨fun z => h0 _, hm.integrable_comp_of_integrable hi, by
    rw [integral_comp_mp hm hi]; exact h1⟩

/-- Inverse family of a characteristic flow above Coulomb. -/
theorem exists_inv_family (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s + 1 < d)
    (hs : (d : ℝ) - 2 < s) {f : Phase d → ℝ} (hf : IsProbDensity f) {T : ℝ}
    {Φ : ℝ → Phase d → Phase d} (h : IsRieszCharSol s f T Φ) :
    ∃ Ψ : ℝ → Phase d → Phase d,
      (∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith K (Ψ t)) ∧
      (∃ B : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Phase d, ∀ ρ : ℝ, ‖y‖ ≤ ρ →
        ‖Φ t y‖ ≤ ρ + (ρ + B * T + B) * T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, Function.LeftInverse (Ψ t) (Φ t) ∧
        Function.RightInverse (Ψ t) (Φ t) ∧ MeasurePreserving (Ψ t) volume volume ∧
        ∀ g : Phase d → ℝ, Measurable g →
          pushDensity g Φ t = volume.withDensity fun z => ENNReal.ofReal (g (Ψ t z)) := by
  classical
  obtain ⟨L, hL⟩ := h.lip_force hs
  obtain ⟨R, hR⟩ := h.density_bound
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, ∀ u ∈ Icc (0 : ℝ) T, ∀ y,
      ‖rieszField s ((pushDensity f Φ u).map Prod.fst) y‖ ≤ B :=
    ⟨_, field_bound_sol hd hs0 hs1 h (mass_le_one hf) hR⟩
  have hmeas := fun x => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h x
  have hinv := KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hL hB hmeas
    h.field_integrable h.flow_eq
  have hsel : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      (fun u => if hu : u ∈ Icc (0 : ℝ) T then Classical.choose (hinv u hu) else id) t =
        Classical.choose (hinv t ht) := fun t ht => by
    simp only [ht, ↓reduceDIte]
  refine ⟨fun u => if hu : u ∈ Icc (0 : ℝ) T then Classical.choose (hinv u hu) else id,
    ⟨⟨Real.exp ((max 1 L : ℝ≥0) * T), (Real.exp_pos _).le⟩, fun t ht => ?_⟩,
    ⟨B, fun t ht y ρ hy => ?_⟩, fun t ht => ?_⟩
  · rw [hsel t ht]
    exact (Classical.choose_spec (hinv t ht)).2.2
  · exact norm_flow_le h.field_integrable h.flow_eq hB hy ht
  · rw [hsel t ht]
    obtain ⟨hl, hr, -⟩ := Classical.choose_spec (hinv t ht)
    obtain ⟨-, -, -, -, hmp⟩ :=
      LaneA.flow_inv_props hL hB hmeas h.field_integrable h.flow_eq ht hr
    exact ⟨hl, hr, hmp, fun g hg =>
      LaneA.pushDensity_eq_withDensity_inv hL hB hmeas h.field_integrable h.flow_eq ht hr hg⟩

/-- X5c.3 above Coulomb: the TV part of eq:applimit, in the form of `pr_continuum`'s last clause. -/
theorem x5c_tv_above (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hs2 : (d : ℝ) - 2 < s) {T : ℝ} {f₀ : Phase d → ℝ} (hf₀ : IsProbDensity f₀)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ T Φ)
    {μ : ℕ → Phase d → ℝ} {Φj : ℕ → ℝ → Phase d → Phase d}
    (hμ : ∀ᶠ j in atTop, IsProbDensity (μ j) ∧ IsRieszCharSol s (μ j) T (Φj j))
    (hL1 : Tendsto (fun j => ∫ z, |f₀ z - μ j z|) atTop (𝓝 0))
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φj j t z‖ ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T,
      etvDist (pushDensity (μ j) (Φj j) t) (pushDensity f₀ Φ t) ≤ ε := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < (d : ℝ) := by linarith
  obtain ⟨Ψ, ⟨K, hK⟩, ⟨B, hBd⟩, hΨ⟩ := exists_inv_family hd1 hs0 hs1 hs2 hf₀ hΦ
  -- the good indices
  let good : ℕ → Prop := fun j => IsProbDensity (μ j) ∧ IsRieszCharSol s (μ j) T (Φj j) ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φj j t z‖ ≤ 1
  have hgood : ∀ᶠ j in atTop, good j :=
    (hμ.and (hconv 1 one_pos)).mono fun j hj => ⟨hj.1.1, hj.1.2, hj.2⟩
  have hfam : ∀ j, good j → ∃ Ψ' : ℝ → Phase d → Phase d, ∀ t ∈ Icc (0 : ℝ) T,
      Function.LeftInverse (Ψ' t) (Φj j t) ∧ Function.RightInverse (Ψ' t) (Φj j t) ∧
      MeasurePreserving (Ψ' t) volume volume ∧ ∀ g : Phase d → ℝ, Measurable g →
        pushDensity g (Φj j) t = volume.withDensity fun z => ENNReal.ofReal (g (Ψ' t z)) :=
    fun j hj => by
      obtain ⟨Ψ', -, -, h⟩ := exists_inv_family hd1 hs0 hs1 hs2 hj.1 hj.2.1
      exact ⟨Ψ', h⟩
  obtain ⟨Ψj, hΨjg, hΨjb⟩ : ∃ Ψj : ℕ → ℝ → Phase d → Phase d,
      (∀ j, good j → ∀ t ∈ Icc (0 : ℝ) T,
        Function.LeftInverse (Ψj j t) (Φj j t) ∧ Function.RightInverse (Ψj j t) (Φj j t) ∧
        MeasurePreserving (Ψj j t) volume volume ∧ ∀ g : Phase d → ℝ, Measurable g →
          pushDensity g (Φj j) t = volume.withDensity fun z => ENNReal.ofReal (g (Ψj j t z))) ∧
      (∀ j, ¬ good j → Ψj j = Ψ) := by
    refine ⟨fun j => if hj : good j then Classical.choose (hfam j hj) else Ψ, fun j hj => ?_,
      fun j hj => ?_⟩
    · simp only [hj, ↓reduceDIte]
      exact Classical.choose_spec (hfam j hj)
    · simp only [hj, ↓reduceDIte]
  -- hypotheses of `l1_comp_unif`
  have hmpj : ∀ j, ∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (Ψj j t) volume volume := by
    intro j t ht
    by_cases hj : good j
    · exact (hΨjg j hj t ht).2.2.1
    · rw [hΨjb j hj]; exact (hΨ t ht).2.2.1
  have hmp : ∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (Ψ t) volume volume :=
    fun t ht => (hΨ t ht).2.2.1
  have hconvΨ : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖Ψj j t z - Ψ t z‖ ≤ e := by
    intro e he
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    filter_upwards [hgood, hconv (e / (K + 1)) (div_pos he hK1)] with j hj hc t ht z
    obtain ⟨-, hr, -, -⟩ := hΨjg j hj t ht
    obtain ⟨hl, -, -, -⟩ := hΨ t ht
    set y := Ψj j t z with hy
    have hz : Φj j t y = z := hr z
    have e1 : Ψj j t z - Ψ t z = Ψ t (Φ t y) - Ψ t (Φj j t y) := by rw [hl y, hz]
    rw [e1, ← dist_eq_norm]
    calc dist (Ψ t (Φ t y)) (Ψ t (Φj j t y)) ≤ K * dist (Φ t y) (Φj j t y) :=
          (hK t ht).dist_le_mul _ _
      _ ≤ K * (e / (K + 1)) := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left (hc t ht y) K.2
      _ ≤ e := by
          rw [mul_div_assoc', div_le_iff₀ hK1]
          nlinarith
  have hbd : ∀ r : ℝ, ∃ r' : ℝ, ∀ j, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      (‖Ψj j t z‖ ≤ r → ‖z‖ ≤ r') ∧ (‖Ψ t z‖ ≤ r → ‖z‖ ≤ r') := by
    intro r
    refine ⟨r + (r + B * T + B) * T + 1, fun j t ht z => ?_⟩
    have hrough : ‖Ψ t z‖ ≤ r → ‖z‖ ≤ r + (r + B * T + B) * T + 1 := fun hw => by
      have := hBd t ht (Ψ t z) r hw
      rw [(hΨ t ht).2.1 z] at this
      linarith
    refine ⟨fun hw => ?_, hrough⟩
    by_cases hj : good j
    · obtain ⟨-, hr, -, -⟩ := hΨjg j hj t ht
      set w := Ψj j t z
      have h1 := hBd t ht w r hw
      have h2 := hj.2.2 t ht w
      have e2 : z = Φ t w - (Φ t w - Φj j t w) := by rw [sub_sub_cancel, hr z]
      rw [e2]
      linarith [norm_sub_le (Φ t w) (Φ t w - Φj j t w)]
    · rw [hΨjb j hj] at hw
      exact hrough hw
  -- the measurable representative of `f₀`
  obtain ⟨f', hf'm, hf'p, hf'ae⟩ := exists_measurable_probDensity hf₀
  have hcomp := l1_comp_unif hf'p.2.1 hmpj hmp hconvΨ hbd
  intro ε hε
  obtain ⟨e, he, hle⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, ENNReal.ofReal_toReal_le⟩
  filter_upwards [hgood, hcomp (e / 2) (half_pos he),
    hL1.eventually (eventually_le_nhds (half_pos he))] with j hj h1 h2 t
  obtain ⟨μ', hμ'm, hμ'p, hμ'ae⟩ := exists_measurable_probDensity hj.1
  obtain ⟨-, -, hmpj', hpushj⟩ := hΨjg j hj t t.2
  obtain ⟨-, -, hmp', hpush⟩ := hΨ t t.2
  rw [pushDensity_congr_ae hμ'ae, pushDensity_congr_ae hf'ae, hpushj μ' hμ'm, hpush f' hf'm]
  refine (etvDist_le_L1 (isProbDensity_comp_mp hμ'p hmpj') (isProbDensity_comp_mp hf'p hmp')).trans
    (le_trans (ENNReal.ofReal_le_ofReal ?_) hle)
  have hA : Integrable fun z => |f' (Ψj j t z) - f' (Ψ t z)| :=
    ((hmpj'.integrable_comp_of_integrable hf'p.2.1).sub
      (hmp'.integrable_comp_of_integrable hf'p.2.1)).abs
  have hBi : Integrable fun y => |f' y - μ' y| := (hf'p.2.1.sub hμ'p.2.1).abs
  have hB' : Integrable fun z => |f' (Ψj j t z) - μ' (Ψj j t z)| :=
    hmpj'.integrable_comp_of_integrable hBi
  have hpt : ∀ z, |f' (Ψ t z) - μ' (Ψj j t z)| ≤
      |f' (Ψj j t z) - f' (Ψ t z)| + |f' (Ψj j t z) - μ' (Ψj j t z)| := fun z => by
    have e3 : f' (Ψ t z) - μ' (Ψj j t z) =
        -(f' (Ψj j t z) - f' (Ψ t z)) + (f' (Ψj j t z) - μ' (Ψj j t z)) := by ring
    rw [e3]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  have e4 : ∫ z, |f' (Ψj j t z) - μ' (Ψj j t z)| = ∫ z, |f₀ z - μ j z| := by
    rw [integral_comp_mp hmpj' hBi]
    refine integral_congr_ae ?_
    filter_upwards [hf'ae, hμ'ae] with z h3 h4
    rw [h3, h4]
  calc ∫ z, |f' (Ψ t z) - μ' (Ψj j t z)|
      ≤ ∫ z, (|f' (Ψj j t z) - f' (Ψ t z)| + |f' (Ψj j t z) - μ' (Ψj j t z)|) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hA.add hB')
          (Eventually.of_forall hpt)
    _ = (∫ z, |f' (Ψj j t z) - f' (Ψ t z)|) + ∫ z, |f' (Ψj j t z) - μ' (Ψj j t z)| :=
        integral_add hA hB'
    _ ≤ e := by rw [e4]; linarith [h1 t t.2, show ∫ z, |f₀ z - μ j z| ≤ e / 2 from h2]

end KineticRiesz.Impl.LaneE.X5c
