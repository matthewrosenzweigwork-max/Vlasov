module

public import KineticRiesz.Impl.LaneE.X5cTVAbove
public import KineticRiesz.Impl.LaneE.X5cInvMod
public import KineticRiesz.Impl.LaneE.X5cRoughInv

/-!
# th:main approximation chain, X5c.3 below Coulomb: the TV part of eq:applimit

Source l.9386-9393 and l.9353-9365, for `s ≤ d - 2`. The rough flow `Φ` of `f₀` need not have a
Lipschitz field. Route (PRD proposal PRD-E-roughinv): the approximant flows `Φ^j` (Lipschitz fields,
uniform density bound `R`) play the role of the regularized flows of l.9386-9393:
their inverses have a common modulus (`inv_mod`, backward Osgood with `gapConst d s R 1`), so
`Φ_t` has a continuous inverse `Ψ_t` with `Ψ^j_t → Ψ_t` uniformly (`inv_limit`), and `Φ_t` is
measure preserving (`mp_of_unif_limit`). Then the TV estimate is that of the case above Coulomb.

* `exists_inv_family_lip`: inverse family of a solution with a Lipschitz and bounded field.
* `tv_of_inv`: the TV conclusion from measure-preserving inverse families converging uniformly.
* `x5c_tv_below`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.Impl.LaneE.X5d

variable {d : ℕ}

/-- Inverse family of a characteristic solution with a Lipschitz, bounded field. -/
theorem exists_inv_family_lip {s : ℝ} {f : Phase d → ℝ} {T : ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : IsRieszCharSol s f T Φ)
    (hL : ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzWith L (rieszField s ((pushDensity f Φ t).map Prod.fst)))
    {B : ℝ≥0} (hB : ∀ u ∈ Icc (0 : ℝ) T, ∀ y,
      ‖rieszField s ((pushDensity f Φ u).map Prod.fst) y‖ ≤ B) :
    ∃ Ψ : ℝ → Phase d → Phase d, ∀ t ∈ Icc (0 : ℝ) T,
      Function.LeftInverse (Ψ t) (Φ t) ∧ Function.RightInverse (Ψ t) (Φ t) ∧
      MeasurePreserving (Ψ t) volume volume ∧ MeasurePreserving (Φ t) volume volume ∧
      ∀ g : Phase d → ℝ, Measurable g →
        pushDensity g Φ t = volume.withDensity fun z => ENNReal.ofReal (g (Ψ t z)) := by
  classical
  obtain ⟨L, hL⟩ := hL
  have hmeas := fun x => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h x
  have hinv := KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hL hB hmeas
    h.field_integrable h.flow_eq
  have hsel : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      (fun u => if hu : u ∈ Icc (0 : ℝ) T then Classical.choose (hinv u hu) else id) t =
        Classical.choose (hinv t ht) := fun t ht => by
    simp only [ht, ↓reduceDIte]
  refine ⟨fun u => if hu : u ∈ Icc (0 : ℝ) T then Classical.choose (hinv u hu) else id,
    fun t ht => ?_⟩
  rw [hsel t ht]
  obtain ⟨hl, hr, -⟩ := Classical.choose_spec (hinv t ht)
  obtain ⟨-, hmpΦ, -, -, hmp⟩ :=
    LaneA.flow_inv_props hL hB hmeas h.field_integrable h.flow_eq ht hr
  exact ⟨hl, hr, hmp, hmpΦ, fun g hg =>
    LaneA.pushDensity_eq_withDensity_inv hL hB hmeas h.field_integrable h.flow_eq ht hr hg⟩

/-- The TV estimate from measure-preserving inverse families converging uniformly. -/
theorem tv_of_inv {T : ℝ} {f₀ : Phase d → ℝ} (hf₀ : IsProbDensity f₀)
    {Φ : ℝ → Phase d → Phase d} {μ : ℕ → Phase d → ℝ} {Φj : ℕ → ℝ → Phase d → Phase d}
    {P : ℕ → Prop} (hP : ∀ᶠ j in atTop, P j) (hPμ : ∀ j, P j → IsProbDensity (μ j))
    {Ψ : ℝ → Phase d → Phase d} {Ψj : ℕ → ℝ → Phase d → Phase d}
    (hΨ : ∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (Ψ t) volume volume ∧
      ∀ g : Phase d → ℝ, Measurable g →
        pushDensity g Φ t = volume.withDensity fun z => ENNReal.ofReal (g (Ψ t z)))
    (hΨj : ∀ j, P j → ∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (Ψj j t) volume volume ∧
      ∀ g : Phase d → ℝ, Measurable g →
        pushDensity g (Φj j) t = volume.withDensity fun z => ENNReal.ofReal (g (Ψj j t z)))
    (hconvΨ : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖Ψj j t z - Ψ t z‖ ≤ e)
    (hbd : ∀ r : ℝ, ∃ r' : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      (‖Ψ t z‖ ≤ r → ‖z‖ ≤ r') ∧ ∀ j, P j → ‖Ψj j t z‖ ≤ r → ‖z‖ ≤ r')
    (hL1 : Tendsto (fun j => ∫ z, |f₀ z - μ j z|) atTop (𝓝 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T,
      etvDist (pushDensity (μ j) (Φj j) t) (pushDensity f₀ Φ t) ≤ ε := by
  classical
  obtain ⟨Ψ', e1, e2⟩ : ∃ Ψ' : ℕ → ℝ → Phase d → Phase d,
      (∀ j, P j → Ψ' j = Ψj j) ∧ (∀ j, ¬ P j → Ψ' j = Ψ) :=
    ⟨fun j => if P j then Ψj j else Ψ, fun j hj => by simp only [hj, ↓reduceIte],
      fun j hj => by simp only [hj, ↓reduceIte]⟩
  have hmpj : ∀ j, ∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (Ψ' j t) volume volume := by
    intro j t ht
    by_cases hj : P j
    · rw [e1 j hj]; exact (hΨj j hj t ht).1
    · rw [e2 j hj]; exact (hΨ t ht).1
  have hconv' : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖Ψ' j t z - Ψ t z‖ ≤ e := fun e he => by
    filter_upwards [hP, hconvΨ e he] with j hj h
    rw [e1 j hj]; exact h
  have hbd' : ∀ r : ℝ, ∃ r' : ℝ, ∀ j, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      (‖Ψ' j t z‖ ≤ r → ‖z‖ ≤ r') ∧ (‖Ψ t z‖ ≤ r → ‖z‖ ≤ r') := by
    intro r
    obtain ⟨r', hr'⟩ := hbd r
    refine ⟨r', fun j t ht z => ⟨fun hw => ?_, (hr' t ht z).1⟩⟩
    by_cases hj : P j
    · rw [e1 j hj] at hw; exact (hr' t ht z).2 j hj hw
    · rw [e2 j hj] at hw; exact (hr' t ht z).1 hw
  obtain ⟨f', hf'm, hf'p, hf'ae⟩ := exists_measurable_probDensity hf₀
  have hcomp := l1_comp_unif hf'p.2.1 hmpj (fun t ht => (hΨ t ht).1) hconv' hbd'
  intro ε hε
  obtain ⟨e, he, hle⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, ENNReal.ofReal_toReal_le⟩
  filter_upwards [hP, hcomp (e / 2) (half_pos he),
    hL1.eventually (eventually_le_nhds (half_pos he))] with j hj h1 h2 t
  rw [e1 j hj] at h1
  obtain ⟨μ', hμ'm, hμ'p, hμ'ae⟩ := exists_measurable_probDensity (hPμ j hj)
  obtain ⟨hmpj', hpushj⟩ := hΨj j hj t t.2
  obtain ⟨hmp', hpush⟩ := hΨ t t.2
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

/-- X5c.3 below Coulomb: the TV part of eq:applimit, in the form of `pr_continuum`'s last clause.
The approximant fields are Lipschitz (each `j`, as in `x5c_boot`'s H1) with a uniform density bound
(`x5c_boot`'s `R₀`). -/
theorem x5c_tv_below (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) {T : ℝ}
    {f₀ : Phase d → ℝ} (hf₀ : IsProbDensity f₀)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ T Φ)
    {μ : ℕ → Phase d → ℝ} {Φj : ℕ → ℝ → Phase d → Phase d}
    (hμ : ∀ᶠ j in atTop, IsProbDensity (μ j) ∧ IsRieszCharSol s (μ j) T (Φj j) ∧
      ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
        LipschitzWith L (rieszField s ((pushDensity (μ j) (Φj j) t).map Prod.fst)))
    (hR : ∃ R : ℝ≥0, ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      (pushDensity (μ j) (Φj j) t).map Prod.fst ≤ (R : ℝ≥0∞) • volume)
    (hL1 : Tendsto (fun j => ∫ z, |f₀ z - μ j z|) atTop (𝓝 0))
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φj j t z‖ ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T,
      etvDist (pushDensity (μ j) (Φj j) t) (pushDensity f₀ Φ t) ≤ ε := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < (d : ℝ) := by linarith
  obtain ⟨R, hRj⟩ := hR
  have hC0 : 0 ≤ LaneA.gapConst d s R 1 := LaneA.gapConst_nonneg hs0 hs1 R 1
  -- the good indices
  let good : ℕ → Prop := fun j => IsProbDensity (μ j) ∧ IsRieszCharSol s (μ j) T (Φj j) ∧
    (∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzWith L (rieszField s ((pushDensity (μ j) (Φj j) t).map Prod.fst))) ∧
    (∀ t ∈ Icc (0 : ℝ) T, (pushDensity (μ j) (Φj j) t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φj j t z‖ ≤ 1
  have hgood : ∀ᶠ j in atTop, good j :=
    (hμ.and (hRj.and (hconv 1 one_pos))).mono fun j hj =>
      ⟨hj.1.1, hj.1.2.1, hj.1.2.2, hj.2.1, hj.2.2⟩
  have hBj : ∀ j, good j → ∀ u ∈ Icc (0 : ℝ) T, ∀ y,
      ‖rieszField s ((pushDensity (μ j) (Φj j) u).map Prod.fst) y‖ ≤
        (⟨superB d s R 1, superB_nonneg hs1 R 1⟩ : ℝ≥0) := fun j hj =>
    field_bound_sol hd1 hs0 hs1 hj.2.1 (mass_le_one hj.1) hj.2.2.2.1
  have hfam : ∀ j, good j → ∃ Ψ' : ℝ → Phase d → Phase d, ∀ t ∈ Icc (0 : ℝ) T,
      Function.LeftInverse (Ψ' t) (Φj j t) ∧ Function.RightInverse (Ψ' t) (Φj j t) ∧
      MeasurePreserving (Ψ' t) volume volume ∧ MeasurePreserving (Φj j t) volume volume ∧
      ∀ g : Phase d → ℝ, Measurable g →
        pushDensity g (Φj j) t = volume.withDensity fun z => ENNReal.ofReal (g (Ψ' t z)) :=
    fun j hj => exists_inv_family_lip hj.2.1 hj.2.2.1 (hBj j hj)
  obtain ⟨Ψj, hΨjg⟩ : ∃ Ψj : ℕ → ℝ → Phase d → Phase d, ∀ j, good j → ∀ t ∈ Icc (0 : ℝ) T,
      Function.LeftInverse (Ψj j t) (Φj j t) ∧ Function.RightInverse (Ψj j t) (Φj j t) ∧
      MeasurePreserving (Ψj j t) volume volume ∧ MeasurePreserving (Φj j t) volume volume ∧
      ∀ g : Phase d → ℝ, Measurable g →
        pushDensity g (Φj j) t = volume.withDensity fun z => ENNReal.ofReal (g (Ψj j t z)) := by
    refine ⟨fun j => if hj : good j then Classical.choose (hfam j hj) else fun _ => id,
      fun j hj => ?_⟩
    simp only [hj, ↓reduceDIte]
    exact Classical.choose_spec (hfam j hj)
  -- the common inverse modulus
  have hmodj : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ j, good j → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ z z', ‖z - z'‖ ≤ a → ‖Ψj j t z - Ψj j t z'‖ ≤ ε := by
    intro ε hε
    obtain ⟨a, ha, hinv⟩ := inv_mod (d := d) (T := T) hC0 hε
    refine ⟨a, ha, fun j hj t ht z z' hzz => ?_⟩
    obtain ⟨-, hr, -, -, -⟩ := hΨjg j hj t ht
    have h := hj.2.1
    refine hinv _ (Φj j) _ h.field_integrable h.flow_eq (hBj j hj)
      (field_mod_sol hd hs0 hsd h (mass_le_one hj.1) hj.2.2.2.1) t ht _ _ ?_
    rw [hr z, hr z']; exact hzz
  -- the inverse of the rough flow
  have hrough : ∀ t ∈ Icc (0 : ℝ) T, ∃ ψ : Phase d → Phase d,
      Function.LeftInverse ψ (Φ t) ∧ Function.RightInverse ψ (Φ t) ∧
      MeasurePreserving ψ volume volume ∧ MeasurePreserving (Φ t) volume volume ∧
      Measurable ψ ∧ ∀ ε a : ℝ, 0 < a →
        (∀ j, good j → ∀ z z', ‖z - z'‖ ≤ a → ‖Ψj j t z - Ψj j t z'‖ ≤ ε) → ∀ j, good j →
        (∀ z, ‖Φ t z - Φj j t z‖ ≤ a / 2) → ∀ z, ‖Ψj j t z - ψ z‖ ≤ ε := by
    intro t ht
    have hc := LaneA.rieszCharSol_continuous_slice hΦ ht
    obtain ⟨ψ, hl, hr, hψc, hq⟩ := inv_limit hc hgood (fun j hj => (hΨjg j hj t ht).1)
      (fun j hj => (hΨjg j hj t ht).2.1)
      (fun ε hε => by
        obtain ⟨a, ha, hm⟩ := hmodj ε hε
        exact ⟨a, ha, fun j hj => hm j hj t ht⟩)
      (fun e he => (hconv e he).mono fun j hj => hj t ht)
    have hmp := mp_of_unif_limit hc hψc hl hr
      (fun e he => by
        obtain ⟨j, hj1, hj2⟩ := (hgood.and (hconv e he)).exists
        exact ⟨Φj j t, (hΨjg j hj1 t ht).2.2.2.1, fun z => hj2 t ht z⟩)
      (fun e he => by
        obtain ⟨a, ha, hm⟩ := hmodj e he
        obtain ⟨j, hj1, hj2⟩ := (hgood.and (hconv (a / 2) (half_pos ha))).exists
        refine ⟨Ψj j t, (hΨjg j hj1 t ht).2.2.1, fun z => ?_⟩
        rw [norm_sub_rev]
        exact hq e a ha (fun j hj => hm j hj t ht) j hj1 (fun z => hj2 t ht z) z)
    exact ⟨ψ, hl, hr, hmp.2, hmp.1, hψc.measurable, hq⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → Phase d → Phase d, ∀ t ∈ Icc (0 : ℝ) T,
      Function.LeftInverse (Ψ t) (Φ t) ∧ Function.RightInverse (Ψ t) (Φ t) ∧
      MeasurePreserving (Ψ t) volume volume ∧ MeasurePreserving (Φ t) volume volume ∧
      Measurable (Ψ t) ∧ ∀ ε a : ℝ, 0 < a →
        (∀ j, good j → ∀ z z', ‖z - z'‖ ≤ a → ‖Ψj j t z - Ψj j t z'‖ ≤ ε) → ∀ j, good j →
        (∀ z, ‖Φ t z - Φj j t z‖ ≤ a / 2) → ∀ z, ‖Ψj j t z - Ψ t z‖ ≤ ε := by
    refine ⟨fun t => if ht : t ∈ Icc (0 : ℝ) T then Classical.choose (hrough t ht) else id,
      fun t ht => ?_⟩
    simp only [ht, ↓reduceDIte]
    exact Classical.choose_spec (hrough t ht)
  -- the rough field bound
  obtain ⟨RΦ, hRΦ⟩ := hΦ.density_bound
  have hBΦ := field_bound_sol hd1 hs0 hs1 hΦ (mass_le_one hf₀) hRΦ
  set BΦ : ℝ≥0 := ⟨superB d s RΦ 1, superB_nonneg hs1 RΦ 1⟩ with hBΦdef
  refine tv_of_inv hf₀ hgood (fun j hj => hj.1) (Ψ := Ψ) (Ψj := Ψj)
    (fun t ht => ⟨(hΨ t ht).2.2.1, fun g hg => ?_⟩)
    (fun j hj t ht => ⟨(hΨjg j hj t ht).2.2.1, (hΨjg j hj t ht).2.2.2.2⟩) ?_ ?_ hL1
  · exact map_withDensity_eq_inv (hΨ t ht).2.2.2.1 (hΨ t ht).1 (hΨ t ht).2.2.2.2.1 hg
  · intro e he
    obtain ⟨a, ha, hm⟩ := hmodj e he
    filter_upwards [hgood, hconv (a / 2) (half_pos ha)] with j hj hc t ht z
    exact (hΨ t ht).2.2.2.2.2 e a ha (fun j hj => hm j hj t ht) j hj (fun z => hc t ht z) z
  · intro r
    refine ⟨r + (r + BΦ * T + BΦ) * T + 1, fun t ht z => ⟨fun hw => ?_, fun j hj hw => ?_⟩⟩
    · have h1 := norm_flow_le hΦ.field_integrable hΦ.flow_eq hBΦ hw ht
      rw [(hΨ t ht).2.1 z] at h1
      linarith
    · obtain ⟨-, hr, -, -, -⟩ := hΨjg j hj t ht
      set w := Ψj j t z
      have h1 := norm_flow_le hΦ.field_integrable hΦ.flow_eq hBΦ hw ht
      have h2 := hj.2.2.2.2 t ht w
      have e2 : z = Φ t w - (Φ t w - Φj j t w) := by rw [sub_sub_cancel, hr z]
      rw [e2]
      linarith [norm_sub_le (Φ t w) (Φ t w - Φj j t w)]

end KineticRiesz.Impl.LaneE.X5c
