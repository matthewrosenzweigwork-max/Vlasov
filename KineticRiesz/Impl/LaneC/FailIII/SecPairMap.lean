module

public import KineticRiesz.Impl.LaneC.FailIII.SectionPerturb
public import KineticRiesz.Impl.LaneC.FailIII.SecBound

/-!
# th:failure (iii), node Fiii5 (part 5c (α)): the unscaled section push-forward bound for pairs

Source l.6337-6346: "In variables `(C/h, P)` it is a translation followed, up to an error of Lipschitz
constant `o(1)`, by the shear ... Thus we can change variables on the section. Rescaling the centers
cancels from the Jacobian."

* `scaleC h hh`: the linear equivalence `(c, p) ↦ (h • c, p)` on `Fin k → Pos d × Pos d`;
* `map_restrict_unscaled_le` (generic): Fiii3 (`map_restrict_shear_le`) conjugated by `scaleC`
  (`map_restrict_conj_le`), together with the AEMeasurability of the conjugated map (PRD-63 C1: the
  push-forward bound is not vacuous);
* `section_pair_map_le` (pairs, `2 ≤ d`): for every `m > 1` and every number `q` of selected groups,
  eventually in `n`, on every measurable subset `A` of an allowed section (scaled variables), the
  unscaled endpoint map `y ↦ scaleC h (secMap (scaleC h ⁻¹ y))` pushes Lebesgue measure on
  `scaleC h '' A` below `m` times Lebesgue measure; uniformly in the internal orbits from `K`, the
  time `t ∈ [-h, h]`, the selected groups `e`, members `a`, and the frozen `(C₀, P₀)`; the map is
  AEMeasurable there (PRD-63 C1). Quantifier order: `m`, then (inside) `η₀(m)`, then `N₁` (PRD-63 C3).

Inputs: Fiii2 `section_pair`, `tendsto_stepH_sq_mul_lipL` (SectionPerturb), Fiii3
`map_restrict_shear_le` (ShearVol), `map_restrict_conj_le` (SecBound). Author C, reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal

variable {d k : ℕ}

/-- The centre rescaling `(c, p) ↦ (h • c, p)` (scaled to unscaled variables). -/
@[expose] def scaleC (h : ℝ) (hh : h ≠ 0) :
    (Fin k → Pos d × Pos d) ≃L[ℝ] (Fin k → Pos d × Pos d) where
  toFun z := fun i => (h • (z i).1, (z i).2)
  invFun z := fun i => (h⁻¹ • (z i).1, (z i).2)
  map_add' z z' := by
    funext i
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
  map_smul' c z := by
    funext i
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk]
    rw [smul_comm]
  left_inv z := by
    funext i
    simp only [smul_smul, inv_mul_cancel₀ hh, one_smul]
  right_inv z := by
    funext i
    simp only [smul_smul, mul_inv_cancel₀ hh, one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem scaleC_apply (h : ℝ) (hh : h ≠ 0) (z : Fin k → Pos d × Pos d) (i : Fin k) :
    scaleC h hh z i = (h • (z i).1, (z i).2) := rfl

theorem scaleC_symm_apply (h : ℝ) (hh : h ≠ 0) (z : Fin k → Pos d × Pos d) (i : Fin k) :
    (scaleC h hh).symm z i = (h⁻¹ • (z i).1, (z i).2) := rfl

/-- Fiii3 in unscaled variables: the shear change of variables conjugated by `scaleC h`. -/
theorem map_restrict_unscaled_le {m : ℝ≥0} (hm : 1 < m) :
    ∃ η₀ : ℝ≥0, 0 < η₀ ∧ ∀ (h : ℝ) (hh : h ≠ 0) (σ : Fin k → ℝ), (∀ i, |σ i| ≤ 1) →
      ∀ (T : Fin k → Pos d × Pos d) (A : Set (Fin k → Pos d × Pos d))
        (F R : (Fin k → Pos d × Pos d) → Fin k → Pos d × Pos d) (η : ℝ≥0), η ≤ η₀ →
        MeasurableSet A → LipschitzOnWith η R A → (∀ z ∈ A, F z = T + shearK σ z + R z) →
        AEMeasurable (fun y => scaleC h hh (F ((scaleC h hh).symm y)))
            ((volume : Measure (Fin k → Pos d × Pos d)).restrict (scaleC h hh '' A)) ∧
        ((volume : Measure (Fin k → Pos d × Pos d)).restrict (scaleC h hh '' A)).map
            (fun y => scaleC h hh (F ((scaleC h hh).symm y))) ≤ (m : ℝ≥0∞) • volume := by
  have : (volume : Measure (Pos d × Pos d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : (volume : Measure (Fin k → Pos d × Pos d)).IsAddHaarMeasure := by
    rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
  obtain ⟨η₀, hη₀, hsh⟩ := map_restrict_shear_le (d := d) (k := k) hm
  refine ⟨η₀, hη₀, fun h hh σ hσ T A F R η hη hA hR hF => ?_⟩
  have hmap := hsh σ hσ T A F R η hη hA hR hF
  have hcont : ContinuousOn F A := by
    have hc : ContinuousOn (fun z => T + shearK σ z + R z) A :=
      (continuous_const.add (continuous_shearK σ)).continuousOn.add hR.continuousOn
    exact hc.congr fun z hz => hF z hz
  have hDA : scaleC h hh '' A = (scaleC h hh).symm ⁻¹' A :=
    (scaleC h hh).toEquiv.image_eq_preimage_symm A
  have hmA : MeasurableSet (scaleC h hh '' A) := by
    rw [hDA]; exact (scaleC h hh).symm.continuous.measurable hA
  have hmaps : MapsTo (fun y => (scaleC h hh).symm y) (scaleC h hh '' A) A := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have hcont' : ContinuousOn (fun y => scaleC h hh (F ((scaleC h hh).symm y))) (scaleC h hh '' A) :=
    (scaleC h hh).continuous.comp_continuousOn
      (hcont.comp (scaleC h hh).symm.continuous.continuousOn hmaps)
  exact ⟨hcont'.aemeasurable hmA,
    map_restrict_conj_le _ (scaleC h hh) (hcont.aemeasurable hA) hmap hA⟩

/-- Fiii5 5c (α), pairs: eventually in `n`, the unscaled endpoint map of the selected members pushes
Lebesgue measure on (the unscaled image of) any measurable subset of an allowed section below
`m` times Lebesgue measure, uniformly in the orbits from `K`, `t ∈ [-h, h]`, `e`, `a`, `C₀`, `P₀`. -/
theorem section_pair_map_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k) {m : ℝ≥0} (hm : 1 < m) (q : ℕ) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → ∀ w : Fin n → ℝ → Config d 2,
      (∀ i, ∃ k ∈ K, IsPairOrbit s lam (2 * n) k (w i)) →
      ∀ t ∈ Icc (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)), ∀ e : Fin q → Fin n,
      Function.Injective e → ∀ (a : Fin q → Fin 2) (C₀ P₀ : Fin n → Pos d)
        (A : Set (Fin q → Pos d × Pos d)), MeasurableSet A →
        A ⊆ {z | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n
            (secC e (stepH δ.H (2 * n)) C₀ z) (secP e P₀ z)} →
        ∃ hh : stepH δ.H (2 * n) ≠ 0,
        AEMeasurable (fun y => scaleC _ hh (secMap e a (stepH δ.H (2 * n))
              (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) t
                (grpConfig C P w 0)) C₀ P₀ ((scaleC _ hh).symm y)))
            ((volume : Measure (Fin q → Pos d × Pos d)).restrict (scaleC _ hh '' A)) ∧
        ((volume : Measure (Fin q → Pos d × Pos d)).restrict (scaleC _ hh '' A)).map
            (fun y => scaleC _ hh (secMap e a (stepH δ.H (2 * n))
              (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) t
                (grpConfig C P w 0)) C₀ P₀ ((scaleC _ hh).symm y))) ≤ (m : ℝ≥0∞) • volume := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDH, hDH0⟩ := id hδ
  obtain ⟨Cst, hCst, N₀, hsec⟩ := section_pair hd hs' hδ hlam hK hKdom
  obtain ⟨η₀, hη₀, hun⟩ := map_restrict_unscaled_le (d := d) (k := q) hm
  have hlim := tendsto_stepH_sq_mul_lipL (d := d) hs' hDH hDH0
  have hlim' : Tendsto (fun N : ℕ => Cst * (stepH δ.H N ^ 2 * lipL d s δ.D N)) atTop (𝓝 0) := by
    simpa using hlim.const_mul Cst
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hlim'.eventually (eventually_lt_nhds (show (0 : ℝ) < η₀ from hη₀)))
  refine ⟨max (max N₀ N₂) 1, fun n hn w hw t ht e he a C₀ P₀ A hA hAsub => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hN0 : N₀ ≤ 2 * n := by have := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn); omega
  have hN2 : N₂ ≤ 2 * n := by have := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn); omega
  have hpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    have : 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have hh : 0 < stepH δ.H (2 * n) := Real.rpow_pos_of_pos hpos _
  refine ⟨hh.ne', ?_⟩
  obtain ⟨hL, hF⟩ := hsec n hN0 w hw t ht q e he a C₀ P₀
  have hσ : ∀ i : Fin q, |(fun _ => t / stepH δ.H (2 * n)) i| ≤ 1 := by
    intro i
    rw [abs_div, abs_of_pos hh, div_le_one hh, abs_le]
    exact ht
  have hη : Real.toNNReal (Cst * stepH δ.H (2 * n) ^ 2 * lipL d s δ.D (2 * n)) ≤ η₀ := by
    rw [Real.toNNReal_le_iff_le_coe, mul_assoc]
    exact (hN₂ _ hN2).le
  exact hun _ hh.ne' _ hσ _ A _ _ _ hη hA (hL.mono hAsub) (fun z _ => hF z)

end KineticRiesz.Impl.LaneC.FailIII
