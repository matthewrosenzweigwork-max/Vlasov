module

public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Frozen.Shared.particleEnergy
public import KineticRiesz.Frozen.Shared.IsCFSolution
public import KineticRiesz.Frozen.Shared.NoCollision
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# eq:scale (sec:compare, l.5805-5824): coupling `λ`, time `T` ↔ coupling `1`, time `1`
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG.Scaling

open Set

/-- `D : (x, v) ↦ (a x, b v)` componentwise on configurations (l.5818; the source uses `b = aT`). -/
@[expose] def scaleMap {d N : ℕ} (a b : ℝ) (Z : Config d N) : Config d N :=
  fun i => (a • (Z i).1, b • (Z i).2)

/-- `scaleMap` as a continuous linear map. -/
@[expose] def scaleCLM (d N : ℕ) (a b : ℝ) : Config d N →L[ℝ] Config d N :=
  ContinuousLinearMap.pi fun i =>
    ((a • ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod
      (b • ContinuousLinearMap.snd ℝ (Pos d) (Pos d))).comp (ContinuousLinearMap.proj i)

theorem scaleCLM_apply {d N : ℕ} (a b : ℝ) (Z : Config d N) : scaleCLM d N a b Z = scaleMap a b Z :=
  rfl

/-- The source's choice `a = (λT²)^{-1/(s+2)}` satisfies `λ T² a^{s+2} = 1` (l.5810, "In fact"). -/
theorem scale_rel {s lam T : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam) (hT : 0 < T) :
    lam * T ^ 2 * ((lam * T ^ 2) ^ (-1 / (s + 2))) ^ (s + 2) = 1 := by
  have hpos : 0 < lam * T ^ 2 := by positivity
  rw [← Real.rpow_mul hpos.le, div_mul_cancel₀ _ (by linarith : s + 2 ≠ 0), Real.rpow_neg_one,
    mul_inv_cancel₀ hpos.ne']

theorem scale_pos {s lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    0 < (lam * T ^ 2) ^ (-1 / (s + 2)) := Real.rpow_pos_of_pos (by positivity) _

/-- Homogeneity of `K_s`: `K_s(a y) = a^{-(s+1)} K_s(y)` for `a > 0`. -/
theorem rieszForce_smul {d : ℕ} (s : ℝ) {a : ℝ} (ha : 0 < a) (y : Pos d) :
    rieszForce s (a • y) = a ^ (-(s + 1)) • rieszForce s y := by
  unfold rieszForce
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul, smul_smul]
  congr 1
  rw [Real.mul_rpow ha.le (norm_nonneg y), Real.rpow_neg ha.le,
    show s + 2 = (s + 1) + 1 by ring, Real.rpow_add_one ha.ne']
  have h1 : 0 < a ^ (s + 1) := Real.rpow_pos_of_pos ha _
  by_cases hy : ‖y‖ ^ (s + 1 + 1) = 0
  · simp [hy]
  · field_simp

/-- The time-rescaled field: `F₁(DZ) = T · D(F_λ(Z))` when `λ T² a^{s+2} = 1` (l.5810-5816). -/
theorem odeField_scale {d N : ℕ} {s lam T a : ℝ} (ha : 0 < a)
    (hrel : lam * T ^ 2 * a ^ (s + 2) = 1) (Z : Config d N) :
    odeField s 1 (scaleMap a (a * T) Z) = T • scaleMap a (a * T) (odeField s lam Z) := by
  have hk : a ^ (-(s + 1)) = lam * T ^ 2 * a := by
    have h2 : a ^ (s + 2) = a ^ (s + 1) * a := by
      rw [show s + 2 = (s + 1) + 1 by ring, Real.rpow_add_one ha.ne']
    have h1 : 0 < a ^ (s + 1) := Real.rpow_pos_of_pos ha _
    rw [Real.rpow_neg ha.le]
    field_simp
    rw [h2] at hrel
    linear_combination -hrel
  funext i
  simp only [odeField, pairField, scaleMap, Pi.smul_apply, Prod.smul_mk]
  refine Prod.ext ?_ ?_
  · simp only [smul_smul]; ring_nf
  · simp only [← smul_sub, rieszForce_smul s ha, ← Finset.smul_sum, smul_smul]
    congr 1
    rw [hk]; ring

/-- eq:scale on solutions: if `z` solves eq:ode with coupling `λ` on `[0,T]`, then
`t ↦ D z(Tt)` solves eq:ode with coupling `1` on `[0,1]` (l.5807-5816). -/
theorem isCFSolution_scale {d N : ℕ} {s lam T a : ℝ} (hT : 0 < T) (ha : 0 < a)
    (hrel : lam * T ^ 2 * a ^ (s + 2) = 1) {Z₀ : Config d N} {z : ℝ → Config d N}
    (h : IsCFSolution (odeField s lam) T Z₀ z) :
    IsCFSolution (odeField s 1) 1 (scaleMap a (a * T) Z₀)
      (fun t => scaleMap a (a * T) (z (T * t))) := by
  obtain ⟨h0, hnc, hd⟩ := h
  have hmaps : MapsTo (fun t : ℝ => T * t) (Icc 0 1) (Icc 0 T) := by
    intro t ht
    exact ⟨mul_nonneg hT.le ht.1, by nlinarith [ht.2]⟩
  refine ⟨by simp [h0], ?_, ?_⟩
  · intro t ht i j hij heq
    apply hnc (T * t) (hmaps ht) i j hij
    exact smul_right_injective _ ha.ne' heq
  · intro t ht
    have hz := hd (T * t) (hmaps ht)
    have hlin : HasDerivWithinAt (fun t : ℝ => T * t) T (Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).const_mul T).hasDerivWithinAt
    have hc := (scaleCLM d N a (a * T)).hasFDerivAt.comp_hasDerivWithinAt t (hz.scomp t hlin hmaps)
    show HasDerivWithinAt ((scaleCLM d N a (a * T)) ∘ z ∘ (fun t : ℝ => T * t)) _ _ _
    convert hc using 1
    rw [odeField_scale ha hrel, map_smul, scaleCLM_apply]

/-- `g_s(a y) = λ (aT)² g_s(y) - 1_{s=0} log a` when `λ T² a^{s+2} = 1` (l.5818-5819); for `s = 0`
this needs `y ≠ 0` (the source evaluates the potential only off the diagonal). -/
theorem rieszPotential_smul {d : ℕ} {s lam T a : ℝ} (ha : 0 < a)
    (hrel : lam * T ^ 2 * a ^ (s + 2) = 1) (y : Pos d) (hy : s = 0 → y ≠ 0) :
    rieszPotential s (a • y) = lam * (a * T) ^ 2 * rieszPotential s y -
      (if s = 0 then Real.log a else 0) := by
  unfold rieszPotential
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  split_ifs with hs
  · subst hs
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 (hy rfl)
    rw [Real.log_mul ha.ne' hy'.ne']
    rw [zero_add, Real.rpow_two] at hrel
    linear_combination (Real.log ‖y‖) * hrel
  · rw [Real.mul_rpow ha.le (norm_nonneg _), Real.rpow_neg ha.le]
    rw [Real.rpow_add ha, Real.rpow_two] at hrel
    have h1 : 0 < a ^ s := Real.rpow_pos_of_pos ha _
    have hk : (a ^ s)⁻¹ = lam * T ^ 2 * a ^ 2 := by
      field_simp
      linear_combination -hrel
    rw [hk]
    ring

/-- Number of pairs `i < j`: `2 · #{i < j} = N (N - 1)`. -/
theorem card_pairs_lt (N : ℕ) :
    (((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)).card : ℝ) * 2 =
      N * (N - 1) := by
  classical
  have hswap : ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)).card =
      ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)).card :=
    Finset.card_equiv (Equiv.prodComm _ _) (by intro p; simp)
  have hne : (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2) =
      (Finset.univ : Finset (Fin N)).offDiag := by
    ext p; simp [Finset.mem_offDiag]
  have hunion : (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2) =
      (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2))
      (Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1)) :=
    Finset.disjoint_filter.2 fun p _ h1 h2 => lt_asymm h1 h2
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [← hunion, hne, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← hswap] at hcard
  have hle : N ≤ N * N := Nat.le_mul_self N
  have : ((N * N - N : ℕ) : ℝ) = N * N - N := by push_cast [Nat.cast_sub hle]; ring
  rw [hcard] at this
  push_cast at this
  linarith

/-- eq:scale for the particle energy (l.5819-5821):
`H_N(DZ) = (aT)² H_N^λ(Z) - 1_{s=0} ((N-1)/(2N)) log a`, where
`H_N^λ(Z) = (2N)⁻¹ Σ |v_i|² + λ N⁻² Σ_{i<j} g_s(x_i - x_j)` (coupling `λ`). -/
theorem particleEnergy_scale {d N : ℕ} {s lam T a : ℝ} (ha : 0 < a)
    (hrel : lam * T ^ 2 * a ^ (s + 2) = 1) (Z : Config d N) (hZ : s = 0 → NoCollision Z) :
    particleEnergy s (scaleMap a (a * T) Z) =
      (a * T) ^ 2 * ((2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
        lam * (((N : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
            rieszPotential s ((Z p.1).1 - (Z p.2).1))) -
      (if s = 0 then ((N : ℝ) - 1) / (2 * N) * Real.log a else 0) := by
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      rieszPotential s ((scaleMap a (a * T) Z p.1).1 - (scaleMap a (a * T) Z p.2).1) =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        (lam * (a * T) ^ 2 * rieszPotential s ((Z p.1).1 - (Z p.2).1) -
          (if s = 0 then Real.log a else 0)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [scaleMap, ← smul_sub]
    refine rieszPotential_smul ha hrel _ fun hs => ?_
    have hlt := (Finset.mem_filter.1 hp).2
    exact sub_ne_zero.2 (hZ hs p.1 p.2 hlt.ne)
  have hcard := card_pairs_lt N
  unfold particleEnergy
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  simp only [scaleMap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  split_ifs with hs
  · have hc : (((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)).card : ℝ) =
        N * (N - 1) / 2 := by linarith
    rw [hc]
    field_simp
    ring
  · simp only [mul_zero, sub_zero]
    ring

theorem scaleMap_scaleMap_inv {d N : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (Z : Config d N) :
    scaleMap a⁻¹ b⁻¹ (scaleMap a b Z) = Z := by
  funext i
  simp [scaleMap, smul_smul, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb]

theorem measurable_scaleMap {d N : ℕ} (a b : ℝ) : Measurable (scaleMap (d := d) (N := N) a b) :=
  (scaleCLM d N a b).continuous.measurable

/-- `𝓗(D_♯Q | D_♯P) = 𝓗(Q | P)` (l.5818): relative entropy is invariant under `D`. -/
theorem klDiv_map_scaleMap {d N : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (μ ν : MeasureTheory.Measure (Config d N)) [MeasureTheory.IsFiniteMeasure μ]
    [MeasureTheory.IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map (scaleMap a b)) (ν.map (scaleMap a b)) =
      InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν (measurable_scaleMap a b)) ?_
  have hid : scaleMap a⁻¹ b⁻¹ ∘ scaleMap (d := d) (N := N) a b = id :=
    funext fun Z => scaleMap_scaleMap_inv ha hb Z
  have h := InformationTheory.klDiv_map_le (μ.map (scaleMap a b)) (ν.map (scaleMap a b))
    (measurable_scaleMap (d := d) (N := N) a⁻¹ b⁻¹)
  rwa [MeasureTheory.Measure.map_map (measurable_scaleMap _ _) (measurable_scaleMap _ _),
    MeasureTheory.Measure.map_map (measurable_scaleMap _ _) (measurable_scaleMap _ _), hid,
    MeasureTheory.Measure.map_id, MeasureTheory.Measure.map_id] at h

end KineticRiesz.LaneG.Scaling

