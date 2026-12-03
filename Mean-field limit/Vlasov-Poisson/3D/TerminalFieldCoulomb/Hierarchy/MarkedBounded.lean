import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedLevels
import TerminalFieldCoulomb.Hierarchy.MarkedObs
import TerminalFieldCoulomb.Hierarchy.AuxSupportBox
import TerminalFieldCoulomb.Hierarchy.AuxPolyWeight

/-!
# Boundedness of the marked marginals `H_k` (`hier_smooth_regularity`; the corresponding source passage)

Source (the corresponding source passage): the density of the smooth auxiliary system given the noise history "and its
phase derivatives are bounded and supported in the boxes `|v_i − √(2ν) W_i(s)| ≤ C`,
`|x_i − √(2ν)∫_0^s W_i| ≤ C` … These boxes have deterministic volumes."  Consequently the
marginals `H_k` (and the fluxes, as observable marginals against bounded factors) are bounded
functions of `Z_k`, with a bound depending only on `N, ζ, j` (through the box radius).

* `lintegral_slice_le_of_box`: an `Ω`-family of measurable functions, bounded by `M` and supported
  in translates (depending on `ω`) of a box of fixed radius `ρ`, integrates over the omitted
  labels to at most `M ((V ρ)²)^m`.
* `abs_obsMarginal_le_of_box`: the observable marginal against a factor bounded by `cu`.
* `zetaAux_obsMarginal_bounded`, `zetaAux_markedMarginal_bounded`,
  `zetaAux_markedMarginal_bounded_cast`: the application to `G_N = E_W[G₀ ∘ Ψ_ω]` with the
  ω-uniform radius of `zetaAux_support_box_of_bounded`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem markSplit_symm_snd_pos (k m : ℕ) (Zk : Fin k → Phase1) (Z' : Fin m → Phase1) (j : Fin m) :
    ((markSplit k m).symm (Zk, Z')).1 (Fin.natAdd k j) = (Z' j).1 ∧
    ((markSplit k m).symm (Zk, Z')).2 (Fin.natAdd k j) = (Z' j).2 := by
  have h := (markSplit k m).apply_symm_apply (Zk, Z')
  set z := (markSplit k m).symm (Zk, Z')
  have h2 : (markSplit k m z).2 j = Z' j := by rw [h]
  simp only [markSplit, MeasurableEquiv.trans_apply, splitEquiv_apply_snd, labelEquiv_apply] at h2
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- Slice volume: the support in the omitted labels lies in a product of balls. -/
theorem lintegral_slice_le_of_box [IsProbabilityMeasure P] (k m : ℕ) {M ρ : ℝ}
    {g : Ω → PS (k + m) → ℝ} (hg : Measurable fun p : Ω × PS (k + m) => g p.1 p.2)
    (hg0 : ∀ ω z, 0 ≤ g ω z) (hgM : ∀ ω z, g ω z ≤ M)
    (hbox : ∀ ω, ∃ a c : Cfg (k + m), ∀ z, g ω z ≠ 0 → ‖z.2 - a‖ ≤ ρ ∧ ‖z.1 - c‖ ≤ ρ)
    (Zk : Fin k → Phase1) :
    ∫⁻ Z', ENNReal.ofReal (∫ ω, g ω ((markSplit k m).symm (Zk, Z')) ∂P) ≤
      ENNReal.ofReal M * ((volume (closedBall (0 : Space) ρ)) *
        (volume (closedBall (0 : Space) ρ))) ^ m := by
  have := sigmaFinite_volume_pi m
  set e := markSplit k m
  set V : ℝ≥0∞ := volume (closedBall (0 : Space) ρ)
  have hint : ∀ Z', Integrable (fun ω => g ω (e.symm (Zk, Z'))) P := fun Z' =>
    Integrable.of_bound ((hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      M (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hg0 _ _)]; exact hgM _ _)
  have hstep : ∀ Z', ENNReal.ofReal (∫ ω, g ω (e.symm (Zk, Z')) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (g ω (e.symm (Zk, Z'))) ∂P := fun Z' =>
    ofReal_integral_eq_lintegral_ofReal (hint Z') (Eventually.of_forall fun ω => hg0 _ _)
  simp only [hstep]
  have hFm : Measurable fun q : (Fin m → Phase1) × Ω =>
      ENNReal.ofReal (g q.2 (e.symm (Zk, q.1))) := by
    refine ENNReal.measurable_ofReal.comp (hg.comp (measurable_snd.prodMk ?_))
    exact e.symm.measurable.comp (measurable_const.prodMk measurable_fst)
  rw [lintegral_lintegral_swap hFm.aemeasurable]
  have hω : ∀ ω, ∫⁻ Z', ENNReal.ofReal (g ω (e.symm (Zk, Z'))) ≤
      ENNReal.ofReal M * (V * V) ^ m := by
    intro ω
    obtain ⟨a, c, hac⟩ := hbox ω
    set S : Set (Fin m → Phase1) := Set.pi univ fun j =>
      closedBall (c (Fin.natAdd k j)) ρ ×ˢ closedBall (a (Fin.natAdd k j)) ρ with hS
    have hSm : MeasurableSet S :=
      MeasurableSet.univ_pi fun j => measurableSet_closedBall.prod measurableSet_closedBall
    have hle : ∀ Z', ENNReal.ofReal (g ω (e.symm (Zk, Z'))) ≤
        S.indicator (fun _ => ENNReal.ofReal M) Z' := by
      intro Z'
      by_cases hZ : Z' ∈ S
      · rw [indicator_of_mem hZ]; exact ENNReal.ofReal_le_ofReal (hgM _ _)
      · rw [indicator_of_notMem hZ]
        have : g ω (e.symm (Zk, Z')) = 0 := by
          by_contra hne
          obtain ⟨h1, h2⟩ := hac _ hne
          refine hZ (mem_univ_pi.2 fun j => ?_)
          obtain ⟨hp, hv⟩ := markSplit_symm_snd_pos k m Zk Z' j
          refine ⟨?_, ?_⟩
          · show (Z' j).1 ∈ closedBall (c (Fin.natAdd k j)) ρ
            rw [mem_closedBall, dist_eq_norm, ← hp]
            exact (norm_le_pi_norm _ (Fin.natAdd k j)).trans h2 |>.trans' (le_of_eq rfl)
          · show (Z' j).2 ∈ closedBall (a (Fin.natAdd k j)) ρ
            rw [mem_closedBall, dist_eq_norm, ← hv]
            exact (norm_le_pi_norm _ (Fin.natAdd k j)).trans h1 |>.trans' (le_of_eq rfl)
        simp [this]
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_indicator_const hSm]
    gcongr
    rw [hS, volume_pi, Measure.pi_pi]
    calc ∏ j : Fin m, volume (closedBall (c (Fin.natAdd k j)) ρ ×ˢ closedBall (a (Fin.natAdd k j)) ρ)
        = ∏ _j : Fin m, (V * V) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Measure.volume_eq_prod, Measure.prod_prod,
            Measure.addHaar_closedBall_center volume (c (Fin.natAdd k j)) ρ,
            Measure.addHaar_closedBall_center volume (a (Fin.natAdd k j)) ρ]
      _ ≤ (V * V) ^ m := by simp
  calc ∫⁻ ω, ∫⁻ Z', ENNReal.ofReal (g ω (e.symm (Zk, Z'))) ∂volume ∂P
      ≤ ∫⁻ _ω, ENNReal.ofReal M * (V * V) ^ m ∂P := lintegral_mono hω
    _ = _ := by simp

/-- **Observable marginals of an `Ω`-averaged family supported in translated boxes are bounded.** -/
theorem abs_obsMarginal_le_of_box [IsProbabilityMeasure P] (k m : ℕ) {M ρ : ℝ}
    {g : Ω → PS (k + m) → ℝ} (hg : Measurable fun p : Ω × PS (k + m) => g p.1 p.2)
    (hg0 : ∀ ω z, 0 ≤ g ω z) (hgM : ∀ ω z, g ω z ≤ M)
    (hbox : ∀ ω, ∃ a c : Cfg (k + m), ∀ z, g ω z ≠ 0 → ‖z.2 - a‖ ≤ ρ ∧ ‖z.1 - c‖ ≤ ρ)
    {u : (Fin k → Phase1) × (Fin m → Phase1) → ℝ} (hu : Measurable u) {cu : ℝ}
    (hucu : ∀ q, |u q| ≤ cu) (Zk : Fin k → Phase1) :
    |obsMarginal k m (fun z => ∫ ω, g ω z ∂P) u Zk| ≤
      cu * M * (((volume (closedBall (0 : Space) ρ)) *
        (volume (closedBall (0 : Space) ρ))) ^ m).toReal := by
  have := sigmaFinite_volume_pi m
  set e := markSplit k m
  set V : ℝ≥0∞ := volume (closedBall (0 : Space) ρ)
  have hVfin : V < ∞ := measure_closedBall_lt_top
  have hfin : (V * V) ^ m < ∞ := ENNReal.pow_lt_top (ENNReal.mul_lt_top hVfin hVfin)
  have hGm : Measurable fun z => ∫ ω, g ω z ∂P :=
    (hg.stronglyMeasurable.integral_prod_left (f := fun ω z => g ω z)).measurable
  set f : (Fin m → Phase1) → ℝ := fun Z' =>
    (∫ ω, g ω (e.symm (Zk, Z')) ∂P) * u (Zk, Z') with hf
  have hfm : Measurable f :=
    (hGm.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))).mul
      (hu.comp (measurable_const.prodMk measurable_id))
  have hc0 : 0 ≤ cu := (abs_nonneg _).trans (hucu (Zk, fun _ => 0))
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hM0 : 0 ≤ M := (hg0 (Classical.arbitrary Ω) 0).trans (hgM _ _)
  have h1 : |obsMarginal k m (fun z => ∫ ω, g ω z ∂P) u Zk| ≤ ∫ Z', ‖f Z'‖ := by
    rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
  refine h1.trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    hfm.norm.aestronglyMeasurable]
  have hbd : ∫⁻ Z', ENNReal.ofReal ‖f Z'‖ ≤
      ENNReal.ofReal cu * (ENNReal.ofReal M * (V * V) ^ m) := by
    calc ∫⁻ Z', ENNReal.ofReal ‖f Z'‖
        ≤ ∫⁻ Z', ENNReal.ofReal cu *
            ENNReal.ofReal (∫ ω, g ω (e.symm (Zk, Z')) ∂P) := by
          refine lintegral_mono fun Z' => ?_
          rw [← ENNReal.ofReal_mul hc0]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hf, Real.norm_eq_abs, abs_mul, abs_of_nonneg (integral_nonneg fun _ => hg0 _ _),
            mul_comm]
          exact mul_le_mul_of_nonneg_right (hucu _) (integral_nonneg fun _ => hg0 _ _)
      _ = ENNReal.ofReal cu * ∫⁻ Z', ENNReal.ofReal (∫ ω, g ω (e.symm (Zk, Z')) ∂P) := by
          rw [lintegral_const_mul]
          exact (ENNReal.measurable_ofReal.comp
            (hGm.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))))
      _ ≤ _ := by
          gcongr
          exact lintegral_slice_le_of_box k m hg hg0 hgM hbox Zk
  have hne : ENNReal.ofReal cu * (ENNReal.ofReal M * (V * V) ^ m) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
  refine (ENNReal.toReal_mono hne hbd).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0,
    ENNReal.toReal_ofReal hM0, mul_assoc]

variable {ℱ : Filtration ℝ mΩ} {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Observable marginals of `G_N` are bounded** (the corresponding source passage): for `G_N = E_W[G₀ ∘ Ψ_ω]` and a
measurable factor `u(Z_k, Z')` bounded by `cu`, `Z_k ↦ ∫ G_N(Z_k, Z') u(Z_k, Z') dZ'` is bounded;
the bound `cu · M₀ · (V_ρ²)^m` uses only the ω-uniform box radius `ρ`
(`zetaAux_support_box_of_bounded`) and the deterministic ball volume `V_ρ`. -/
theorem zetaAux_obsMarginal_bounded [IsProbabilityMeasure P] (k m : ℕ)
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS (k + m) → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (Ψ : Ω → PS (k + m) ≃ₜ PS (k + m))
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
      (fun s => W' s ω) y t) = y)
    (hjm : Measurable fun p : Ω × PS (k + m) => Ψ p.1 p.2)
    {u : (Fin k → Phase1) × (Fin m → Phase1) → ℝ} (hu : Measurable u) {cu : ℝ}
    (hucu : ∀ q, |u q| ≤ cu) :
    ∃ C : ℝ, ∀ Zk, |obsMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) u Zk| ≤ C := by
  obtain ⟨ρ, hρ0, hbox⟩ := zetaAux_support_box_of_bounded (N := k + m) hψ hξ hζ ha hb hbpos hE hEM
    ν ht hR
  refine ⟨_, fun Zk => abs_obsMarginal_le_of_box k m (g := fun ω z => G₀ (Ψ ω z)) (M := M₀)
    (ρ := ρ) (hG₀m.comp hjm) (fun ω z => hG₀0 _) (fun ω z => hG₀M _) (fun ω => ?_) hu hucu Zk⟩
  exact ⟨noiseVel ν (fun s => W' s ω) t, ∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s,
    fun z hz => let h := hbox (hW'.cont ω) (hW'.zero ω) (Ψ ω) (hΨ ω) hsupp hz; ⟨h.1, h.2⟩⟩

/-- **`H_k` is bounded** (the corresponding source passage): `sup_{Z_k} |H_k(t, Z_k)| < ∞` for `N = k + m`, any bounded
measurable mark `w`. -/
theorem zetaAux_markedMarginal_bounded [IsProbabilityMeasure P] (k m : ℕ)
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS (k + m) → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (Ψ : Ω → PS (k + m) ≃ₜ PS (k + m))
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
      (fun s => W' s ω) y t) = y)
    (hjm : Measurable fun p : Ω × PS (k + m) => Ψ p.1 p.2)
    {w : Phase1 → ℝ} (hw : Measurable w) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) :
    ∃ C : ℝ, ∀ Zk, |markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w Zk| ≤ C := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hwB 0)
  refine zetaAux_obsMarginal_bounded k m hW' hψ hξ hζ ha hb hbpos hE hEM ν hG₀m hG₀0 hG₀M hR hsupp
    ht Ψ hΨ hjm (u := fun q => ∏ j, w (q.2 j))
    ((measurable_prod_mark hw).comp measurable_snd) (cu := B ^ m) (fun q => abs_prod_mark_le hwB _)

/-- `H_k` bounded, general `k ≤ N` (`N = k + m` through `castPS`). -/
theorem zetaAux_markedMarginal_bounded_cast [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ)
    (hkm : k + m = N) {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (Ψ : Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      (fun s => W' s ω) y t) = y)
    (hjm : Measurable fun p : Ω × PS N => Ψ p.1 p.2)
    {w : Phase1 → ℝ} (hw : Measurable w) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) :
    ∃ C : ℝ, ∀ Zk, |markedMarginalCast k m hkm (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w Zk| ≤ C := by
  subst hkm
  exact zetaAux_markedMarginal_bounded k m hW' hψ hξ hζ ha hb hbpos hE hEM ν hG₀m hG₀0 hG₀M hR
    hsupp ht Ψ hΨ hjm hw hwB

/-- **Packaged bound on `K_ζ − K_a`** (task 1d; discharges the bound `huc` of
`integrable_polyWeight_obsMarginal` for the force-difference factor at fixed `ζ, a`):
`‖kernelSmooth ψ ζ z − kernelSmooth ψ a z‖ ≤ C_ψ (ζ⁻² + a⁻²)` for all `z`. -/
theorem exists_bound_kernelSmooth_sub (hψ : IsRadialMollifier ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ a : ℝ), 0 < ζ → 0 < a → ∀ z,
      ‖kernelSmooth ψ ζ z - kernelSmooth ψ a z‖ ≤ C * ((ζ ^ 2)⁻¹ + (a ^ 2)⁻¹) := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_bound_kernelSmooth_zero
  have hk : ∀ c : ℝ, 0 < c → ∀ z, ‖kernelSmooth ψ c z‖ ≤ C * (c ^ 2)⁻¹ := fun c hc z =>
    (hC c hc z).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hc.le (le_max_right _ _) 2)) hC0)
  refine ⟨C, hC0, fun ζ a hζ ha z => (norm_sub_le _ _).trans ?_⟩
  rw [mul_add]; exact add_le_add (hk ζ hζ z) (hk a ha z)

/-- **Task 6a (packaged)**: uniform bounds on the derivatives of order `j` of `K_c`, and of
`K_ζ − K_a`: `‖D^j K_c(x)‖ ≤ C_j c^{-2-j}` for all `x` (from the registered
`exists_bound_iteratedFDeriv_kernelSmooth`, `C_j` depending only on `ψ` and `j`); `K_c` is `C^∞`
(`contDiff_kernelSmooth`). -/
theorem exists_bound_iteratedFDeriv_kernelSmooth_sup (hψ : IsRadialMollifier ψ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 0 < c → ∀ x : Space,
      ‖iteratedFDeriv ℝ j (kernelSmooth ψ c) x‖ ≤ C * ((c ^ (2 + j)))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_bound_iteratedFDeriv_kernelSmooth j
  refine ⟨C, hC0, fun c hc x => (hC c hc x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ hc.le (le_max_right _ _) _)) hC0

end TerminalFieldCoulomb.Hierarchy
