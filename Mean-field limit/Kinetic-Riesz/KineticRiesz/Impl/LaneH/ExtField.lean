module

public import KineticRiesz.Impl.LaneH.FieldOffSupport
public import KineticRiesz.Impl.LaneH.FieldSum
public import KineticRiesz.Frozen.LaneH.GZero

/-!
# G4 (eq:ideal, l.7722-7757): moving-frame components and the external field `F_i^ext`

* `movingCenter q t = c + t p`, and `scaledComponent G ℓ q t`, the physical density
  `ℓ^{-d} G(t/ℓ, (x - c - t p)/ℓ, v - p)` of a component in the moving frame of `q = (c_j, p_j)`.
  At `t = 0` the `1/L`-mixture of these components is the frozen `gZero` (l.7722-7724).
* `shiftPhase g y₀ p`, the Galilean translate of a profile. In scaled variables `x/ℓ, t/ℓ` the
  component is `shiftPhase (G u) (c_j/ℓ + u p_j) p_j` (`scaledComponent_eq_shiftPhase`).
* `extField s fam i`, the sum over `j ≠ i` of the fields of the components (l.7739-7741).
  `extField_small` gives the `o_L(1)` bound (l.7742-7757) of every fixed spatial derivative
  uniformly over separated configurations (CenterEvent, centers in a fixed ball, bounded boosts,
  `|u| ≤ A`, supports in the moving frames inside a fixed ball). It uses the staged
  `norm_iteratedFDeriv_rieszFieldSmooth_le` (FieldOffSupport) and `fieldSum_small` (FieldSum)
  at `t = s + 1`.

Nothing here assumes any [A-sol] result.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Filter Topology
open scoped ContDiff Convolution

/-! ### Moving-frame components -/

/-- moving center `c + t p` of the component with parameters `q = (c, p)` -/
@[expose] def movingCenter {d : ℕ} (q : Pos d × Pos d) (t : ℝ) : Pos d := q.1 + t • q.2

/-- physical density of the component with profile `G` in the moving frame of `q = (c, p)` at spatial
scale `ℓ` (eq:ideal, l.7725-7731): `ℓ^{-d} G(t/ℓ, (x - c - t p)/ℓ, v - p)` -/
@[expose] noncomputable def scaledComponent {d : ℕ} (G : ℝ → Phase d → ℝ) (ℓ : ℝ)
    (q : Pos d × Pos d) (t : ℝ) (z : Phase d) : ℝ :=
  ℓ ^ (-(d : ℝ)) * G (t / ℓ) (ℓ⁻¹ • (z.1 - movingCenter q t), z.2 - q.2)

/-- Galilean translate of a phase-space profile: `g(x - y₀, v - p)` -/
@[expose] def shiftPhase {d : ℕ} (g : Phase d → ℝ) (y₀ p : Pos d) (z : Phase d) : ℝ :=
  g (z.1 - y₀, z.2 - p)

/-- F_i^ext: the sum of the fields of all the other components (l.7739-7741) -/
@[expose] noncomputable def extField {d L : ℕ} (s : ℝ) (fam : Fin L → Phase d → ℝ) (i : Fin L)
    (x : Pos d) : Pos d :=
  ∑ j ∈ Finset.univ.filter (· ≠ i), rieszFieldSmooth s (fam j) x

theorem movingCenter_zero {d : ℕ} (q : Pos d × Pos d) : movingCenter q 0 = q.1 := by
  simp [movingCenter]

/-- at `t = 0` the equal mixture of the components is the frozen `g⁰` (l.7722-7724) -/
theorem gZero_eq_sum_scaledComponent {d L : ℕ} (G : ℝ → Phase d → ℝ) (ℓ : ℝ)
    (ϖ : Fin L → Pos d × Pos d) (z : Phase d) :
    LaneH.gZero (G 0) ℓ ϖ z = (1 / (L : ℝ)) * ∑ j, scaledComponent G ℓ (ϖ j) 0 z := by
  simp only [LaneH.gZero, scaledComponent, movingCenter_zero, zero_div]

/-- the component in scaled variables `x/ℓ, t/ℓ` is the Galilean translate of the profile by
`(c/ℓ + u p, p)`, `u = t/ℓ` (eq:ideal) -/
theorem scaledComponent_eq_shiftPhase {d : ℕ} (G : ℝ → Phase d → ℝ) (ℓ : ℝ)
    (q : Pos d × Pos d) (t : ℝ) (x v : Pos d) :
    scaledComponent G ℓ q t (x, v) =
      ℓ ^ (-(d : ℝ)) * shiftPhase (G (t / ℓ)) (ℓ⁻¹ • q.1 + (t / ℓ) • q.2) q.2 (ℓ⁻¹ • x, v) := by
  have h : ℓ⁻¹ • (x - movingCenter q t) = ℓ⁻¹ • x - (ℓ⁻¹ • q.1 + (t / ℓ) • q.2) := by
    rw [div_eq_inv_mul, ← smul_smul, movingCenter, smul_sub, smul_add]
  simp only [scaledComponent, shiftPhase, h]

theorem spatialDensity_shiftPhase {d : ℕ} (g : Phase d → ℝ) (y₀ p x : Pos d) :
    spatialDensity (shiftPhase g y₀ p) x = spatialDensity g (x - y₀) := by
  simp only [spatialDensity, shiftPhase]
  exact integral_sub_right_eq_self (fun v => g (x - y₀, v)) p

theorem spatialDensity_scaledComponent {d : ℕ} (G : ℝ → Phase d → ℝ) (ℓ : ℝ)
    (q : Pos d × Pos d) (t : ℝ) (x : Pos d) :
    spatialDensity (scaledComponent G ℓ q t) x =
      ℓ ^ (-(d : ℝ)) * spatialDensity (G (t / ℓ)) (ℓ⁻¹ • (x - movingCenter q t)) := by
  simp only [spatialDensity, scaledComponent]
  rw [integral_const_mul]
  congr 1
  exact integral_sub_right_eq_self (fun v => G (t / ℓ) (ℓ⁻¹ • (x - movingCenter q t), v)) q.2

/-- support of a physical component: radius `ℓ R` around the moving center -/
theorem tsupport_spatialDensity_scaledComponent_subset {d : ℕ} {G : ℝ → Phase d → ℝ} {ℓ : ℝ}
    (hℓ : 0 < ℓ) (q : Pos d × Pos d) (t : ℝ) {R : ℝ}
    (hR : tsupport (spatialDensity (G (t / ℓ))) ⊆ Metric.closedBall 0 R) :
    tsupport (spatialDensity (scaledComponent G ℓ q t)) ⊆
      Metric.closedBall (movingCenter q t) (ℓ * R) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Function.mem_support, spatialDensity_scaledComponent] at hx
  have hm : ℓ⁻¹ • (x - movingCenter q t) ∈ Metric.closedBall (0 : Pos d) R :=
    hR (subset_tsupport _ (Function.mem_support.2 (right_ne_zero_of_mul hx)))
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hℓ.le)] at hm
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (inv_mul_le_iff₀ hℓ).1 hm

/-- support of a translated profile -/
theorem tsupport_spatialDensity_shiftPhase_subset {d : ℕ} {g : Phase d → ℝ} (y₀ p : Pos d)
    {R : ℝ} (hR : tsupport (spatialDensity g) ⊆ Metric.closedBall 0 R) :
    tsupport (spatialDensity (shiftPhase g y₀ p)) ⊆ Metric.closedBall y₀ R := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Function.mem_support, spatialDensity_shiftPhase] at hx
  have hm := hR (subset_tsupport _ (Function.mem_support.2 hx))
  rw [mem_closedBall_zero_iff] at hm
  rwa [Metric.mem_closedBall, dist_eq_norm]

theorem contDiff_spatialDensity_shiftPhase {d : ℕ} {g : Phase d → ℝ} (y₀ p : Pos d)
    (hg : ContDiff ℝ ∞ (spatialDensity g)) :
    ContDiff ℝ ∞ (spatialDensity (shiftPhase g y₀ p)) := by
  have h : spatialDensity (shiftPhase g y₀ p) = fun x => spatialDensity g (x - y₀) :=
    funext fun x => spatialDensity_shiftPhase g y₀ p x
  rw [h]
  exact hg.comp (contDiff_id.sub contDiff_const)

/-- the `L¹` norms of the spatial derivatives are translation invariant -/
theorem integral_norm_iteratedFDeriv_spatialDensity_shiftPhase {d : ℕ} (g : Phase d → ℝ)
    (y₀ p : Pos d) (k : ℕ) :
    ∫ x, ‖iteratedFDeriv ℝ k (spatialDensity (shiftPhase g y₀ p)) x‖ =
      ∫ x, ‖iteratedFDeriv ℝ k (spatialDensity g) x‖ := by
  have h : spatialDensity (shiftPhase g y₀ p) = fun x => spatialDensity g (x - y₀) :=
    funext fun x => spatialDensity_shiftPhase g y₀ p x
  rw [h, iteratedFDeriv_comp_sub']
  exact integral_sub_right_eq_self (fun x => ‖iteratedFDeriv ℝ k (spatialDensity g) x‖) y₀

/-! ### The field of separated components -/

/-- the field of a component is smooth off its support -/
theorem contDiffAt_rieszFieldSmooth_of_far {d : ℕ} {s : ℝ} (hs : -1 ≤ s) {f : Phase d → ℝ}
    (hρ : ContDiff ℝ ∞ (spatialDensity f)) {y₀ : Pos d} {a : ℝ}
    (hsupp : tsupport (spatialDensity f) ⊆ Metric.closedBall y₀ a) {x : Pos d}
    (hx : a < ‖x - y₀‖) (n : ℕ) : ContDiffAt ℝ n (rieszFieldSmooth s f) x := by
  set δ := (‖x - y₀‖ - a) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hcs : HasCompactSupport (spatialDensity f) :=
    HasCompactSupport.intro (isCompact_closedBall y₀ a) fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hm => hz (hsupp hm)
  have hev : rieszFieldSmooth s f =ᶠ[𝓝 x]
      (truncForce s δ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] spatialDensity f) := by
    have hU : IsOpen {x' : Pos d | a + δ < ‖x' - y₀‖} :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    filter_upwards [hU.mem_nhds (show a + δ < ‖x - y₀‖ by rw [hδdef]; linarith)] with x' hx'
    exact rieszFieldSmooth_eq_conv_truncForce s (hρ.of_le (by simp)) hδ hsupp hx'.le
  have hcd : ContDiff ℝ n
      (truncForce s δ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] spatialDensity f) :=
    hcs.contDiff_convolution_right _ (locallyIntegrable_truncForce hs hδ)
      (hρ.of_le (by exact_mod_cast le_top))
  exact hcd.contDiffAt.congr_of_eventuallyEq hev

/-- derivative bound for a finite sum of fields of separated components: if `2 r_j ≤ |x - y_j| - a`,
then `|∇^k ∑_j F_j(x)| ≤ M ∑_j r_j^{-(s+1)}`, `M` bounding `‖∇^k ρ_j‖₁` -/
theorem norm_iteratedFDeriv_sum_rieszFieldSmooth_le {d : ℕ} {ι : Type} {s : ℝ} (hs : -1 ≤ s)
    (S : Finset ι) (fam : ι → Phase d → ℝ) (y : ι → Pos d) (a : ℝ) (r : ι → ℝ) (k : ℕ)
    (M : ℝ) (x : Pos d)
    (hρ : ∀ j ∈ S, ContDiff ℝ ∞ (spatialDensity (fam j)))
    (hsupp : ∀ j ∈ S, tsupport (spatialDensity (fam j)) ⊆ Metric.closedBall (y j) a)
    (hM : ∀ j ∈ S, ∫ z, ‖iteratedFDeriv ℝ k (spatialDensity (fam j)) z‖ ≤ M)
    (hr : ∀ j ∈ S, 0 < r j ∧ 2 * r j ≤ ‖x - y j‖ - a) :
    ‖iteratedFDeriv ℝ k (fun x' => ∑ j ∈ S, rieszFieldSmooth s (fam j) x') x‖ ≤
      M * ∑ j ∈ S, r j ^ (-(s + 1)) := by
  rw [iteratedFDeriv_fun_sum_apply (f := fun j => rieszFieldSmooth s (fam j)) fun j hj =>
    contDiffAt_rieszFieldSmooth_of_far hs (hρ j hj) (hsupp j hj)
      (by linarith [(hr j hj).1, (hr j hj).2]) k]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hr0, hr2⟩ := hr j hj
  have hfar : a < ‖x - y j‖ := by linarith
  refine (norm_iteratedFDeriv_rieszFieldSmooth_le hs (hρ j hj) (hsupp j hj) k hfar).trans ?_
  have hI0 : 0 ≤ ∫ z, ‖iteratedFDeriv ℝ k (spatialDensity (fam j)) z‖ :=
    integral_nonneg fun _ => norm_nonneg _
  have hpow : ((‖x - y j‖ - a) / 2) ^ (-(s + 1)) ≤ r j ^ (-(s + 1)) :=
    Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
  have hM0 : 0 ≤ M := hI0.trans (hM j hj)
  have hr0' : 0 ≤ r j ^ (-(s + 1)) := Real.rpow_nonneg hr0.le _
  calc _ ≤ r j ^ (-(s + 1)) * M := mul_le_mul hpow (hM j hj) hI0 hr0'
    _ = M * r j ^ (-(s + 1)) := mul_comm _ _

/-- scaled separation (l.7737-7739): with separation `8B`, `|u| ≤ A`, boosts bounded by `P`,
moving-frame supports of radius `R` and `ℓ (2AP + 2R) ≤ 4B`, the scaled distance from the support
ball of component `j` to a point of component `i` is at least `|c_i - c_j|/(2ℓ)` -/
theorem two_mul_div_le_dist_sub {d : ℕ} {ℓ B A P R u : ℝ} (hℓ : 0 < ℓ) (hu : |u| ≤ A)
    {ci cj pi pj x : Pos d} (hpi : ‖pi‖ ≤ P) (hpj : ‖pj‖ ≤ P)
    (hsep : 8 * B < ‖cj - ci‖) (hsmall : ℓ * (2 * A * P + 2 * R) ≤ 4 * B)
    (hx : ‖x - (ℓ⁻¹ • ci + u • pi)‖ ≤ R) :
    2 * (‖cj - ci‖ / (4 * ℓ)) ≤ ‖x - (ℓ⁻¹ • cj + u • pj)‖ - R := by
  have hA : 0 ≤ A := (abs_nonneg u).trans hu
  have hpp : ‖pi - pj‖ ≤ 2 * P := (norm_sub_le _ _).trans (by linarith)
  have hup : ‖u • (pi - pj)‖ ≤ A * (2 * P) := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hu hpp (norm_nonneg _) hA
  have hce : ‖ℓ⁻¹ • (ci - cj)‖ = ‖cj - ci‖ / ℓ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hℓ.le), inv_mul_eq_div, norm_sub_rev]
  have hdecomp : ℓ⁻¹ • (ci - cj) =
      (x - (ℓ⁻¹ • cj + u • pj)) - (x - (ℓ⁻¹ • ci + u • pi)) - u • (pi - pj) := by
    simp only [smul_sub]; abel
  have htri : ‖cj - ci‖ / ℓ ≤ ‖x - (ℓ⁻¹ • cj + u • pj)‖ + R + A * (2 * P) := by
    rw [← hce, hdecomp]
    have h1 := norm_sub_le ((x - (ℓ⁻¹ • cj + u • pj)) - (x - (ℓ⁻¹ • ci + u • pi)))
      (u • (pi - pj))
    have h2 := norm_sub_le (x - (ℓ⁻¹ • cj + u • pj)) (x - (ℓ⁻¹ • ci + u • pi))
    linarith
  have hDe : ℓ * (‖cj - ci‖ / ℓ / 2) = ‖cj - ci‖ / 2 := by field_simp
  have hkey : 2 * A * P + 2 * R ≤ ‖cj - ci‖ / ℓ / 2 := by
    refine le_of_mul_le_mul_left ?_ hℓ
    rw [hDe]; linarith
  have h4 : 2 * (‖cj - ci‖ / (4 * ℓ)) = ‖cj - ci‖ / ℓ / 2 := by field_simp; ring
  rw [h4]; linarith

theorem rpow_div_four_mul {ℓ D s : ℝ} (hℓ : 0 < ℓ) (hD : 0 ≤ D) :
    (D / (4 * ℓ)) ^ (-(s + 1)) = (4 : ℝ) ^ (s + 1) * (ℓ ^ (s + 1) * D ^ (-(s + 1))) := by
  rw [Real.div_rpow hD (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * ℓ),
    Real.mul_rpow (by norm_num) hℓ.le, div_inv_eq_mul]
  ring

/-- `ℓ/B → 0`: eventually `ℓ K ≤ 4 B` (`ℓ = L^{-1/s}`, `B = L^{-D}`, `D < 1/s`) -/
theorem eventually_scale_le_sep {s D : ℝ} (hDs : D < 1 / s) (K : ℝ) :
    ∀ᶠ L : ℕ in atTop, ((L : ℝ) ^ (-1 / s)) * K ≤ 4 * (L : ℝ) ^ (-D) := by
  have hgap : 0 < 1 / s - D := by linarith
  have ht := (((tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop).mul_const K)
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) * K < 4 by rw [zero_mul]; norm_num))
  filter_upwards [hev, eventually_ge_atTop 1] with L hL hL1
  simp only [Function.comp_apply] at hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hB : 0 < (L : ℝ) ^ (-D) := Real.rpow_pos_of_pos hLpos _
  have hsplit : (L : ℝ) ^ (-1 / s) = (L : ℝ) ^ (-(1 / s - D)) * (L : ℝ) ^ (-D) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  rw [hsplit, mul_assoc, mul_comm ((L : ℝ) ^ (-D)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hL.le hB.le

/-- G4, field part (l.7742-7757): every fixed spatial derivative of `F_i^ext` is `o_L(1)` in scaled
variables, uniformly over separated configurations with centers in the `r`-ball, boosts bounded by
`P`, `|u| ≤ A`, and moving-frame supports in the `R`-ball whose `k`-th density derivatives have
`L¹` norm at most `M`. Here `ℓ = L^{-1/s}`, `B = L^{-D}`, and `fam j` is the `j`-th component in
scaled coordinates (mass one, coefficient one; l.7735-7736). -/
theorem extField_small {d : ℕ} (hd : 1 ≤ d) {s D C₀ R₀ r A P R : ℝ} (hs : 0 < s)
    (hD : 1 / (d : ℝ) < D) (hDs : D < 1 / s) (hC₀ : 0 ≤ C₀) (hR₀ : 0 < R₀) (hr : 2 * r ≤ R₀)
    (k : ℕ) (M : ℝ) :
    ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ ϖ : Fin L → Pos d × Pos d,
      LaneH.CenterEvent ((L : ℝ) ^ (-D)) C₀ R₀ ϖ → (∀ j, ‖(ϖ j).1‖ ≤ r) →
      (∀ j, ‖(ϖ j).2‖ ≤ P) → ∀ u : ℝ, |u| ≤ A → ∀ fam : Fin L → Phase d → ℝ,
      (∀ j, ContDiff ℝ ∞ (spatialDensity (fam j))) →
      (∀ j, tsupport (spatialDensity (fam j)) ⊆
        Metric.closedBall (((L : ℝ) ^ (-1 / s))⁻¹ • (ϖ j).1 + u • (ϖ j).2) R) →
      (∀ j, ∫ z, ‖iteratedFDeriv ℝ k (spatialDensity (fam j)) z‖ ≤ M) →
      ∀ i : Fin L, ∀ x ∈ Metric.closedBall (((L : ℝ) ^ (-1 / s))⁻¹ • (ϖ i).1 + u • (ϖ i).2) R,
        ‖iteratedFDeriv ℝ k (extField s fam i) x‖ ≤ ε := by
  intro ε hε
  set K : ℝ := |M| + 1 with hKdef
  have hK : 0 < K := by positivity
  set c4 : ℝ := (4 : ℝ) ^ (s + 1) with hc4def
  have hc4 : 0 < c4 := by positivity
  have hε' : 0 < ε / (c4 * K) := by positivity
  have hfs := fieldSum_small hd hs (show s < s + 1 by linarith) hD hDs hC₀ hR₀ _ hε'
  filter_upwards [hfs, eventually_scale_le_sep hDs (2 * A * P + 2 * R), eventually_ge_atTop 1]
    with L hL hLsep hL1
  intro ϖ hEv hc hp u hu fam hρ hsupp hM i x hx
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  set ℓ : ℝ := (L : ℝ) ^ (-1 / s) with hℓdef
  set B : ℝ := (L : ℝ) ^ (-D) with hBdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hLpos _
  have hB : 0 < B := Real.rpow_pos_of_pos hLpos _
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hdiam : ∀ j, ‖(ϖ j).1 - (ϖ i).1‖ ≤ R₀ := fun j => by
    have := norm_sub_le (ϖ j).1 (ϖ i).1
    linarith [hc j, hc i]
  have hbound := norm_iteratedFDeriv_sum_rieszFieldSmooth_le (by linarith : (-1 : ℝ) ≤ s)
    (Finset.univ.filter (· ≠ i)) fam (fun j => ℓ⁻¹ • (ϖ j).1 + u • (ϖ j).2) R
    (fun j => ‖(ϖ j).1 - (ϖ i).1‖ / (4 * ℓ)) k M x (fun j _ => hρ j) (fun j _ => hsupp j)
    (fun j _ => hM j) (fun j hj => by
      have hji : j ≠ i := (Finset.mem_filter.1 hj).2
      have hsep : 8 * B < ‖(ϖ j).1 - (ϖ i).1‖ := by
        rw [norm_sub_rev]; exact hEv.1 i j (Ne.symm hji)
      refine ⟨div_pos (by linarith) (by positivity), ?_⟩
      exact two_mul_div_le_dist_sub hℓ hu (hp i) (hp j) hsep hLsep hx)
  have hterm : ∀ j ∈ Finset.univ.filter (· ≠ i),
      (fun j => ‖(ϖ j).1 - (ϖ i).1‖ / (4 * ℓ)) j ^ (-(s + 1)) =
        c4 * (ℓ ^ (s + 1) * ‖(ϖ j).1 - (ϖ i).1‖ ^ (-(s + 1))) :=
    fun j _ => rpow_div_four_mul hℓ (norm_nonneg _)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum] at hbound
  set X := ℓ ^ (s + 1) * ∑ j ∈ Finset.univ.filter (· ≠ i), ‖(ϖ j).1 - (ϖ i).1‖ ^ (-(s + 1))
    with hXdef
  have hX0 : 0 ≤ X :=
    mul_nonneg (Real.rpow_nonneg hℓ.le _)
      (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hXle : X ≤ ε / (c4 * K) := hL ϖ hEv i hdiam
  refine hbound.trans ?_
  have hMK : M ≤ K := by have := le_abs_self M; linarith
  calc M * (c4 * X) ≤ K * (c4 * X) := mul_le_mul_of_nonneg_right hMK (by positivity)
    _ ≤ K * (c4 * (ε / (c4 * K))) := by gcongr
    _ = ε := by field_simp

end KineticRiesz.Impl.LaneH
