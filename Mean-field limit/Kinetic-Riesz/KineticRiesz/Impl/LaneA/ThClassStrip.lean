module

public import KineticRiesz.Impl.LaneA.ThClassPsi
public import KineticRiesz.Impl.LaneF.GridJ

/-!
# th:class TC-17a (author A): eq:strip (l.4651-4690)

With `b = D(x,x') > 0` on a compact set with radii `≥ δ`, the cosine and sine Fourier coefficients of
`α ↦ D^{j₀}_{(u,v)} K_s(x - O_α x' + u - O_α v)|_{0}` are bounded by `C^{j₀+1} j₀! b^{-a-j₀} e^{-cb|k|₁}`.
The statement of `tc17a_strip` is the TC-17a text of the accepted interface `shared/TC17_19_interface.lean.txt`
(fce11d8c), first `example`.

Route: complex extension `𝔊` (ThClassKernelC/Ext), polydisc perturbation (ThClassPoly), restriction (ThClassRestrict),
Cauchy on the strip and the contour shift in the coordinate `ℓ` with `|k_ℓ| = max` (ThClassPsi, ThClassFourier),
then F's `box_integral_le` for `∫_box |x - O_α x'|^{-(s+1)} ≲ b^{-a}` and `j^j ≤ e^j j!`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Complex

namespace KineticRiesz.Impl.LaneA.ThClassStrip

open KineticRiesz KineticRiesz.LaneF

variable {d : ℕ}

/-- The opNorm bound for one trigonometric coefficient, at fixed `x, x'`, with Cauchy radius `ρ`. -/
theorem strip_core (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (hq : 2 * (n + 1) ≤ d) (x x' : Pos d) {b ρ : ℝ}
    (hb : ∀ α, b ≤ ‖x - planeRotation (n + 1) hq α x'‖) (hb0 : 0 < b) (hρ : 0 < ρ) (hρ1 : 2 * ρ ≤ 1)
    (hρb : 2 * ρ * (8 * ‖x'‖ + 11) ≤ b / (8 * d)) (j : ℕ) (k : Fin (n + 1) → ℤ) (l : Fin (n + 1))
    (wt : ℝ → ℝ) (hwt : Continuous wt)
    (htrig : ∀ (ψ : (Fin (n + 1) → ℂ) → (Fin d → ℂ)) (G : (Fin (n + 1) → ℝ) → ℝ),
      (∀ (α : Fin (n + 1) → ℝ) (c : ℝ), |c| ≤ ρ → DifferentiableAt ℂ ψ (cshift α l c)) →
      (∀ z : Fin (n + 1) → ℂ, ψ (Function.update z l (z l + 2 * Real.pi)) = ψ z) →
      ContinuousOn G (tbox (n + 1)) →
      (∀ α ∈ tbox (n + 1), ∀ c : ℝ, |c| ≤ ρ → ‖ψ (cshift α l c)‖ ≤ G α) →
      ‖∫ α in tbox (n + 1), wt (∑ i, (k i : ℝ) * α i) • ψ (fun i => (α i : ℂ))‖ ≤
        Real.exp (-(ρ * |(k l : ℝ)|)) * ∫ α in tbox (n + 1), G α) :
    ‖∫ α in tbox (n + 1), wt (∑ i, (k i : ℝ) * α i) • iteratedFDeriv ℝ j (fun uv : Pos d × Pos d =>
        rieszForce s (x - planeRotation (n + 1) hq α x' + uv.1 - planeRotation (n + 1) hq α uv.2)) 0‖ ≤
      ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * (Real.exp (-(ρ * |(k l : ℝ)|)) *
        (2 ^ ((s + 4) / 2) * ((j : ℝ) / ρ) ^ j *
          ∫ α in tbox (n + 1), ‖x - planeRotation (n + 1) hq α x'‖ ^ (-(s + 1)))) := by
  have hI0 : 0 ≤ ∫ α in tbox (n + 1), ‖x - planeRotation (n + 1) hq α x'‖ ^ (-(s + 1)) :=
    integral_nonneg fun α => Real.rpow_nonneg (norm_nonneg _) _
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun t => ?_
  have hp : ∀ α, x - planeRotation (n + 1) hq α x' ≠ 0 := fun α => norm_pos_iff.1 (hb0.trans_le (hb α))
  have hρp : ∀ α, 2 * ρ * (8 * ‖x'‖ + 11) ≤ ‖x - planeRotation (n + 1) hq α x'‖ / (8 * d) := fun α =>
    hρb.trans (div_le_div_of_nonneg_right (hb α) (by positivity))
  set v : Fin j → (Fin (n + 1) → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)) := fun i => embL (n + 1) (t i) with hv
  set ψ := psiM s (n + 1) hq x x' j v with hψ
  have hstrip := fun α (c : ℝ) (hc : |c| ≤ ρ) =>
    psiM_strip s hs (n + 1) hq x x' α (hp α) hρ hρ1 (hρp α) l hc j v
  set G : (Fin (n + 1) → ℝ) → ℝ := fun α => 2 ^ ((s + 4) / 2) *
    ‖x - planeRotation (n + 1) hq α x'‖ ^ (-(s + 1)) * ((j : ℝ) / ρ) ^ j * ∏ i, ‖v i‖ with hG
  have hpc : Continuous fun α : Fin (n + 1) → ℝ => ‖x - planeRotation (n + 1) hq α x'‖ ^ (-(s + 1)) :=
    (continuous_const.sub (KineticRiesz.Impl.LaneF.continuous_planeRotation (n + 1) hq x')).norm.rpow_const
      fun α => Or.inl (norm_ne_zero_iff.2 (hp α))
  have hGc : ContinuousOn G (tbox (n + 1)) :=
    (((continuous_const.mul hpc).mul continuous_const).mul continuous_const).continuousOn
  have hdiff : ∀ (α : Fin (n + 1) → ℝ) (c : ℝ), |c| ≤ ρ → DifferentiableAt ℂ ψ (cshift α l c) :=
    fun α c hc => psiM_differentiableAt s (n + 1) hq x x' j v _ (hstrip α c hc).1
  have h := htrig ψ G hdiff (fun z => psiM_periodic s (n + 1) hq x x' j v z l) hGc (fun α _ c hc => (hstrip α c hc).2)
  have hprod : ∏ i, ‖v i‖ ≤ ∏ i, ‖t i‖ := by
    gcongr with i
    exact norm_embL_le (n + 1) (t i)
  have hIG : ∫ α in tbox (n + 1), G α = (2 ^ ((s + 4) / 2) * ((j : ℝ) / ρ) ^ j * ∏ i, ‖v i‖) *
      ∫ α in tbox (n + 1), ‖x - planeRotation (n + 1) hq α x'‖ ^ (-(s + 1)) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext α; rw [hG]; ring
  set θ : (Fin (n + 1) → ℝ) → ℝ := fun α => ∑ i, (k i : ℝ) * α i with hθ
  have hθc : Continuous θ := continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  by_cases hI : Integrable (fun α => wt (θ α) • iteratedFDeriv ℝ j (fun uv : Pos d × Pos d =>
      rieszForce s (x - planeRotation (n + 1) hq α x' + uv.1 - planeRotation (n + 1) hq α uv.2)) 0)
      (volume.restrict (tbox (n + 1)))
  · rw [ContinuousMultilinearMap.integral_apply hI t]
    have hpt : ∀ α, (wt (θ α) • iteratedFDeriv ℝ j (fun uv : Pos d × Pos d =>
        rieszForce s (x - planeRotation (n + 1) hq α x' + uv.1 - planeRotation (n + 1) hq α uv.2)) 0) t =
        reL (wt (θ α) • ψ (fun i => (α i : ℂ))) := by
      intro α
      rw [_root_.smul_apply, iteratedFDeriv_real_eq s hs (n + 1) hq x x' α (hp α) j t,
        map_smul]
      rfl
    simp only [hpt]
    have hint : Integrable (fun α : Fin (n + 1) → ℝ => wt (θ α) • ψ (fun i => (α i : ℂ)))
        (volume.restrict (tbox (n + 1))) := by
      refine (Continuous.continuousOn ?_).integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
      exact (hwt.comp hθc).smul (continuous_psi_real l fun α => hdiff α 0 (by simpa using hρ.le))
    rw [(reL : (Fin d → ℂ) →L[ℝ] Pos d).integral_comp_comm hint]
    refine ((reL : (Fin d → ℂ) →L[ℝ] Pos d).le_opNorm _).trans ?_
    have hE : 0 ≤ Real.exp (-(ρ * |(k l : ℝ)|)) := (Real.exp_pos _).le
    calc ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * ‖∫ α in tbox (n + 1), wt (θ α) • ψ (fun i => (α i : ℂ))‖
        ≤ ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * (Real.exp (-(ρ * |(k l : ℝ)|)) *
            ((2 ^ ((s + 4) / 2) * ((j : ℝ) / ρ) ^ j * ∏ i, ‖v i‖) *
              ∫ α in tbox (n + 1), ‖x - planeRotation (n + 1) hq α x'‖ ^ (-(s + 1)))) := by
          rw [← hIG]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ ≤ ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * (Real.exp (-(ρ * |(k l : ℝ)|)) *
            ((2 ^ ((s + 4) / 2) * ((j : ℝ) / ρ) ^ j * ∏ i, ‖t i‖) *
              ∫ α in tbox (n + 1), ‖x - planeRotation (n + 1) hq α x'‖ ^ (-(s + 1)))) := by
          gcongr
      _ = _ := by ring
  · rw [integral_undef hI]
    simp only [_root_.zero_apply, norm_zero]
    positivity

/-- `∫_box |x - O_α x'|^{-(s+1)} ≲ b^{-a}` uniformly on a compact set with radii `≥ δ` (F's `box_integral_le`). -/
theorem exists_box_integral_le (d q : ℕ) (s : ℝ) (_hs0 : 0 ≤ s) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Bs : ℝ, 0 ≤ Bs ∧ ∀ x ∈ K, ∀ x' ∈ K, (∀ l, δ ≤ planeRadius q hq l x) → (∀ l, δ ≤ planeRadius q hq l x') →
      0 < gridDist q hq x x' →
      ∫ α in tbox q, ‖x - planeRotation q hq α x'‖ ^ (-(s + 1)) ≤
        Bs * gridDist q hq x x' ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set M : ℝ := max (2 * R) 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  set a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s with hadef
  set Bs : ℝ := M ^ (max (s + 1) ((q : ℝ) + 1) - (s + 1)) * 4 ^ q *
    (Real.sqrt (4 * δ ^ 2 / Real.pi ^ 2))⁻¹ ^ q *
    (∫ w : Fin q → ℝ, ((1 : ℝ) + ‖w‖ ^ 2) ^ (-(max (s + 1) ((q : ℝ) + 1)) / 2)) *
    M ^ (((q : ℝ) - max (s + 1) ((q : ℝ) + 1)) - -a) with hBs
  refine ⟨Bs, ?_, ?_⟩
  · refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hM0 _) (by positivity))
      (by positivity)) (integral_nonneg fun w => Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hM0 _)
  intro x hx x' hx' hrx hrx' hD
  have hMb : ∀ α, ‖x - planeRotation q hq α x'‖ ≤ M := by
    intro α
    calc ‖x - planeRotation q hq α x'‖ ≤ ‖x‖ + ‖planeRotation q hq α x'‖ := norm_sub_le _ _
      _ = ‖x‖ + ‖x'‖ := by rw [KineticRiesz.Impl.LaneF.norm_planeRotation]
      _ ≤ R + R := add_le_add (hR x hx) (hR x' hx')
      _ = 2 * R := by ring
      _ ≤ M := le_max_left _ _
  have hDM : gridDist q hq x x' ≤ M :=
    (KineticRiesz.Impl.LaneF.gridDist_le_dist_rot q hq x x' 0).trans (hMb 0)
  have hpq : ((d - q : ℕ) : ℝ) = (d : ℝ) - q := by rw [Nat.cast_sub (by omega)]
  have hp2 : (2 : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast hp
  have he1 : s + 1 - ((d : ℝ) + q) / 2 ≤ orbitExcess d q s := le_max_left _ _
  have he0 : 0 ≤ orbitExcess d q s := le_max_right _ _
  have hex0 : -a ≤ (q : ℝ) - max (s + 1) (q + 1) := by
    have : max (s + 1) ((q : ℝ) + 1) ≤ q + a :=
      max_le (by rw [hadef]; linarith) (by rw [hadef]; linarith)
    linarith
  obtain ⟨_, hgb⟩ := KineticRiesz.Impl.LaneF.box_integral_le q hq x x' δ hδ hrx hrx' M hMb hD (s + 1)
  have h2 := KineticRiesz.Impl.LaneF.rpow_shift_le hD hDM hex0
  refine hgb.trans ?_
  rw [hBs, mul_assoc _ (M ^ _)]
  gcongr

theorem pow_div_le_exp_factorial (j : ℕ) {c₁ b : ℝ} (hc₁ : 0 < c₁) (hb : 0 < b) :
    ((j : ℝ) / (c₁ * b)) ^ j ≤ (Real.exp 1 / c₁) ^ j * (j.factorial : ℝ) * b ^ (-(j : ℝ)) := by
  have h1 : (j : ℝ) ^ j ≤ Real.exp 1 ^ j * (j.factorial : ℝ) := by
    have := Real.pow_div_factorial_le_exp (x := (j : ℝ)) (hx := Nat.cast_nonneg j) (n := j)
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j)] at this
    rwa [Real.exp_one_pow]
  rw [Real.rpow_neg hb.le, Real.rpow_natCast, div_pow, div_pow, mul_pow]
  rw [show Real.exp 1 ^ j / c₁ ^ j * (j.factorial : ℝ) * (b ^ j)⁻¹ =
    (Real.exp 1 ^ j * (j.factorial : ℝ)) / (c₁ ^ j * b ^ j) by field_simp]
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem exp_argmax_le {q : ℕ} (hq0 : 0 < q) (k : Fin q → ℤ) (l : Fin q) (hl : ∀ i, |(k i : ℝ)| ≤ |(k l : ℝ)|)
    {c₁ b : ℝ} (hc₁ : 0 ≤ c₁) (hb : 0 ≤ b) :
    Real.exp (-(c₁ * b * |(k l : ℝ)|)) ≤ Real.exp (-(c₁ / q * b * ∑ i, ((k i).natAbs : ℝ))) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have hsum : ∑ i, ((k i).natAbs : ℝ) ≤ q * |(k l : ℝ)| := by
    have : ∀ i, ((k i).natAbs : ℝ) = |(k i : ℝ)| := fun i => by rw [Nat.cast_natAbs, Int.cast_abs]
    simp only [this]
    calc ∑ i, |(k i : ℝ)| ≤ ∑ _i : Fin q, |(k l : ℝ)| := Finset.sum_le_sum fun i _ => hl i
      _ = q * |(k l : ℝ)| := by simp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  calc c₁ / q * b * ∑ i, ((k i).natAbs : ℝ) ≤ c₁ / q * b * (q * |(k l : ℝ)|) := by gcongr
    _ = c₁ * b * |(k l : ℝ)| := by field_simp

/-- TC-17a, eq:strip (l.4651-4690). The statement is the TC-17a text of the accepted interface
`shared/TC17_19_interface.lean.txt` (fce11d8c), first `example`, verbatim. -/
theorem tc17a_strip :
  ∀ (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d), 0 ≤ s → s < (d : ℝ) - 1 → 2 ≤ d - q → 0 < q →
  ∀ K : Set (Pos d), IsCompact K → ∀ δ : ℝ, 0 < δ →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ x ∈ K, ∀ x' ∈ K, (∀ l, δ ≤ planeRadius q hq l x) → (∀ l, δ ≤ planeRadius q hq l x') →
    0 < gridDist q hq x x' → ∀ (j₀ : ℕ) (k : Fin q → ℤ),
      let B : (Fin q → ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin j₀ => Pos d × Pos d) (Pos d) :=
        fun α => iteratedFDeriv ℝ j₀ (fun uv : Pos d × Pos d =>
          rieszForce s (x - planeRotation q hq α x' + uv.1 - planeRotation q hq α uv.2)) 0
      let kα : (Fin q → ℝ) → ℝ := fun α => ∑ l, (k l : ℝ) * α l
      ‖((2 * Real.pi) ^ q)⁻¹ • ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
          Real.cos (kα α) • B α‖ +
        ‖((2 * Real.pi) ^ q)⁻¹ • ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
          Real.sin (kα α) • B α‖ ≤
        C ^ (j₀ + 1) * (j₀.factorial : ℝ) *
          gridDist q hq x x' ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - j₀) *
          Real.exp (-(c * gridDist q hq x x' * ∑ l, ((k l).natAbs : ℝ))) := by
  intro d q s hq hs0 _ hdq hq0 K hK δ hδ
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  obtain ⟨Bs, hBs0, hBs⟩ := exists_box_integral_le d (n + 1) s hs0 hq hdq K hK δ hδ
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set R' : ℝ := max R 0 with hR'def
  have hR' : 0 ≤ R' := le_max_right _ _
  set M : ℝ := 2 * R' with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set Q : ℝ := 8 * d * (8 * R' + 11) * (M + 1) with hQdef
  have hQ1 : M + 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have : (1 : ℝ) ≤ 8 * d * (8 * R' + 11) := by nlinarith
    rw [hQdef]; nlinarith
  have hQ : 0 < Q := by linarith
  set c₁ : ℝ := 1 / (2 * Q) with hc₁def
  have hc₁ : 0 < c₁ := by positivity
  set a : ℝ := ((d - (n + 1) : ℕ) : ℝ) / 2 + orbitExcess d (n + 1) s with hadef
  set P : ℝ := (2 : ℝ) ^ ((s + 4) / 2) with hPdef
  have hP : 0 ≤ P := by positivity
  set K₀ : ℝ := 2 * ((2 * Real.pi) ^ (n + 1))⁻¹ * ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * P * Bs with hK₀
  set C : ℝ := max (max K₀ (Real.exp 1 / c₁)) 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCK : K₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCe : Real.exp 1 / c₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hqpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨C, c₁ / ((n + 1 : ℕ) : ℝ), by linarith, by positivity, ?_⟩
  intro x hx x' hx' hrx hrx' hD j k B kα
  set b : ℝ := gridDist (n + 1) hq x x' with hbdef
  set ρ : ℝ := c₁ * b with hρdef
  have hρ : 0 < ρ := by positivity
  have hb : ∀ α, b ≤ ‖x - planeRotation (n + 1) hq α x'‖ :=
    KineticRiesz.Impl.LaneF.gridDist_le_dist_rot (n + 1) hq x x'
  have hx'R : ‖x'‖ ≤ R' := (hR x' hx').trans (le_max_left _ _)
  have hxR : ‖x‖ ≤ R' := (hR x hx).trans (le_max_left _ _)
  have hbM : b ≤ M := by
    refine (hb 0).trans ?_
    calc ‖x - planeRotation (n + 1) hq 0 x'‖ ≤ ‖x‖ + ‖planeRotation (n + 1) hq 0 x'‖ := norm_sub_le _ _
      _ = ‖x‖ + ‖x'‖ := by rw [KineticRiesz.Impl.LaneF.norm_planeRotation]
      _ ≤ M := by rw [hMdef]; linarith
  have hkey : 2 * ρ * Q = b := by rw [hρdef, hc₁def]; field_simp
  have hρ1 : 2 * ρ ≤ 1 := by nlinarith
  have hρb : 2 * ρ * (8 * ‖x'‖ + 11) ≤ b / (8 * d) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : 2 * ρ * (8 * ‖x'‖ + 11) * (8 * d) ≤ 2 * ρ * (8 * R' + 11) * (8 * d) := by
      gcongr
    have h3 : 2 * ρ * (8 * R' + 11) * (8 * d) ≤ 2 * ρ * Q := by
      rw [hQdef]
      have : 0 ≤ 2 * ρ * (8 * R' + 11) * (8 * d) := by positivity
      nlinarith
    linarith
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun i => |(k i : ℝ)|) Finset.univ_nonempty
  have hcos := strip_core s hs0 n hq x x' hb hD hρ hρ1 hρb j k l Real.cos Real.continuous_cos
    (fun ψ G h1 h2 h3 h4 => (norm_integral_cos_sin_le l k hρ.le h1 h2 h3 h4).1)
  have hsin := strip_core s hs0 n hq x x' hb hD hρ hρ1 hρb j k l Real.sin Real.continuous_sin
    (fun ψ G h1 h2 h3 h4 => (norm_integral_cos_sin_le l k hρ.le h1 h2 h3 h4).2)
  have hI := hBs x hx x' hx' hrx hrx' hD
  have hY := pow_div_le_exp_factorial j hc₁ hD
  have hE := exp_argmax_le (Nat.succ_pos n) k l (fun i => hl i (Finset.mem_univ i)) hc₁.le hD.le
  have hpi : 0 < ((2 * Real.pi) ^ (n + 1))⁻¹ := by positivity
  set I0 : ℝ := ∫ α in tbox (n + 1), ‖x - planeRotation (n + 1) hq α x'‖ ^ (-(s + 1)) with hI0def
  have hI0 : 0 ≤ I0 := integral_nonneg fun α => Real.rpow_nonneg (norm_nonneg _) _
  set E' : ℝ := Real.exp (-(c₁ / ((n + 1 : ℕ) : ℝ) * b * ∑ i, ((k i).natAbs : ℝ))) with hE'def
  set X : ℝ := ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * (Real.exp (-(ρ * |(k l : ℝ)|)) *
    (P * ((j : ℝ) / ρ) ^ j * I0)) with hXdef
  have hX : X ≤ ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * (E' *
      (P * ((Real.exp 1 / c₁) ^ j * (j.factorial : ℝ) * b ^ (-(j : ℝ))) * (Bs * b ^ (-a)))) := by
    rw [hXdef]
    have hρE : Real.exp (-(ρ * |(k l : ℝ)|)) ≤ E' := by
      rw [hE'def, hρdef]; exact hE
    gcongr
  have hba : b ^ (-a) * b ^ (-(j : ℝ)) = b ^ (-a - j) := by
    rw [← Real.rpow_add hD]; ring_nf
  have hCpow : K₀ * (Real.exp 1 / c₁) ^ j ≤ C ^ (j + 1) := by
    rw [pow_succ, mul_comm (C ^ j)]
    exact mul_le_mul hCK (pow_le_pow_left₀ (by positivity) hCe j) (by positivity) (by linarith)
  have hfac : (0 : ℝ) ≤ (j.factorial : ℝ) := by positivity
  have hE'0 : 0 ≤ E' := (Real.exp_pos _).le
  have hbpow : 0 ≤ b ^ (-a - j) := Real.rpow_nonneg hD.le _
  calc ‖((2 * Real.pi) ^ (n + 1))⁻¹ • ∫ α in Set.pi univ (fun _ : Fin (n + 1) => Icc (0 : ℝ) (2 * Real.pi)),
          Real.cos (kα α) • B α‖ +
        ‖((2 * Real.pi) ^ (n + 1))⁻¹ • ∫ α in Set.pi univ (fun _ : Fin (n + 1) => Icc (0 : ℝ) (2 * Real.pi)),
          Real.sin (kα α) • B α‖
      ≤ ((2 * Real.pi) ^ (n + 1))⁻¹ * X + ((2 * Real.pi) ^ (n + 1))⁻¹ * X := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpi]
        exact add_le_add (mul_le_mul_of_nonneg_left hcos hpi.le) (mul_le_mul_of_nonneg_left hsin hpi.le)
    _ = 2 * ((2 * Real.pi) ^ (n + 1))⁻¹ * X := by ring
    _ ≤ 2 * ((2 * Real.pi) ^ (n + 1))⁻¹ * (‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * (E' *
      (P * ((Real.exp 1 / c₁) ^ j * (j.factorial : ℝ) * b ^ (-(j : ℝ))) * (Bs * b ^ (-a))))) := by
        gcongr
    _ = (K₀ * (Real.exp 1 / c₁) ^ j) * (j.factorial : ℝ) * (b ^ (-a) * b ^ (-(j : ℝ))) * E' := by
        rw [hK₀]; ring
    _ ≤ C ^ (j + 1) * (j.factorial : ℝ) * b ^ (-a - j) * E' := by
        rw [hba]; gcongr

end KineticRiesz.Impl.LaneA.ThClassStrip
