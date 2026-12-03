import Mathlib
import TerminalFieldCoulomb.Cube.Parameters
import TerminalFieldCoulomb.Cube.OccupationHoist
import TerminalFieldCoulomb.Cube.OccupationFold
import TerminalFieldCoulomb.Cube.OccupationNet
import TerminalFieldCoulomb.Cube.OccupationLip
import TerminalFieldCoulomb.Cube.OccupationMeas
import TerminalFieldCoulomb.Cube.OccupationBad
import TerminalFieldCoulomb.Cube.OccupationDet
import TerminalFieldCoulomb.Cube.OccupationEnergyEvent
import TerminalFieldCoulomb.Cube.OccupationFarField
import TerminalFieldCoulomb.Cube.OccupationMeshLeft
import TerminalFieldCoulomb.Cube.OccupationAssembly
import TerminalFieldCoulomb.Hierarchy.JLimitAccept
import TerminalFieldCoulomb.Hierarchy.JLimitProduct
import TerminalFieldCoulomb.Cube.Dec.LimitsLevel

/-!
# `cube_occupation` (the corresponding source passage--the corresponding source passage): the final wrapper

Source conclusion, in source quantifier order: there is `C₁`, fixed before `N`, `ν` and `𝓕`, such that
eventually in `𝓕`, on `𝓔_N` (a separate event, `P(𝓔_Nᶜ) ≤ e^{-c_T N/ν}`) and outside an event of
probability at most `C_T N^{110} e^{-c N a³}`, for every `t` in the deterministic mesh `𝒯_N` and every
`s ∈ [0,t]` except a set of measure at most `N^{-30}`, `‖A_{s,t}‖_∞ ≤ 2C₁` and `‖A_{s,s}‖_∞ ≤ 2C₁`.

`A_{s,t}(x) = (1/N) Σ_i P_{s,t}[φ_a(x - ·)](Z_i(s))` (`occU` with `θ = φ`), `a = aC N (ν N)`,
`‖·‖_∞` as the supremum over all `x` (the quantity is nonnegative).

Field bounds: `hEM : ‖E r x‖ ≤ ME`, `hBE₁ : ‖D_xE r x‖ ≤ BE₁` for **all** `r` stay explicit premises, to
be discharged at `thm:cube` (honest extension of the limit field outside `[0,T]`, A101(c)).
The outer `BE` binder of `occupation_st_cube` is vestigial (the constants do not depend on it); the
wrapper does not quantify it.  `p ≥ 1/2` is derived from `hlaw` (route R2), not assumed.
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep
  TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u v

/-- From `a⁻¹ ≤ N^{1/3}`: `(a³)⁻¹ ≤ N` and `a⁻¹ ≤ N`. -/
theorem occ_inv_cube_le {a : ℝ} {N : ℕ} (ha : 0 < a) (hN : 1 ≤ N) (h : a⁻¹ ≤ (N : ℝ) ^ (1 / 3 : ℝ)) :
    (a ^ 3)⁻¹ ≤ N ∧ a⁻¹ ≤ N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by positivity
  refine ⟨?_, h.trans ?_⟩
  · rw [← inv_pow]
    have h1 : (a⁻¹) ^ 3 ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
      have : 0 ≤ a⁻¹ := inv_nonneg.2 ha.le
      exact pow_le_pow_left₀ this h 3
    refine h1.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · calc (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N := Real.rpow_one _

/-- **`cube_occupation`** (the corresponding source passage--the corresponding source passage), see the module docstring. -/
theorem cube_occupation {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) :
    ∃ L₀ : ℝ, ∀ Lx : ℝ, L₀ ≤ Lx → ∀ {T : ℝ}, 0 < T → ∀ ME : ℝ,
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ CT cT CP cp CM : ℝ, 0 < cT ∧ 0 < cp ∧
    ∃ M : ℕ → Finset ℝ, (∀ N : ℕ, 1 ≤ N → 0 ∈ M N ∧ T ∈ M N ∧ (∀ u ∈ M N, u ∈ Icc (0 : ℝ) T) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∃ u ∈ M N, u ≤ s ∧ s - u ≤ ((N : ℝ) ^ 20)⁻¹) ∧
      ((M N).card : ℝ) ≤ CM * (N : ℝ) ^ 20) ∧
    ∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (_hpos : ∀ N, 1 ≤ N → 0 < ν N) (_h𝓕 : 𝓕 ≤ atTop)
      (_hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
      (_hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)),
    ∀ᶠ N in 𝓕, 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ)
        {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
        (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η Lx) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W
          (auxDrift ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) E N) (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (RParam N (ν N)) p f₀ y)),
      P (occEnergyEvent N T CT Y)ᶜ ≤ ENNReal.ofReal (Real.exp (-(cT * N / ν N))) ∧
      ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (B' : ℝ≥0 → Ω' → Space), IsBrownian3 P' B' →
        P {ω | ω ∈ occEnergyEvent N T CT Y ∧ ∃ t ∈ M N,
            ENNReal.ofReal (((N : ℝ) ^ 30)⁻¹) < volume {s ∈ Icc (0 : ℝ) t |
              ∃ x : Space,
                2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
                  occU P' B' (ν N) E s t φ (aC N (ν N)) x ((Y s ω).1 i, (Y s ω).2 i) ∨
                2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
                  occU P' B' (ν N) E s s φ (aC N (ν N)) x ((Y s ω).1 i, (Y s ω).2 i)}} ≤
          ENNReal.ofReal (CP * (N : ℝ) ^ 110 * Real.exp (-(cp * N * aC N (ν N) ^ 3))) := by
  obtain ⟨C0, hC0, hθC, L₀', hL₀'⟩ := occupation_st_cube.{u, v} hf₀ hφ hφ
  obtain ⟨L₁, hL₁⟩ := prepared_mass_ge_three_quarters hf₀
  obtain ⟨Lθ₁, -, hLθ₁⟩ := occU_lip.{v} hφ
  obtain ⟨Lθ₂, hLθ₂0, hLθ₂⟩ := occ_exists_lip hφ
  refine ⟨max (max L₀' L₁) 0, fun Lx hLx T hT ME => ?_⟩
  have hLx0 : 0 ≤ Lx := (le_max_right _ _).trans hLx
  have hLx1 : L₀' ≤ Lx := (le_max_left _ _).trans ((le_max_left _ _).trans hLx)
  have hLx2 : L₁ ≤ Lx := (le_max_right _ _).trans ((le_max_left _ _).trans hLx)
  obtain ⟨Bs, K, hBs, hK, hO⟩ := hL₀' Lx hLx1 hT ME 0 le_rfl
  obtain ⟨N₀, hN₀⟩ := hL₁ Lx hLx2
  obtain ⟨CT, cT, hcT, hEv⟩ := occupation_energy_event.{u} hf₀ Lx hLx0 hT ME
  set Lθ : ℝ := max Lθ₁ Lθ₂ with hLθ
  set C₁ : ℝ := max (max (occC1G C0 Bs K) Lθ) 1 with hC₁
  have hC₁pos : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC₁L : Lθ ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₁G : occC1G C0 Bs K ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hMex : ∀ N : ℕ, ∃ M : Finset ℝ, 1 ≤ N → (0 ∈ M ∧ T ∈ M ∧ (∀ u ∈ M, u ∈ Icc (0 : ℝ) T) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∃ u ∈ M, u ≤ s ∧ s - u ≤ ((N : ℝ) ^ 20)⁻¹) ∧
      (M.card : ℝ) ≤ (T + 2) * (N : ℝ) ^ 20) := by
    intro N
    by_cases hN : 1 ≤ N
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hδ : 0 < ((N : ℝ) ^ 20)⁻¹ := by positivity
      obtain ⟨M, h0, hTm, hsub, hcov, hcard⟩ := occ_exists_mesh_left hT.le hδ
      refine ⟨M, fun _ => ⟨h0, hTm, hsub, hcov, ?_⟩⟩
      refine hcard.trans ?_
      rw [div_inv_eq_mul]
      have : (1 : ℝ) ≤ (N : ℝ) ^ 20 := one_le_pow₀ hN1
      nlinarith
    · exact ⟨∅, fun h => absurd h hN⟩
  choose M hM using hMex
  obtain ⟨N1, hfar⟩ := occ_far_st_eventually.{u, v} (C0 := C0) (T := T) (M := max ME 0) (CT := CT) hT
    (le_max_right _ _) (by linarith) (ε := 2 * C₁) (by linarith)
  refine ⟨C₁, hC₁pos, CT, cT, 108 * (T + 2) * T, 1 / 2, T + 2, hcT, by norm_num, M, hM, ?_⟩
  intro ν 𝓕 hpos h𝓕 hL hcond
  have hev := cube_parameters_eventually hpos h𝓕 hL hcond
  have hfold := occ_cube_tail_fold hpos h𝓕 hL hcond
  have hst := hO hpos h𝓕 hL hcond
  have hge : ∀ᶠ N in 𝓕, max N₀ N1 ≤ N := h𝓕 (eventually_ge_atTop _)
  filter_upwards [hev, hfold, hst, hge] with N hN hfoldN hstN hgeN
  obtain ⟨hL0, hLJ, ha0, ha1, -, hν1, hq4, -, -, hainv, -, -, hqb13, -, -, hR, -⟩ := hN
  intro hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ E hψ hξ DE hE hEM BE₁ hBE₁ η χ p hη hη2 hχ hχ2 Y₀ hY₀
    τ Y hY hτ hYU hlaw
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0pos : (0 : ℝ) < N := by linarith
  have hνpos := hpos N hN1
  set a := aC N (ν N) with ha
  set R := RParam N (ν N) with hRdef
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_exp (by linarith)
  have hRN : R ≤ N := by
    rw [hR]
    have h1 : Lc N (ν N) / 100 ≤ Real.log N := by
      have : Real.log N = Jc N := rfl
      have h2 : 0 ≤ Jc N := Real.log_natCast_nonneg N
      rw [this]; linarith
    calc Real.exp (Lc N (ν N) / 100) ≤ Real.exp (Real.log N) := Real.exp_le_exp.2 h1
      _ = N := Real.exp_log hN0pos
  have hq4' : (4 : ℝ) ≤ (qC N : ℝ) := hq4
  have hbpos : 0 < bC N (ν N) := by
    unfold bC
    have : (0 : ℝ) < (qC N : ℝ) := by linarith
    exact div_pos (Real.sqrt_pos.2 hνpos) this
  have hqb : (qC N : ℝ) * bC N (ν N) ^ 2 ≤ ν N := (div_le_one hνpos).1 hqb13
  obtain ⟨ha3, hainvN⟩ := occ_inv_cube_le ha0 hN1 hainv
  have hY₀m : Measurable Y₀ := (hY₀ 0).mono (ℱ.le 0) le_rfl
  have hp0 : 0 < p := pos_of_preparedLaw hY₀m hf₀ hχ hlaw
  have hpm := eq_mass_of_preparedLaw hY₀m hf₀ hη hLx0 hχ (by linarith : 0 < R) hN1 hp0 hlaw
  have hp : 1 / 2 ≤ p := by
    rw [hpm]
    have := hN₀ η hη χ hχ N (le_trans (le_max_left _ _) hgeN) hN1 R hR1
    linarith
  have hbc : Continuous (fun _ : ℝ => bC N (ν N)) := continuous_const
  have hbp : ∀ s : ℝ, 0 < (fun _ : ℝ => bC N (ν N)) s := fun _ => hbpos
  have hqb' : ∀ s ∈ Icc (0 : ℝ) T, (qC N : ℝ) * (fun _ : ℝ => bC N (ν N)) s ^ 2 ≤ ν N :=
    fun _ _ => hqb
  have hEv' := hEv N hN1 (qC N : ℝ) (ν N) a R hq4' hνpos hν1 ha0 hR1 hRN P ℱ hW' hae hψ hξ hbc hbp hE
    hEM hη hχ hY₀ hY hτ hYU hlaw hqb'
  refine ⟨hEv', ?_⟩
  intro Ω' _ P' _ B' hB'
  have hEL : IsLipSpaceField E := hE.toIsLipSpaceField
  have hEM' : ∀ r x, ‖E r x‖ ≤ max ME 0 := fun r x => (hEM r x).trans (le_max_left _ _)
  -- the spatial net
  set δx : ℝ := ((N : ℝ) ^ 10)⁻¹ with hδx
  have hδx0 : 0 < δx := by positivity
  obtain ⟨F, hFcard, hF⟩ := occ_exists_net (R := (N : ℝ) ^ 2) hδx0
  have hFc : (F.card : ℝ) ≤ 27 * (N : ℝ) ^ 36 := by
    refine hFcard.trans ?_
    have h1 : ((N : ℝ) ^ 2 / δx) = ((N ^ 12 : ℕ) : ℝ) := by
      rw [hδx, div_inv_eq_mul]; push_cast; ring
    rw [h1, Nat.ceil_natCast]
    push_cast
    have h12 : (1 : ℝ) ≤ (N : ℝ) ^ 12 := one_le_pow₀ hN1r
    have h3 : 2 * (N : ℝ) ^ 12 + 1 ≤ 3 * (N : ℝ) ^ 12 := by linarith
    calc (2 * (N : ℝ) ^ 12 + 1) ^ 3 ≤ (3 * (N : ℝ) ^ 12) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h3 3
      _ = 27 * (N : ℝ) ^ 36 := by ring
  -- the Lipschitz constant and `L δ ≤ C₁`
  have hLθ0 : 0 ≤ Lθ := le_max_of_le_right hLθ₂0
  set L : ℝ := Lθ / a ^ 4 with hLdef
  have hL0 : 0 ≤ L := div_nonneg hLθ0 (by positivity)
  have h4 : (a ^ 4)⁻¹ ≤ (N : ℝ) ^ 10 := by
    rw [← inv_pow]
    have : (a⁻¹) ^ 4 ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (inv_nonneg.2 ha0.le) hainvN 4
    exact this.trans (pow_le_pow_right₀ hN1r (by norm_num))
  have hLδ : L * δx ≤ C₁ := by
    have h5 : (a ^ 4)⁻¹ * δx ≤ 1 := by
      calc (a ^ 4)⁻¹ * δx ≤ (N : ℝ) ^ 10 * δx := mul_le_mul_of_nonneg_right h4 hδx0.le
        _ = 1 := by rw [hδx]; field_simp
    calc L * δx = Lθ * ((a ^ 4)⁻¹ * δx) := by rw [hLdef, div_eq_mul_inv]; ring
      _ ≤ Lθ * 1 := mul_le_mul_of_nonneg_left h5 hLθ0
      _ ≤ C₁ := by linarith
  -- the test functions
  set Ut : ℝ → Space → ℝ → Phase1 → ℝ := fun u y s z => occU P' B' (ν N) E s u φ a y z with hUt
  set Us : Space → ℝ → Phase1 → ℝ := fun y s z => mollScale φ a (y - z.1) with hUs
  have hUtm : ∀ u y, Measurable fun p : ℝ × Phase1 => Ut u y p.1 p.2 := fun u y =>
    occU_measurable_joint P' B' hB' (ν N) hEL hφ ha0 u y
  have hUsm : ∀ y, Measurable fun p : ℝ × Phase1 => Us y p.1 p.2 := fun y =>
    (hφ.continuous_mollScale a).measurable.comp (measurable_const.sub (measurable_fst.comp measurable_snd))
  have hlt : ∀ u s : ℝ, ∀ x y z, |Ut u x s z - Ut u y s z| ≤ L * ‖x - y‖ := by
    intro u s x y z
    refine (hLθ₁ P' B' hB' (ν N) E hEL s u ha0 x y z).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      (norm_nonneg _)
  have hls : ∀ s : ℝ, ∀ x y z, |Us x s z - Us y s z| ≤ L * ‖x - y‖ := by
    intro s x y z
    refine ((occ_mollScale_lip hLθ₂ ha0 (x - z.1) (y - z.1))).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
      (norm_nonneg _)
  -- per-point tail
  set e1 : ℝ≥0∞ := ENNReal.ofReal (2 * Real.exp (-((N : ℝ) * a ^ 3 / 2))) with he1
  have hst' : ∀ u ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) u, ∀ x : Space,
      P {ω | C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
        occU P' B' (ν N) E s u φ a x ((Y s ω).1 i, (Y s ω).2 i)} ≤ e1 := by
    intro u hu s hs x
    refine le_trans (measure_mono ?_) ((hstN hN1 P ℱ hW' hae hψ hξ ha0 hbc hbp hE hEM hBE₁ hη hη2
      hχ hχ2 hR1 hp hY₀ hY hτ hYU hlaw hu.1 hu.2 (fun _ _ => hqb) s hs x P' B' hB').trans hfoldN)
    intro ω hω
    exact lt_of_le_of_lt hC₁G hω
  have key : ∀ (s : ℝ) (y : Space) (ω : Ω), (1 / (N : ℝ)) * ∑ i : Fin N,
      occU P' B' (ν N) E s s φ a y ((Y s ω).1 i, (Y s ω).2 i) =
      (1 / (N : ℝ)) * ∑ i : Fin N, mollScale φ a (y - (Y s ω).1 i) := fun s y ω => by
    congr 1
    exact Finset.sum_congr rfl (fun i _ => occU_self P' B' hB' (ν N) hEL s φ a y _)
  obtain ⟨hM0, hMT, hMsub, hMcov, hMcard⟩ := hM N hN1
  have hP : ∀ u ∈ M N, ∀ s ∈ Icc (0 : ℝ) u,
      P {ω | occBad F C₁ (Ut u) Us (fun s => fun i => ((Y s ω).1 i, (Y s ω).2 i)) s} ≤
        (F.card : ℝ≥0∞) * (e1 + e1) := by
    intro u hu s hs
    have huT := hMsub u hu
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans huT.2⟩
    refine occBad_prob_le P F C₁ (Ut u) Us (fun ω s i => ((Y s ω).1 i, (Y s ω).2 i)) s
      (fun y _ => hst' u huT s hs y) (fun y _ => ?_)
    refine le_trans (measure_mono ?_) (hst' s hsT s ⟨hs.1, le_rfl⟩ y)
    intro ω hω
    have hω' : C₁ < (1 / (N : ℝ)) * ∑ i : Fin N, mollScale φ a (y - (Y s ω).1 i) := hω
    show C₁ < _
    rw [key s y ω]; exact hω'
  have hass := occ_mesh_assembly hY hτ (M N) hMsub F C₁ Ut Us hUtm hUsm
    (ε₀ := (F.card : ℝ≥0∞) * (e1 + e1)) (η := ENNReal.ofReal (((N : ℝ) ^ 30)⁻¹))
    (by simp; positivity) ENNReal.ofReal_ne_top hP
  have hnum := occ_union_numeric hN1 hT.le (CM := T + 2) (X := Real.exp (-((N : ℝ) * a ^ 3 / 2)))
    (by linarith) (Real.exp_pos _).le (M N).card F.card hMcard hFc
  have hfin : ENNReal.ofReal (108 * (T + 2) * T * (N : ℝ) ^ 110 * Real.exp (-((N : ℝ) * a ^ 3 / 2))) =
      ENNReal.ofReal (108 * (T + 2) * T * (N : ℝ) ^ 110 *
        Real.exp (-(1 / 2 * N * a ^ 3))) := by
    congr 3; ring
  refine le_trans (measure_mono ?_) (hass.trans (hnum.trans hfin.le))
  rintro ω ⟨hωE, t, htM, hvol⟩
  simp only [Set.mem_iUnion]
  refine ⟨t, htM, lt_of_lt_of_le hvol (measure_mono ?_)⟩
  rintro s ⟨hsI, x, hx⟩
  refine ⟨hsI, ?_⟩
  by_contra hnb
  have htT := hMsub t htM
  have hdet := occ_det_sup F C₁ (Ut t) Us (fun s i => ((Y s ω).1 i, (Y s ω).2 i)) s hL0 hLδ hF
    (hlt t s) (hls s) hnb
  have hsT : s ≤ T := hsI.2.trans htT.2
  by_cases hxN : ‖x‖ ≤ (N : ℝ) ^ 2
  · obtain ⟨h1, h2⟩ := hdet x hxN
    rcases hx with hx | hx
    · exact absurd h1 (not_le.2 hx)
    · rw [key s x ω] at hx
      exact absurd h2 (not_le.2 hx)
  · replace hxN := not_le.1 hxN
    have hfa : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ x : Space, (N : ℝ) ^ 2 < ‖x‖ →
        (1 / (N : ℝ)) * ∑ i : Fin N,
          occU P' B' (ν N) E s t φ a x ((Y s ω).1 i, (Y s ω).2 i) ≤ 2 * C₁ :=
      fun s t h0 h1 h2 x hx => hfar N (le_trans (le_max_right _ _) hgeN) hN1 a ha0 ha1.le ha3 hωE
        P' B' hB' ⟨hνpos.le, hν1⟩ hEL hEM' hφ hθC (s := s) (t := t) h0 h1 h2 x hx
    rcases hx with hx | hx
    · exact absurd (hfa s t hsI.1 hsI.2 htT.2 x hxN) (not_le.2 hx)
    · exact absurd (hfa s s hsI.1 le_rfl hsT x hxN) (not_le.2 hx)

end TerminalFieldCoulomb.Cube