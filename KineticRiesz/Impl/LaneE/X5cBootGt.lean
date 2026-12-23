module

public import KineticRiesz.Impl.LaneE.X5cBootAux
public import KineticRiesz.Impl.LaneE.X5cBootZero
public import KineticRiesz.Impl.LaneE.X5cMu
public import KineticRiesz.Impl.LaneE.X5cTimeLip
public import KineticRiesz.Impl.LaneE.X5cUnifGt
public import KineticRiesz.Impl.LaneE.X5cUnifLip

/-!
# th:main approximation chain, X5c.2 above Coulomb (`d - 2 < s`): the bootstrap

Source l.9400-9407, second case: the exit of `B` (the unit-scale Lipschitz bound of the field) is
excluded by eq:super and eq:superder. Route PRD-43 / PRD-51 (C1 unit scale, C2 `ΛF = 2 Lu` from the
x5a bundle, C3 every `D > 0`). The continuity of the exit quantity (formerly hypothesis H2) is proved:
`unitLip_cont` (X5cTimeLip). The base value is `unitLip_zero` (X5cBootZero).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.Impl.LaneE.X5d

variable {d : ℕ}

theorem norm_sub_le_tri (a b a' b' : Pos d) : ‖b - b'‖ ≤ ‖a - a'‖ + ‖(a - b) - (a' - b')‖ := by
  have e : b - b' = (a - a') - ((a - b) - (a' - b')) := by abel
  rw [e]; exact norm_sub_le _ _

/-- X5c.2, above Coulomb. -/
theorem boot_gt (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hsd2 : (d : ℝ) - 2 < s)
    {f₀ : Phase d → ℝ} (hf₀ : IsProbDensity f₀) {g : Phase d → ℝ} {u : ℕ → Phase d → ℝ}
    (hgm : Measurable g) (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hu : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j) ∧ HasCompactSupport (u j))
    (hu0 : ∀ j z, 0 ≤ u j z) (hug : ∀ j z, u j z ≤ g z)
    (ha : Tendsto (fun j => ∫ z, u j z) atTop (𝓝 1))
    (hLu : ∃ Lu : ℝ≥0∞, Lu < ⊤ ∧ ∀ᶠ j in atTop,
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
        edist (u j z) (u j z') / edist z z') ≤ Lu)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
      edist (g z) (g z') / edist z z') < ⊤)
    (T : ℝ) (Φ : ℝ → Phase d → Phase d) (hΦ : IsRieszCharSol s f₀ T Φ) :
    ∃ (R₀ Λ₀ : ℝ≥0) (P₀ : ℝ), ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ T' : ℝ, T' ≤ T →
      ∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s (fun z => u j z / ∫ z, u j z) T' Φ' →
      (∃ L' : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T',
        LipschitzWith L' (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T', ∀ z, ‖Φ t z - Φ' t z‖ ≤ ε) ∧
      (∀ t ∈ Icc (0 : ℝ) T', ∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P₀ + 1) ∧
      (∀ t ∈ Icc (0 : ℝ) T',
        (pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume ∧
        (pushDensity f₀ Φ' t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume) ∧
      ((d : ℝ) - 2 < s → ∀ t ∈ Icc (0 : ℝ) T', ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
        ‖rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x -
          rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x'‖ ≤
            Λ₀ * ‖x - x'‖) := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨RΦ, hRΦ⟩ := hΦ.density_bound
  obtain ⟨LΦ, hLΦ⟩ := hΦ.lip_force hsd2
  have hM0 := mass_le_one hf₀
  have hBΦ := field_bound_sol hd1 hs0 hs1 hΦ hM0 hRΦ
  set P₀ : ℝ := superB d s RΦ 1 * |T| with hP₀def
  have hP₀ : 0 ≤ P₀ := mul_nonneg (superB_nonneg hs1 RΦ 1) (abs_nonneg T)
  have hPΦ : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P₀ := fun t ht z => by
    have h1 := snd_sub_self_le hΦ hBΦ z ht
    have h2 : superB d s RΦ 1 * t ≤ P₀ :=
      mul_le_mul_of_nonneg_left (ht.2.trans (le_abs_self T)) (superB_nonneg hs1 RΦ 1)
    exact h1.trans h2
  set R₀ : ℝ≥0 := max RΦ (max (densPConst g 2 (P₀ + 1)) (densPConst g 1 (P₀ + 1))) with hR₀def
  have hR2 : densPConst g 2 (P₀ + 1) ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hR1 : densPConst g 1 (P₀ + 1) ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Lu, hLu, hLuj⟩ := hLu
  set ΛF : ℝ≥0∞ := ENNReal.ofReal 2 * Lu with hΛFdef
  have hΛF : ΛF ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLu.ne
  obtain ⟨K₀, hK₀⟩ := unitLip_zero hd hs0 hsd hsd2 R₀ ΛF hΛF
  set Λ₀ : ℝ≥0 := max LΦ K₀ + 1 with hΛ₀def
  set B₀ : ℝ≥0 := ⟨superB d s R₀ 1, superB_nonneg hs1 R₀ 1⟩ with hB₀def
  set LU : ℝ≥0 := max LΦ (max Λ₀ (2 * B₀)) with hLUdef
  refine ⟨R₀, Λ₀, P₀, fun ε hε => ?_⟩
  set ε' := min ε (1 / 2) with hε'def
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  set β := 1 - (s + 1) / d with hβdef
  have hβ : 0 < β := by rw [hβdef, sub_pos, div_lt_one hdpos]; exact hs1
  obtain ⟨C, hC0, hstab⟩ := stab_gt_unif hd hs0 hsd hsd2 hf₀.1 hgf hsup hlipg T R₀ LU 1
  obtain ⟨δL, hδL, hlips⟩ := lip_small_unif hd hs0 hsd hsd2 hf₀.1 hgf hsup hlipg T R₀ LU 1 ΛF hΛF
    (ε := 1 / 2) (by norm_num)
  have hcC : ContinuousAt (fun δ : ℝ => C * δ ^ β) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le))
  obtain ⟨δc, hδc, hδcε⟩ := X5d.exists_pos_le_of_continuousAt hcC
    (by simp only [Real.zero_rpow hβ.ne', mul_zero]) hε'
  set δ := min δc δL with hδdef
  have hδ : 0 < δ := lt_min hδc hδL
  have hCδ : C * δ ^ β ≤ ε' := hδcε δ hδ.le (min_le_left _ _)
  filter_upwards [eventually_mu hf₀ hgf hu hu0 hug ha, hLuj,
    ha.eventually (Metric.closedBall_mem_nhds 1 (half_pos hδ))] with j hj hLj hj2
  obtain ⟨ha2, hμg, hμP, ⟨Lμ, hLμ⟩, ⟨Rμ, hRμ⟩, hL1⟩ := hj
  rw [Real.dist_eq] at hj2
  intro T' hT'T Φ' hΦ' _
  rcases lt_or_ge T' 0 with hneg | hT'0
  · have e : ∀ t, t ∉ Icc (0 : ℝ) T' := fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hneg)
    exact ⟨fun t ht => absurd ht (e t), fun t ht => absurd ht (e t), fun t ht => absurd ht (e t),
      fun _ t ht => absurd ht (e t)⟩
  have ha0 : 0 < ∫ z, u j z := by linarith
  have hainv : (∫ z, u j z)⁻¹ ≤ 2 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) ha2
    simpa using this
  have hμm : Measurable (fun z => u j z / ∫ z, u j z) := hLμ.continuous.measurable
  have hsupμ : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (u j z / ∫ z, u j z)) < ⊤ :=
    (slabSup_div_le ha2 (hu0 j) (hug j)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsup)
  have hlipμ : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (u j z / ∫ z, u j z) (u j z' / ∫ z, u j z) / edist z z') ≤ ΛF := by
    rw [slabLip_div ha0]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hainv) hLj
  have hδj : ∫ z, |f₀ z - u j z / ∫ z, u j z| ≤ δ := hL1.trans (by linarith)
  obtain ⟨R', hR'⟩ := hΦ'.density_bound
  have hB' := field_bound_sol hd1 hs0 hs1 hΦ' (mass_le_one hμP) hR'
  obtain ⟨L', hL'⟩ := hΦ'.lip_force hsd2
  -- improvement on `[0, τ]`
  have himp : ∀ τ ∈ Icc (0 : ℝ) T',
      (∀ t ∈ Icc (0 : ℝ) τ, (∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P₀ + 1) ∧
        ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
          ‖rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x -
            rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x'‖ ≤
              Λ₀ * ‖x - x'‖) →
      ∀ t ∈ Icc (0 : ℝ) τ, (∀ z, ‖Φ t z - Φ' t z‖ ≤ ε') ∧
        ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
          ‖rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x -
            rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x'‖ ≤
              (LΦ + 1 / 2) * ‖x - x'‖ := by
    intro τ hτ hW
    have hτT : τ ≤ T := hτ.2.trans hT'T
    have hdens := dens_step hΦ' hL' hB' hgf hgm hμm hμg hsup hR2 hR1 hτ (fun t ht => (hW t ht).1)
    have hΦ'τ := isRieszCharSol_mono hΦ' hτ.2
    have hBτ := field_bound_sol hd1 hs0 hs1 hΦ'τ (mass_le_one hμP) (fun t ht => (hdens t ht).1)
    have hLipτ : ∀ t ∈ Icc (0 : ℝ) τ, LipschitzWith LU
        (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst)) :=
      fun t ht => (lipschitzWith_of_unit (hW t ht).2 (hBτ t ht)).weaken (le_max_right _ _)
    have hLipΦ : ∀ t ∈ Icc (0 : ℝ) τ, LipschitzWith LU
        (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) :=
      fun t ht => (hLΦ t ⟨ht.1, ht.2.trans hτT⟩).weaken (le_max_left _ _)
    have hRΦτ : ∀ t ∈ Icc (0 : ℝ) τ, (pushDensity f₀ Φ t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume :=
      fun t ht => (hRΦ t ⟨ht.1, ht.2.trans hτT⟩).trans (smul_vol_mono (le_max_left _ _))
    have hΦτ := isRieszCharSol_mono hΦ hτT
    intro t ht
    refine ⟨fun z => (hstab τ hτT _ Φ Φ' hf₀.2.1 hμP.2.1 hμP.1 hΦτ hΦ'τ hM0 (mass_le_one hμP) hRΦτ
      (fun t ht => (hdens t ht).2) (fun t ht => (hdens t ht).1) hLipΦ hLipτ δ hδ hδj t ht z).trans
        hCδ, fun x x' hxx => ?_⟩
    have h1 := hlips τ hτT _ Φ Φ' hf₀.2.1 hμP.2.1 hμP.1 hsupμ hlipμ hΦτ hΦ'τ hM0 (mass_le_one hμP)
      hRΦτ (fun t ht => (hdens t ht).2) (fun t ht => (hdens t ht).1) hLipΦ hLipτ δ hδ
      (min_le_right _ _) hδj t ht x x' hxx
    have h2 := (hLΦ t ⟨ht.1, ht.2.trans hτT⟩).dist_le_mul x x'
    rw [dist_eq_norm, dist_eq_norm] at h2
    have h3 := norm_sub_le_tri (rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x)
      (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x)
      (rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x')
      (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x')
    have e : ((LΦ : ℝ) + 1 / 2) * ‖x - x'‖ = LΦ * ‖x - x'‖ + 1 / 2 * ‖x - x'‖ := by ring
    rw [e]
    linarith
  -- continuity of the exit quantities
  obtain ⟨ηl, hηl, hcontl⟩ := unitLip_cont hd hs0 hsd hsd2 hμP.1 hμP.2.1 hLμ hRμ hsupμ
    (hlipμ.trans_lt hΛF.lt_top) hΦ' (1 / 2) (by norm_num)
  set B' : ℝ := superB d s R' 1 with hB'def
  have hB'0 : 0 ≤ B' := superB_nonneg hs1 R' 1
  set η := min (1 / (2 * (B' + 1))) ηl with hηdef
  have hη : 0 < η := lt_min (by positivity) hηl
  have hBη : B' * η ≤ 1 / 2 := by
    have h1 : B' * η ≤ B' * (1 / (2 * (B' + 1))) := mul_le_mul_of_nonneg_left (min_le_left _ _) hB'0
    have h2 : B' * (1 / (2 * (B' + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hKΛ : (K₀ : ℝ) ≤ max LΦ K₀ := by exact_mod_cast le_max_right LΦ K₀
  have hLΛ : (LΦ : ℝ) ≤ max LΦ K₀ := by exact_mod_cast le_max_left LΦ K₀
  have hΛ₀ : (Λ₀ : ℝ) = (max LΦ K₀ : ℝ≥0) + 1 := by rw [hΛ₀def]; push_cast; ring
  have hS := boot_induct hT'0 hη
    (fun t => (∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P₀ + 1 / 2) ∧ ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
      ‖rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x -
        rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x'‖ ≤
          (((max LΦ K₀ : ℝ≥0) : ℝ) + 1 / 2) * ‖x - x'‖)
    (fun t => (∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P₀ + 1) ∧ ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
      ‖rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x -
        rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x'‖ ≤
          Λ₀ * ‖x - x'‖)
    (fun t h => ⟨fun z => (h.1 z).trans (by linarith), fun x x' hxx => (h.2 x x' hxx).trans
      (mul_le_mul_of_nonneg_right (by rw [hΛ₀]; linarith) (norm_nonneg _))⟩)
    ?base ?cont ?imp
  case base =>
    have hz : ∀ z, ‖(Φ' 0 z).2 - z.2‖ = 0 := fun z => by
      rw [KineticRiesz.Impl.IntFlow.flow_zero hΦ'.field_integrable hΦ'.flow_eq z hT'0, sub_self,
        norm_zero]
    refine ⟨fun z => by rw [hz z]; linarith, fun x x' hxx => ?_⟩
    have hd0 := dens_step hΦ' hL' hB' hgf hgm hμm hμg hsup hR2 hR1 ⟨le_rfl, hT'0⟩
      (fun t ht z => by rw [le_antisymm ht.2 ht.1, hz z]; linarith) 0 ⟨le_rfl, le_rfl⟩
    have h1 := hK₀ _ T' Φ' hT'0 hμP.1 hμP.2.1 hμm (mass_le_one hμP) hsupμ hlipμ hΦ' hd0.1 x x' hxx
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith
  case cont =>
    intro τ hτ hSτ t ht hτt htη
    refine ⟨fun z => ?_, fun x x' hxx => ?_⟩
    · have h1 := snd_sub_le hΦ' hB' z hτ.1 hτt ht.2
      have h1' : ‖(Φ' t z).2 - (Φ' τ z).2‖ ≤ B' * (t - τ) := h1
      have h2 : ‖(Φ' t z).2 - z.2‖ ≤ ‖(Φ' t z).2 - (Φ' τ z).2‖ + ‖(Φ' τ z).2 - z.2‖ := by
        have := norm_add_le ((Φ' t z).2 - (Φ' τ z).2) ((Φ' τ z).2 - z.2)
        rwa [sub_add_sub_cancel] at this
      have h3 : B' * (t - τ) ≤ B' * η := mul_le_mul_of_nonneg_left (by linarith) hB'0
      have h4 := hSτ.1 z
      linarith
    · have hηt : |τ - t| ≤ ηl := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith [min_le_right (1 / (2 * (B' + 1))) ηl]
      have h1 := hcontl t ht τ hτ hηt x x' hxx
      have h2 := hSτ.2 x x' hxx
      have h3 := norm_sub_le_tri
        (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' τ).map Prod.fst) x)
        (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x)
        (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' τ).map Prod.fst) x')
        (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x')
      have e : (Λ₀ : ℝ) * ‖x - x'‖ =
          (((max LΦ K₀ : ℝ≥0) : ℝ) + 1 / 2) * ‖x - x'‖ + 1 / 2 * ‖x - x'‖ := by rw [hΛ₀]; ring
      rw [e]
      linarith
  case imp =>
    intro τ hτ hW t ht
    obtain ⟨h1, h2⟩ := himp τ hτ hW t ht
    refine ⟨fun z => ?_, fun x x' hxx => (h2 x x' hxx).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
    have h3 := incr_le_of_disp (Φ t z) (Φ' t z) z
    have h4 := hPΦ t ⟨ht.1, ht.2.trans (hτ.2.trans hT'T)⟩ z
    have h5 := h1 z
    have h6 : ε' ≤ 1 / 2 := min_le_right _ _
    linarith
  have hW : ∀ t ∈ Icc (0 : ℝ) T', (∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P₀ + 1) ∧
      ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
        ‖rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x -
          rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x'‖ ≤
            Λ₀ * ‖x - x'‖ := fun t ht =>
    ⟨fun z => ((hS t ht).1 z).trans (by linarith), fun x x' hxx => ((hS t ht).2 x x' hxx).trans
      (mul_le_mul_of_nonneg_right (by rw [hΛ₀]; linarith) (norm_nonneg _))⟩
  have hfin := himp T' ⟨hT'0, le_rfl⟩ hW
  have hdens := dens_step hΦ' hL' hB' hgf hgm hμm hμg hsup hR2 hR1 ⟨hT'0, le_rfl⟩
    (fun t ht => (hW t ht).1)
  exact ⟨fun t ht z => ((hfin t ht).1 z).trans (min_le_left _ _), fun t ht => (hW t ht).1, hdens,
    fun _ t ht => (hW t ht).2⟩

end KineticRiesz.Impl.LaneE.X5c
