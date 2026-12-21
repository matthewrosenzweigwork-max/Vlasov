module

public import KineticRiesz.Impl.LaneV.FlowV8a
public import KineticRiesz.Impl.LaneV.FlowPolar

/-!
# [FLOW-CD] v2 node V8-c: polynomial `D² fiv5Out` on `fiv5SEc` (lane V)

`V8cP` of FLOWCD_D_SPLIT_v2 (2613c191), proved for every `d` (`v8c_holds`). `fiv5Out = L ∘ chartEnd` for a continuous
linear map `L` of norm `≤ 2` (`fiv5Out_eq_comp`; half sums/differences of the pair-0 members and the observed phases),
`chartEnd = chartPhi (σh)` (by `rfl`) is `C²` at points of `fiv5SE` (`contDiffAt_chartEnd_of_cf`), V8a-c bounds its diagonal
second variation by `N^b ‖ν‖²`, and polarization (V8b-c, `polar_C2`) gives `‖D² chartEnd‖ ≤ 4 N^b`. Hence
`‖D² fiv5Out‖ ≤ 8 N^b ≤ N^(b+3)`. Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV.FlowCDSplit

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG
open KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneV
open KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

theorem norm_half_add_le {X : ℝ} {a b : Pos d} (ha : ‖a‖ ≤ X) (hb : ‖b‖ ≤ X) : ‖(1 / 2 : ℝ) • (a + b)‖ ≤ 2 * X := by
  have h0 : 0 ≤ X := (norm_nonneg _).trans ha
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have := norm_add_le a b
  nlinarith

theorem norm_half_sub_le {X : ℝ} {a b : Pos d} (ha : ‖a‖ ≤ X) (hb : ‖b‖ ≤ X) : ‖(1 / 2 : ℝ) • (a - b)‖ ≤ 2 * X := by
  have h0 : 0 ≤ X := (norm_nonneg _).trans ha
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have := norm_sub_le a b
  nlinarith

/-- The output map is a fixed linear map (norm `≤ 2`) of the end configuration. -/
theorem fiv5Out_eq_comp {lam H : ℝ} {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2) :
    ∃ L : Config d (2 * n) →L[ℝ] Fiv5Out d k, ‖L‖ ≤ 2 ∧
      fiv5Out lam H hkn hk l σ ρ pr pat = L ∘ chartEnd lam H l σ ρ pr := by
  set j0 : Fin (2 * n) := finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)) with hj0
  set j1 : Fin (2 * n) := finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)) with hj1
  set P : Fin (2 * n) → Config d (2 * n) →L[ℝ] Pos d × Pos d := fun j =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) => Pos d × Pos d) j with hP
  set F1 := ContinuousLinearMap.fst ℝ (Pos d) (Pos d) with hF1
  set F2 := ContinuousLinearMap.snd ℝ (Pos d) (Pos d) with hF2
  set O : Config d (2 * n) →L[ℝ] (Fin (k - 2) → Pos d × Pos d) := ContinuousLinearMap.pi fun j : Fin (k - 2) =>
    P (finProdFinEquiv (pat j, (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin n))) with hO
  set L : Config d (2 * n) →L[ℝ] Fiv5Out d k :=
    ((((1 / 2 : ℝ) • (F1.comp (P j0) + F1.comp (P j1))).prod ((1 / 2 : ℝ) • (F2.comp (P j0) + F2.comp (P j1)))).prod
      (O.prod (((1 / 2 : ℝ) • (F2.comp (P j0) - F2.comp (P j1))).prod
        ((1 / 2 : ℝ) • (F1.comp (P j0) - F1.comp (P j1)))))) with hL
  have hLX : ∀ X : Config d (2 * n), L X =
      ((((1 / 2 : ℝ) • ((X j0).1 + (X j1).1)), ((1 / 2 : ℝ) • ((X j0).2 + (X j1).2))),
        (fun j : Fin (k - 2) => X (finProdFinEquiv (pat j, (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin n)))),
        (1 / 2 : ℝ) • ((X j0).2 - (X j1).2), (1 / 2 : ℝ) • ((X j0).1 - (X j1).1)) := fun X => rfl
  refine ⟨L, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun X => ?_, funext fun z => (hLX _).symm⟩
  have h1 : ∀ j, ‖(X j).1‖ ≤ ‖X‖ := fun j => (norm_fst_le _).trans (norm_le_pi_norm X j)
  have h2 : ∀ j, ‖(X j).2‖ ≤ ‖X‖ := fun j => (norm_snd_le _).trans (norm_le_pi_norm X j)
  have hX0 : 0 ≤ ‖X‖ := norm_nonneg _
  rw [hLX]
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨norm_half_add_le (h1 _) (h1 _), norm_half_add_le (h2 _) (h2 _)⟩,
    norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_,
      norm_prod_le_iff.2 ⟨norm_half_sub_le (h2 _) (h2 _), norm_half_sub_le (h1 _) (h1 _)⟩⟩⟩
  exact (norm_le_pi_norm X _).trans (by linarith)

/-- **[V8-c]** (`V8cP` of FLOWCD_D_SPLIT_v2, verbatim body) polynomial `D² fiv5Out` on the enlarged set. -/
theorem v8c_holds (d : ℕ) :
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ K' : Set (PairParam d), IsCompact K' →
  (∀ κ ∈ K', IsPairParamDomain 0 κ) → ∀ R : ℝ,
  ∃ b : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2),
    ∀ z ∈ fiv5SEc l σ ρ pr K' R,
      ‖iteratedFDeriv ℝ 2 (fiv5Out lam 1000 hkn hk l σ ρ pr pat) z‖ ≤ ((2 * n : ℕ) : ℝ) ^ b := by
  intro hd lam hlam k hk K' hK' hdom R
  obtain ⟨b, hb⟩ := v8ac_holds d hd hlam hK' hdom R
  obtain ⟨Cst, -, N₀, hM⟩ := chart_motion_E hd hlam hK' hdom R
  refine ⟨b + 3, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (N₀ + 1)] with n hn hn1
  intro hkn l _hl σ hσ ρ pr pat z hz
  have hn0 : 0 < n := by omega
  have hzE : z ∈ fiv5SE l σ ρ pr K' R := fiv5SEc_subset _ _ _ _ _ _ hz
  obtain ⟨-, -, -, hb0, hw, hne, -⟩ := id hzE
  obtain ⟨x, hx, -, -⟩ := hM n (by omega) hn0 k l σ ρ pr z hzE
  have hE := contDiffAt_chartEnd_of_cf hlam hn0 l hσ ρ pr hb0 hw hne hx
  have hX2 : (2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * n)
  have hX0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by linarith
  have hXb0 : 0 ≤ ((2 * n : ℕ) : ℝ) ^ b := by positivity
  have hD : ‖iteratedFDeriv ℝ 2 (chartEnd lam 1000 l σ ρ pr) z‖ ≤ 4 * ((2 * n : ℕ) : ℝ) ^ b :=
    polar_C2 hXb0 hE fun ν => hn l σ hσ ρ pr z hz ν
  obtain ⟨L, hL, hOut⟩ := fiv5Out_eq_comp (lam := lam) (H := 1000) hkn hk l σ ρ pr pat
  rw [hOut]
  refine (L.norm_iteratedFDeriv_comp_left hE le_rfl).trans ?_
  have h8 : (8 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [sq_nonneg (((2 * n : ℕ) : ℝ))]
  calc ‖L‖ * ‖iteratedFDeriv ℝ 2 (chartEnd lam 1000 l σ ρ pr) z‖ ≤ 2 * (4 * ((2 * n : ℕ) : ℝ) ^ b) :=
        mul_le_mul hL hD (norm_nonneg _) (by norm_num)
    _ = 8 * ((2 * n : ℕ) : ℝ) ^ b := by ring
    _ ≤ ((2 * n : ℕ) : ℝ) ^ (3 : ℝ) * ((2 * n : ℕ) : ℝ) ^ b := mul_le_mul_of_nonneg_right h8 hXb0
    _ = ((2 * n : ℕ) : ℝ) ^ (b + 3) := by rw [Real.rpow_add hX0]; ring

end KineticRiesz.Impl.LaneV.FlowCDSplit
