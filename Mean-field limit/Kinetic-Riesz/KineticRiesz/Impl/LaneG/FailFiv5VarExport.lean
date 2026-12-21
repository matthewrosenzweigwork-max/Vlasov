module

public import KineticRiesz.Impl.LaneG.FailFiv5VarBarrier
public import KineticRiesz.Impl.LaneG.FailFiv5VarE1

/-!
# th:failure (iv), Fiv5 5d: [CHART-VAR] (FIV5_IFACES v3.1, lane F)

Assembly of (1)-(2) `chart_motion`, (3) `chart_barrier`, (4) `chart_var_flow` and the chart E1 instance `chart_e1`
(per-group packages of lem:perturb P3 via `pairs_log_pkg`, `e1_twosided` with `r = B`).
Consumed by [CHART-PKG] (F) and [5e-TIDE] (D). Author F; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

theorem grpConfig_fst_sub_same {n : ℕ} (C P : Fin n → Pos d) (W : Fin n → ℝ → Config d 2) (t : ℝ)
    {j j' : Fin (2 * n)} (hg : Perturb.grpOf j' = Perturb.grpOf j) :
    (grpConfig C P W t j).1 - (grpConfig C P W t j').1 =
      (W (Perturb.grpOf j) t (finProdFinEquiv.symm j).1).1 - (W (Perturb.grpOf j) t (finProdFinEquiv.symm j').1).1 := by
  have hg' : (finProdFinEquiv.symm j').2 = (finProdFinEquiv.symm j).2 := hg
  simp only [grpConfig, hg', Perturb.grpOf]
  abel

theorem fst_ne_of_same_grp {n : ℕ} {j j' : Fin (2 * n)} (hjj : j' ≠ j) (hg : Perturb.grpOf j' = Perturb.grpOf j) :
    (finProdFinEquiv.symm j).1 ≠ (finProdFinEquiv.symm j').1 := by
  intro h
  apply hjj
  have : finProdFinEquiv.symm j' = finProdFinEquiv.symm j := Prod.ext h.symm hg
  exact finProdFinEquiv.symm.injective this

theorem sepB_inv_sq_le {N : ℕ} (hN : 1 ≤ N) : (sepB 3 N ^ 2)⁻¹ ≤ (N : ℝ) ^ (20 : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (sepB 3 N ^ 2)⁻¹ = (N : ℝ) ^ (6 : ℝ) := by
    unfold sepB
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le]
    norm_num
  rw [h1]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)


theorem norm_capRef (hd : 2 ≤ d) (σ : ℝ) : ‖capRef d σ‖ = 1 := by
  unfold capRef
  simp only [hd, ↓reduceDIte]
  split <;> simp

/-- **[CHART-VAR] (4), E1.** The `C_l`-variation stays within `C N²⁰ t² |ξ|` of the translation. -/
theorem chart_e1 {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)} (hK : IsCompact K)
    (hKdom : ∀ κ ∈ K, IsPairParamDomain 0 κ) (R : ℝ) {Cst : ℝ} (hCst : 0 < Cst) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ 2 * n → 0 < n → ∀ (k : ℕ) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
      (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (δa : ℝ) (z : Fiv5In d k),
      z ∈ fiv5SIn hk l σ ρ pr K R δa → ∀ x : ℝ → Config d (2 * n),
      IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) (chartZ lam l σ ρ pr z) x →
      (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), ∀ j,
          ‖(x t j).1 - (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t j).1‖ ≤
            Cst * t ^ 2 * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ)) →
      ∀ (ξ : Pos d) (v : ℝ → Config d (2 * n)), v 0 = zetaL l ξ →
      (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
          HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t))
            (Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))) t) →
      ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), ∀ j : Fin (2 * n),
        ‖(v t j).1 - (zetaL l ξ j).1‖ ≤ C * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * t ^ 2 * ‖ξ‖ ∧
        ‖(v t j).2‖ ≤ C * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * |t| * ‖ξ‖ := by
  obtain ⟨Kb, hKb, hP⟩ := Perturb.pairs_log_pkg (ρP := max R 1) (D := 3) hlam rfl hK hKdom
  obtain ⟨N₁, hN₁⟩ := hP Cst hCst
  set E := Real.exp (Kb / 2) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  obtain ⟨N₄, hN₄⟩ := Perturb.eventually_le_of_tendsto_zero (tendsto_lipL_zero (d := d))
    (ε := 1 / (24 * lam * E)) (by positivity)
  obtain ⟨N₅, hN₅⟩ := Perturb.eventually_le_of_tendsto_zero (tendsto_accelA_zero (d := d))
    (ε := 1 / Cst) (by positivity)
  refine ⟨12 * lam * E, by positivity, max 1 (max N₁ (max N₄ N₅)), ?_⟩
  intro n hn hn0 k hk l σ ρ pr δa z hz x hx hmot ξ v hv0 hv
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hnN₁, hnN₄, hnN₅⟩ := hn
  set h := stepH 1000 (2 * n) with hhdef
  set B := sepB 3 (2 * n) with hBdef
  have hB : 0 < B := Perturb.sepB_pos (by omega)
  have hh : 0 < h := Perturb.stepH_pos (by omega)
  set W := chartW lam σ ρ pr z with hWdef
  set g : ℝ → Config d (2 * n) := fun t => grpConfig (chartC l ρ z) (chartP ρ z) W t with hgdef
  have hpk := fun i => hN₁ (2 * n) hnN₁ (W i) (orbits_of_fiv5SIn hlam hn0 hKdom hz i)
  choose ρw τ₀ hτ₀ ρm hρm _hgo hρlow hρd hMt hsm hdisp using hpk
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  set ρmin := Finset.univ.inf' Finset.univ_nonempty ρm with hρmin_def
  have hρmin : 0 < ρmin := (Finset.lt_inf'_iff _).2 fun i _ => hρm i
  have hρ : ∀ i, ∀ t ∈ Icc (-h) h, ρmin ≤ ρw i t := fun i t ht =>
    (Finset.inf'_le _ (Finset.mem_univ i)).trans (hρlow i t ht)
  set a := Cst * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) with hadef
  have ha : 0 ≤ a := by positivity
  have hsg : ∀ t ∈ Icc (-h) h, ∀ j j', j' ≠ j → Perturb.grpOf j' = Perturb.grpOf j →
      ρw (Perturb.grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖ := fun t ht j j' hjj hg => by
    simp only [hgdef]
    rw [grpConfig_fst_sub_same _ _ _ _ hg]
    exact hρd _ t ht _ _ (fst_ne_of_same_grp hjj hg)
  have hgNC : ∀ t ∈ Icc (-h) h, IntNoColl (g t) := fun t ht j j' hjj hg he => by
    have h1 := hsg t ht j j' hjj hg
    rw [he, sub_self, norm_zero] at h1
    linarith [hρ (Perturb.grpOf j) t ht]
  have hxg : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2 := fun t ht j => by
    exact (hmot t ht j).trans_eq (by rw [hadef]; ring)
  have hsm' : ∀ i, ∀ t ∈ Icc (-h) h, 4 * (a * t ^ 2) ≤ ρw i t := fun i t ht => by
    have h1 := hsm i t ht
    simp only [accelA, ↓reduceIte] at h1
    have h0 : 0 ≤ a * t ^ 2 := by positivity
    have h2 : 2 * (Cst * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ)) * E * t ^ 2 = 2 * (a * t ^ 2) * E := by rw [hadef]; ring
    rw [h2] at h1
    nlinarith
  have hinv := sepB_inv_sq_le (N := 2 * n) (by omega)
  have hLT : 6 * lam * (B ^ 2)⁻¹ * h ^ 2 * E ≤ 1 / 4 := by
    have h4 := hN₄ (2 * n) hnN₄
    simp only [lipL, ↓reduceIte] at h4
    have hc : 0 < 24 * lam * E := by positivity
    rw [le_div_iff₀ hc] at h4
    have hh2 : 0 ≤ h ^ 2 := sq_nonneg _
    calc 6 * lam * (B ^ 2)⁻¹ * h ^ 2 * E ≤ 6 * lam * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * h ^ 2 * E := by gcongr
      _ = ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * h ^ 2 * (24 * lam * E) / 4 := by ring
      _ ≤ 1 / 4 := by linarith
  have hah : a * h ^ 2 ≤ B := by
    have h5 := hN₅ (2 * n) hnN₅
    simp only [accelA, ↓reduceIte] at h5
    rw [div_le_div_iff₀ hB hCst] at h5
    rw [hadef]; nlinarith
  have hsep : ∀ t ∈ Icc (-h) h, ∀ j j', Perturb.grpOf j' ≠ Perturb.grpOf j → B ≤ ‖(x t j).1 - (x t j').1‖ := by
    intro t ht j j' hg
    have hat : a * t ^ 2 ≤ B := by
      have : t ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
      nlinarith
    have hCC := hz.2.1 _ _ hg
    set i := Perturb.grpOf j
    set i' := Perturb.grpOf j'
    have hPi : ‖chartP ρ z i‖ ≤ max R 1 := (hz.1 i).2.trans (le_max_left _ _)
    have hPi' : ‖chartP ρ z i'‖ ≤ max R 1 := (hz.1 i').2.trans (le_max_left _ _)
    have hd1 := hdisp i (chartP ρ z i) hPi t ht (finProdFinEquiv.symm j).1
    have hd2 := hdisp i' (chartP ρ z i') hPi' t ht (finProdFinEquiv.symm j').1
    have he1 := hxg t ht j
    have he2 := hxg t ht j'
    have hgj : (g t j).1 = chartC l ρ z i + (t • chartP ρ z i + (W i t (finProdFinEquiv.symm j).1).1) := by
      simp only [hgdef, grpConfig, Perturb.grpOf, i]; abel
    have hgj' : (g t j').1 = chartC l ρ z i' + (t • chartP ρ z i' + (W i' t (finProdFinEquiv.symm j').1).1) := by
      simp only [hgdef, grpConfig, Perturb.grpOf, i']; abel
    rw [norm_sub_rev] at hCC
    have hid : chartC l ρ z i - chartC l ρ z i' = ((x t j).1 - (x t j').1) -
        ((x t j).1 - (g t j).1) + ((x t j').1 - (g t j').1) -
        (t • chartP ρ z i + (W i t (finProdFinEquiv.symm j).1).1) +
        (t • chartP ρ z i' + (W i' t (finProdFinEquiv.symm j').1).1) := by
      rw [hgj, hgj']; abel
    have hle : ‖chartC l ρ z i - chartC l ρ z i'‖ ≤ ‖(x t j).1 - (x t j').1‖ + a * t ^ 2 + a * t ^ 2 +
        sepB 3 (2 * n) / 2 + sepB 3 (2 * n) / 2 := by
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl he1)) he2)) hd1)) hd2
    linarith
  have hB2 := e1_twosided (h := h) (r := B) (K := Kb) hlam ha hB hKb hτ₀ hρmin hv0 hx.2.1 hgNC hv hρ hsg hxg
    hsm' hMt hLT hsep
  intro t ht j
  obtain ⟨h1, h2⟩ := hB2 t ht j
  have hξ := norm_nonneg ξ
  have hE0 : 0 ≤ E := by positivity
  constructor
  · refine h1.trans ?_
    calc 12 * lam * (B ^ 2)⁻¹ * ‖ξ‖ * E * t ^ 2 = 12 * lam * E * (B ^ 2)⁻¹ * t ^ 2 * ‖ξ‖ := by ring
      _ ≤ 12 * lam * E * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * t ^ 2 * ‖ξ‖ := by gcongr
  · refine h2.trans ?_
    calc 12 * lam * (B ^ 2)⁻¹ * ‖ξ‖ * E * |t| = 12 * lam * E * (B ^ 2)⁻¹ * |t| * ‖ξ‖ := by ring
      _ ≤ 12 * lam * E * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * |t| * ‖ξ‖ := by gcongr

/-- **[CHART-VAR]** (FIV5_IFACES v3.1, type generated by tools/gen_ChartVar.py from the published block, byte for byte). -/
theorem chart_var (d : ℕ) :
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ K : Set (PairParam d), IsCompact K →
  (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ, 0 < δa →
  ∃ C Kb : ℝ, 0 ≤ C ∧ 0 ≤ Kb ∧
  ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2),
    ∀ z ∈ fiv5SIn hk l σ ρ pr K R δa,
    ∃ x : ℝ → Config d (2 * n),
      IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) (chartZ lam l σ ρ pr z) x ∧
      (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
        exactFlowAt (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) t (chartZ lam l σ ρ pr z) = x t) ∧
      (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), ∀ j : Fin (2 * n),
        ‖(x t j).1 - (grpConfig (chartC l ρ z) (chartP ρ z) (fun (i : Fin n) (t' : ℝ) =>
            if i.val = 0 then I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t'
            else I1C2.Psi lam (2 * n) (ρ i).2.2 t') t j).1‖ ≤ C * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * t ^ 2 ∧
        ‖(x t j).2 - (grpConfig (chartC l ρ z) (chartP ρ z) (fun (i : Fin n) (t' : ℝ) =>
            if i.val = 0 then I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t'
            else I1C2.Psi lam (2 * n) (ρ i).2.2 t') t j).2‖ ≤ C * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * |t|) ∧
      (∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
        0 < ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖ ∧
        t ^ 2 * (12 * (lam / ((2 * n : ℕ) : ℝ)) /
            ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖ ^ 2) ≤
          1 / 4 + Kb * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2 ∧
        ∀ u : Pos d,
          2 * ‖(lam / ((2 * n : ℕ) : ℝ)) • fderiv ℝ (rieszForce 0)
              ((x t (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1 -
                (x t (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1) u‖ ≤
            (12 * (lam / ((2 * n : ℕ) : ℝ)) /
              ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖ ^ 2) * ‖u‖) ∧
      ∀ ξ : Pos d, ∃ v : ℝ → Config d (2 * n),
        v 0 = (fun j : Fin (2 * n) => if (finProdFinEquiv.symm j).2 = l then ((ξ, 0) : Pos d × Pos d) else 0) ∧
        (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
          HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t))
            (Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))) t) ∧
        (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), ∀ j : Fin (2 * n),
          ‖(v t j).1 - (v 0 j).1‖ ≤ C * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * t ^ 2 * ‖ξ‖ ∧
          ‖(v t j).2‖ ≤ C * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * |t| * ‖ξ‖) ∧
        fderiv ℝ (fun z' : Fiv5In d k => (fiv5Out lam 1000 hkn hk l σ ρ pr pat z').2.2.1) z
            ((0 : Fin (k - 1) → Pos d × Pos d), (0 : Pos d), ξ) =
          (1 / 2 : ℝ) • ((v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2 -
            (v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2) ∧
        fderiv ℝ (fun z' : Fiv5In d k => (fiv5Out lam 1000 hkn hk l σ ρ pr pat z').2.2.2) z
            ((0 : Fin (k - 1) → Pos d × Pos d), (0 : Pos d), ξ) =
          (1 / 2 : ℝ) • ((v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1 -
            (v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1) := by
  intro hd lam hlam k hk K hK hKdom R δa _hδa
  obtain ⟨Cst, hCst, N₀, hM⟩ := chart_motion hd hlam hK hKdom R
  obtain ⟨Kb, hKb, N₁, hBar⟩ := chart_barrier hlam hK hKdom R hCst
  obtain ⟨C₁, hC₁, N₂, hE1⟩ := chart_e1 hlam hK hKdom R hCst
  refine ⟨max Cst C₁, Kb, le_max_of_le_left hCst.le, hKb, ?_⟩
  filter_upwards [eventually_ge_atTop (N₀ + N₁ + N₂ + 1)] with n hn
  intro hkn l hl σ hσ ρ pr pat z hz
  have hn0 : 0 < n := by omega
  obtain ⟨x, hx, -, hmot⟩ := hM n (by omega) hn0 k hk l σ ρ pr δa z hz
  have hh : 0 ≤ stepH 1000 (2 * n) := (Perturb.stepH_pos (by omega)).le
  have hN20 : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) := by positivity
  have hCm : Cst ≤ max Cst C₁ := le_max_left _ _
  have hCm' : C₁ ≤ max Cst C₁ := le_max_right _ _
  refine ⟨x, hx, fun t ht => exactFlowAt_eq_of_icc le_rfl hh hx ht, fun t ht j => ?_,
    hBar n (by omega) hn0 k hk l σ ρ pr δa z hz x (fun t ht j => (hmot t ht j).1), fun ξ => ?_⟩
  · obtain ⟨h1, h2⟩ := hmot t ht j
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hta : 0 ≤ |t| := abs_nonneg t
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · calc Cst * t ^ 2 * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) = Cst * (((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * t ^ 2) := by ring
        _ ≤ max Cst C₁ * (((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * t ^ 2) := by gcongr
        _ = _ := by ring
    · calc Cst * |t| * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) = Cst * (((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * |t|) := by ring
        _ ≤ max Cst C₁ * (((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * |t|) := by gcongr
        _ = _ := by ring
  · have hκ := hz.2.2.2.2.2.2.1
    have hb : 0 < pr.1 := (hKdom _ hκ).2.2.1 rfl
    have hcap := hz.2.2.2.2.2.1
    have he1 := norm_capRef hd σ
    have hw : z.2.1 ≠ 0 := by
      intro h0
      rw [h0] at hcap
      simp only [norm_zero, inv_zero, smul_zero, zero_sub, norm_neg] at hcap
      linarith
    have hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0 := by
      intro h0
      have h3 : ‖z.2.1‖⁻¹ • z.2.1 - capRef d σ = (-2 : ℝ) • capRef d σ := by
        rw [eq_neg_of_add_eq_zero_left h0]; module
      rw [h3, norm_smul, he1] at hcap
      norm_num at hcap
    obtain ⟨v, hv0, hv, hd1, hd2⟩ := chart_var_flow hlam hkn hk l hl hσ ρ pr pat hb hw hne hx ξ
    refine ⟨v, hv0, hv, fun t ht j => ?_, hd1, hd2⟩
    obtain ⟨h1, h2⟩ := hE1 n (by omega) hn0 k hk l σ ρ pr δa z hz x hx (fun t ht j => (hmot t ht j).1) ξ v hv0 hv
      t ht j
    rw [hv0]
    have hξ := norm_nonneg ξ
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hta : 0 ≤ |t| := abs_nonneg t
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · calc C₁ * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * t ^ 2 * ‖ξ‖ = C₁ * (((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * t ^ 2 * ‖ξ‖) := by
            ring
        _ ≤ max Cst C₁ * (((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * t ^ 2 * ‖ξ‖) := by gcongr
        _ = _ := by ring
    · calc C₁ * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * |t| * ‖ξ‖ = C₁ * (((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * |t| * ‖ξ‖) := by
            ring
        _ ≤ max Cst C₁ * (((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * |t| * ‖ξ‖) := by gcongr
        _ = _ := by ring

end KineticRiesz.Impl.LaneG.FailEnt
