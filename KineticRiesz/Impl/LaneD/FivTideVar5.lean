module

public import KineticRiesz.Impl.LaneD.FivTideVar4
public import KineticRiesz.Impl.LaneD.FivTideVar3
public import KineticRiesz.Impl.LaneG.FailFiv5VarExport
public import KineticRiesz.Impl.LaneD.FivTideIntS

/-!
# th:failure (iv), Fiv5 node 5e-TIDE (FIV5_IFACES v3.1, l.6598-6645): `fiv5eTide`, UNCONDITIONAL

The statement is the v3.1 [5e-TIDE] block (db58df44), byte-copied by tools/gen_fiv5etide.py. Proof (G5): instantiate the
staged [CHART-VAR] `chart_var` (motion, barrier, C_l-variation and its chart derivatives), the I1-C2 window `Psi_window`,
the integrated barrier `Psi_logInt`, eq:tide `tide_pair` and the leading-term integrals `fiv5e_integrals_sigma`; per
instance apply `tide_geom` (G1) and `tide_endpoint` (G2-G4); the error terms are o(h²/N), o(h³/N) uniformly
(`tide_eta`, `tide_scalar`, powers N^{-973}, N^{-980}, N^{-997}, N^{-1000}). Consumed by F's [CHART-PKG] (ChartTideP).
Author D; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

theorem psi_fst_one {d : ℕ} (lam : ℝ) (N : ℕ) (κ : PairParam d) (t : ℝ) :
    (I1C2.Psi lam N κ t 1).1 = -(I1C2.Psi lam N κ t 0).1 := by
  simp [I1C2.Psi, pairConfig]

theorem grp_eq_iff {n : ℕ} (j : Fin (2 * n)) (l : Fin n) :
    (finProdFinEquiv.symm j).2 = l ↔
      j = finProdFinEquiv ((0 : Fin 2), l) ∨ j = finProdFinEquiv ((1 : Fin 2), l) := by
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  fin_cases a <;> simp

theorem chartK_smul_n {d : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (e : Pos d) (b u₀ : ℝ) (c : Pos d) {w : Pos d}
    (hw : w ≠ 0) :
    (chartK σ e b u₀ c w).1 • (if σ = 1 then pairNPlus 0 (chartK σ e b u₀ c w)
      else pairNMinus 0 (chartK σ e b u₀ c w)) = w := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h1 : (chartK σ e b u₀ c w).1 = ‖w‖ := rfl
  rcases hσ with rfl | rfl
  · rw [if_pos rfl, pairNPlus_chartK, h1, smul_smul, mul_inv_cancel₀ hn, one_smul]
  · rw [if_neg (by norm_num), pairNMinus_chartK, h1, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem tide_eta {c Ct a1 a2 a3 X Nn e s h ε3 : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X)
    (hQ : Ct * (2 * a1 * a2 + a2 ^ 2) ≤ ε3 / 3 * h) (ha3 : Ct * a3 ≤ ε3 / 3 * h)
    (hNe : 6 * Nn * e / s ^ 2 ≤ ε3 / 3 * h * X) :
    c * Ct * (2 * a1 * a2 + a2 ^ 2 + a3) * X + 6 * c * Nn * e / s ^ 2 ≤ ε3 * c * h * X := by
  have e1 : c * Ct * (2 * a1 * a2 + a2 ^ 2 + a3) * X = c * X * (Ct * (2 * a1 * a2 + a2 ^ 2) + Ct * a3) := by ring
  have e2 : 6 * c * Nn * e / s ^ 2 = c * (6 * Nn * e / s ^ 2) := by ring
  rw [e1, e2]
  have k1 : c * X * (Ct * (2 * a1 * a2 + a2 ^ 2) + Ct * a3) ≤ c * X * (ε3 / 3 * h + ε3 / 3 * h) :=
    mul_le_mul_of_nonneg_left (add_le_add hQ ha3) (mul_nonneg hc hX)
  have k2 : c * (6 * Nn * e / s ^ 2) ≤ c * (ε3 / 3 * h * X) := mul_le_mul_of_nonneg_left hNe hc
  nlinarith

theorem tide_scalar {lam N h X ε δ Cw1 Kb ε1 ε2 ε3 G η A0 : ℝ} (hlam : 0 < lam) (hN : 0 < N) (hh : 0 < h)
    (hX : 0 ≤ X) (hδ : 0 < δ) (hA0 : A0 = 28 * Cw1 / δ ^ 3 + 1)
    (hG : G = 2 * (lam / N) * (14 * (Cw1 * h) * X / δ ^ 3)) (hη : η ≤ ε3 * (lam / N) * h * X)
    (hε3 : ε3 ≤ ε / (3 * lam)) (hε31 : ε3 ≤ 1) (hε2 : 48 * A0 * Real.exp (Kb / 2) * ε2 ≤ ε / (3 * lam))
    (hε2n : 0 ≤ ε2) (hε1 : 28 * ε1 / δ ^ 3 ≤ ε / (3 * lam)) (hη0 : 0 ≤ η) :
    (2 * (G + η) * Real.exp (Kb / 2) * (24 * h * ε2) + η * h) + 2 * (lam / N) * h ^ 2 * (14 * ε1 * X / δ ^ 3) ≤
      ε * (h ^ 2 / N) * X := by
  set c := lam / N with hc
  have hc0 : 0 < c := by positivity
  have hex := Real.exp_pos (Kb / 2)
  have hGη : G + η ≤ c * h * X * A0 := by
    rw [hG, hA0]
    have : 2 * c * (14 * (Cw1 * h) * X / δ ^ 3) = c * h * X * (28 * Cw1 / δ ^ 3) := by ring
    rw [this]
    have : η ≤ c * h * X := hη.trans (by
      have := mul_nonneg (mul_nonneg hc0.le hh.le) hX
      nlinarith)
    nlinarith
  have hchx : 0 ≤ c * h ^ 2 * X := by positivity
  have t1 : 2 * (G + η) * Real.exp (Kb / 2) * (24 * h * ε2) ≤ c * h ^ 2 * X * (ε / (3 * lam)) := by
    have k : 2 * (G + η) * Real.exp (Kb / 2) * (24 * h * ε2) ≤
        2 * (c * h * X * A0) * Real.exp (Kb / 2) * (24 * h * ε2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGη (by norm_num)) hex.le)
        (by positivity)
    have e : 2 * (c * h * X * A0) * Real.exp (Kb / 2) * (24 * h * ε2) =
        c * h ^ 2 * X * (48 * A0 * Real.exp (Kb / 2) * ε2) := by ring
    rw [e] at k
    exact k.trans (mul_le_mul_of_nonneg_left hε2 hchx)
  have t2 : η * h ≤ c * h ^ 2 * X * (ε / (3 * lam)) := by
    have k : η * h ≤ ε3 * c * h * X * h := mul_le_mul_of_nonneg_right hη hh.le
    have e : ε3 * c * h * X * h = c * h ^ 2 * X * ε3 := by ring
    rw [e] at k
    exact k.trans (mul_le_mul_of_nonneg_left hε3 hchx)
  have t3 : 2 * c * h ^ 2 * (14 * ε1 * X / δ ^ 3) ≤ c * h ^ 2 * X * (ε / (3 * lam)) := by
    have e : 2 * c * h ^ 2 * (14 * ε1 * X / δ ^ 3) = c * h ^ 2 * X * (28 * ε1 / δ ^ 3) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hε1 hchx
  have hfin : c * h ^ 2 * X * (ε / (3 * lam)) * 3 = ε * (h ^ 2 / N) * X := by
    rw [hc]; field_simp
  linarith

theorem rpow_facts {N : ℝ} (hN : 0 < N) :
    N ^ (20 : ℝ) * N ^ (-1000 : ℝ) = N ^ (-980 : ℝ) ∧
    N * N ^ (20 : ℝ) * N ^ (-1000 : ℝ) * ((N ^ (-3 : ℝ)) ^ 2)⁻¹ = N ^ (-973 : ℝ) ∧
    N ^ (-1000 : ℝ) = N ^ (-997 : ℝ) * N ^ (-3 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_add hN]; norm_num
  · rw [← Real.rpow_natCast (N ^ (-3 : ℝ)) 2, ← Real.rpow_mul hN.le, ← Real.rpow_neg hN.le,
      show (-973 : ℝ) = 1 + 20 + -1000 + -(-3 * ((2 : ℕ) : ℝ)) by norm_num, Real.rpow_add hN, Real.rpow_add hN,
      Real.rpow_add hN, Real.rpow_one]
  · rw [← Real.rpow_add hN]; norm_num

theorem tide_consts {N h B C em R1 Cw1 δa : ℝ} (hN : 0 < N) (hh' : h = N ^ (-1000 : ℝ)) (hB' : B = N ^ (-3 : ℝ))
    (hem : em = C * N ^ (20 : ℝ) * h ^ 2) (E5 : C * N ^ (-980 : ℝ) ≤ 1)
    (E6 : (2 * R1 + 2 * Cw1 + 2) / 4 * N ^ (-997 : ℝ) ≤ 1) (E7 : (2 * R1 + Cw1 + 2) * N ^ (-1000 : ℝ) ≤ δa / 4)
    (hR10 : 0 ≤ R1) (hCw10 : 0 ≤ Cw1) (hC0 : 0 ≤ C) :
    0 < h ∧ 0 < B ∧ 0 ≤ em ∧ em = C * N ^ (-980 : ℝ) * h ∧ em ≤ h ∧
      2 * h * R1 + 2 * (Cw1 * h) + 2 * em ≤ 4 * B ∧ 2 * h * R1 + Cw1 * h + 2 * em ≤ δa / 4 ∧
      Cw1 * h + em ≤ δa / 4 ∧ 2 * h * R1 + Cw1 * h + 2 * em ≤ (2 * R1 + Cw1 + 2) * h ∧
      Cw1 * h + em ≤ (Cw1 + 1) * h := by
  obtain ⟨r1, -, r3⟩ := rpow_facts hN
  have hh : 0 < h := by rw [hh']; exact Real.rpow_pos_of_pos hN _
  have hB : 0 < B := by rw [hB']; exact Real.rpow_pos_of_pos hN _
  have hem' : em = C * N ^ (-980 : ℝ) * h := by rw [hem, ← r1, ← hh']; ring
  have hem0 : 0 ≤ em := by rw [hem]; positivity
  have hemh : em ≤ h := by rw [hem']; exact mul_le_of_le_one_left hh.le E5
  have hS : 2 * h * R1 + 2 * (Cw1 * h) + 2 * em ≤ 4 * B := by
    have k1 : (2 * R1 + 2 * Cw1 + 2) * h = 4 * ((2 * R1 + 2 * Cw1 + 2) / 4 * N ^ (-997 : ℝ)) * B := by
      rw [hh', r3, hB']; ring
    have k2 : 4 * ((2 * R1 + 2 * Cw1 + 2) / 4 * N ^ (-997 : ℝ)) * B ≤ 4 * 1 * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left E6 (by norm_num)) hB.le
    nlinarith
  have hah : (2 * R1 + Cw1 + 2) * h ≤ δa / 4 := by rw [hh']; exact E7
  have ha1b : 2 * h * R1 + Cw1 * h + 2 * em ≤ (2 * R1 + Cw1 + 2) * h := by nlinarith
  have ha2b : Cw1 * h + em ≤ (Cw1 + 1) * h := by nlinarith
  have ha2c : (Cw1 + 1) * h ≤ (2 * R1 + Cw1 + 2) * h := by nlinarith
  exact ⟨hh, hB, hem0, hem', hemh, hS, by linarith, by linarith, ha1b, ha2b⟩

theorem tide_eta_inst {N h B C Ct R1 Cw1 em ε3 lam X : ℝ} (hN : 0 < N) (hh : 0 < h) (hlam : 0 ≤ lam) (hX : 0 ≤ X)
    (hh' : h = N ^ (-1000 : ℝ)) (hB' : B = N ^ (-3 : ℝ)) (hem : em = C * N ^ (20 : ℝ) * h ^ 2)
    (hem' : em = C * N ^ (-980 : ℝ) * h) (hR10 : 0 ≤ R1) (hCw10 : 0 ≤ Cw1) (hCt0 : 0 ≤ Ct) (hC0 : 0 ≤ C)
    (hem0 : 0 ≤ em) (ha1b : 2 * h * R1 + Cw1 * h + 2 * em ≤ (2 * R1 + Cw1 + 2) * h)
    (ha2b : Cw1 * h + em ≤ (Cw1 + 1) * h)
    (E8 : Ct * (2 * (2 * R1 + Cw1 + 2) * (Cw1 + 1) + (Cw1 + 1) ^ 2) * N ^ (-1000 : ℝ) ≤ ε3 / 3)
    (E9 : Ct * C * N ^ (-980 : ℝ) ≤ ε3 / 3) (E10 : 6 / 16 * C * N ^ (-973 : ℝ) ≤ ε3 / 3) :
    lam / N * Ct * (2 * (2 * h * R1 + Cw1 * h + 2 * em) * (Cw1 * h + em) + (Cw1 * h + em) ^ 2 + em) * X +
        6 * (lam / N) * N * (C * N ^ (20 : ℝ) * h ^ 2 * X) / (4 * B) ^ 2 ≤ ε3 * (lam / N) * h * X ∧
      0 ≤ lam / N * Ct * (2 * (2 * h * R1 + Cw1 * h + 2 * em) * (Cw1 * h + em) + (Cw1 * h + em) ^ 2 + em) * X +
        6 * (lam / N) * N * (C * N ^ (20 : ℝ) * h ^ 2 * X) / (4 * B) ^ 2 := by
  obtain ⟨-, r2, -⟩ := rpow_facts hN
  have hQb : Ct * (2 * (2 * h * R1 + Cw1 * h + 2 * em) * (Cw1 * h + em) + (Cw1 * h + em) ^ 2) ≤ ε3 / 3 * h := by
    have p1 : 0 ≤ 2 * h * R1 + Cw1 * h + 2 * em := by positivity
    have p2 : 0 ≤ Cw1 * h + em := by positivity
    have k1 : 2 * (2 * h * R1 + Cw1 * h + 2 * em) * (Cw1 * h + em) + (Cw1 * h + em) ^ 2 ≤
        2 * ((2 * R1 + Cw1 + 2) * h) * ((Cw1 + 1) * h) + ((Cw1 + 1) * h) ^ 2 := by
      have q1 := mul_le_mul ha1b ha2b p2 (by positivity)
      have q2 := pow_le_pow_left₀ p2 ha2b 2
      nlinarith
    have k2 : Ct * (2 * ((2 * R1 + Cw1 + 2) * h) * ((Cw1 + 1) * h) + ((Cw1 + 1) * h) ^ 2) =
        Ct * (2 * (2 * R1 + Cw1 + 2) * (Cw1 + 1) + (Cw1 + 1) ^ 2) * N ^ (-1000 : ℝ) * h := by rw [← hh']; ring
    calc _ ≤ Ct * (2 * ((2 * R1 + Cw1 + 2) * h) * ((Cw1 + 1) * h) + ((Cw1 + 1) * h) ^ 2) :=
          mul_le_mul_of_nonneg_left k1 hCt0
      _ = _ := k2
      _ ≤ ε3 / 3 * h := mul_le_mul_of_nonneg_right E8 hh.le
  have ha3b : Ct * em ≤ ε3 / 3 * h := by
    rw [hem', show Ct * (C * N ^ (-980 : ℝ) * h) = Ct * C * N ^ (-980 : ℝ) * h by ring]
    exact mul_le_mul_of_nonneg_right E9 hh.le
  have hNeb : 6 * N * (C * N ^ (20 : ℝ) * h ^ 2 * X) / (4 * B) ^ 2 ≤ ε3 / 3 * h * X := by
    have e : 6 * N * (C * N ^ (20 : ℝ) * h ^ 2 * X) / (4 * B) ^ 2 =
        6 / 16 * C * (N * N ^ (20 : ℝ) * N ^ (-1000 : ℝ) * ((N ^ (-3 : ℝ)) ^ 2)⁻¹) * h * X := by
      rw [← hh', ← hB']; field_simp; ring
    rw [e, r2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right E10 hh.le) hX
  have hB : 0 < B := by rw [hB']; exact Real.rpow_pos_of_pos hN _
  refine ⟨tide_eta (c := lam / N) (Ct := Ct) (by positivity) hX hQb ha3b hNeb, by positivity⟩

theorem chart_V0 {d n : ℕ} (l : Fin n) (ξ : Pos d) {v : ℝ → Config d (2 * n)}
    (hv0 : v 0 = fun j : Fin (2 * n) => if (finProdFinEquiv.symm j).2 = l then ((ξ, 0) : Pos d × Pos d) else 0) :
    (∀ j, (v 0 j).1 = if j = finProdFinEquiv ((0 : Fin 2), l) ∨ j = finProdFinEquiv ((1 : Fin 2), l)
      then ξ else 0) ∧ ∀ j, (v 0 j).2 = 0 := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [hv0]; dsimp only
    by_cases hj : (finProdFinEquiv.symm j).2 = l
    · rw [if_pos hj, if_pos ((grp_eq_iff j l).1 hj)]
    · rw [if_neg hj, if_neg (fun h' => hj ((grp_eq_iff j l).2 h'))]; rfl
  · rw [hv0]; dsimp only
    split_ifs <;> rfl

theorem chart_IM {d : ℕ} {lam h ε2 : ℝ} {n : ℕ} (κ : PairParam d) (hh : 0 < h)
    (hl : h⁻¹ * ∫ t in (-h)..h, t ^ 2 * pairKappa 0 lam (2 * n) / ‖(I1C2.Psi lam (2 * n) κ t 0).1‖ ^ 2 ≤ ε2) :
    ∫ t in (-h)..h, t ^ 2 * (12 * (lam / ((2 * n : ℕ) : ℝ)) / ‖(I1C2.Psi lam (2 * n) κ t 0).1‖ ^ 2) ≤
      24 * h * ε2 := by
  rw [pairKappa_zero_eq] at hl
  have hl3 := (inv_mul_le_iff₀ hh).1 hl
  have e : (fun t => t ^ 2 * (12 * (lam / ((2 * n : ℕ) : ℝ)) / ‖(I1C2.Psi lam (2 * n) κ t 0).1‖ ^ 2)) =
      fun t => 24 * (t ^ 2 * (lam / (2 * ((2 * n : ℕ) : ℝ))) / ‖(I1C2.Psi lam (2 * n) κ t 0).1‖ ^ 2) := by
    funext t; ring
  rw [e, intervalIntegral.integral_const_mul]
  linarith

theorem chart_geo {d n : ℕ} (C P : Fin n → Pos d) (W : Fin n → ℝ → Config d 2) {x : ℝ → Config d (2 * n)}
    {h R1 Cw1 em B : ℝ} (i0 l : Fin n) (D : Pos d) (hDC : C i0 - C l = D) (y : ℝ → Pos d)
    (hy : ∀ t, (W i0 t 0).1 = y t) (hR : ∀ i, ‖C i‖ ≤ R1 ∧ ‖P i‖ ≤ R1)
    (hW : ∀ t ∈ Icc (-h) h, ∀ i a, ‖(W i t a).1‖ ≤ Cw1 * h) (hWneg : ∀ t, ∀ i, (W i t 1).1 = -(W i t 0).1)
    (hX : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (grpConfig C P W t j).1‖ ≤ em)
    (hsep8 : ∀ i j : Fin n, i ≠ j → 8 * B < ‖C i - C j‖) (hS : 2 * h * R1 + 2 * (Cw1 * h) + 2 * em ≤ 4 * B) :
    (∀ t ∈ Icc (-h) h, ‖(1 / 2 : ℝ) • ((x t (finProdFinEquiv ((0 : Fin 2), i0))).1 +
        (x t (finProdFinEquiv ((1 : Fin 2), i0))).1) - (x t (finProdFinEquiv ((0 : Fin 2), l))).1 - D‖ ≤
          2 * h * R1 + Cw1 * h + 2 * em) ∧
    (∀ t ∈ Icc (-h) h, ‖(1 / 2 : ℝ) • ((x t (finProdFinEquiv ((0 : Fin 2), i0))).1 +
        (x t (finProdFinEquiv ((1 : Fin 2), i0))).1) - (x t (finProdFinEquiv ((1 : Fin 2), l))).1 - D‖ ≤
          2 * h * R1 + Cw1 * h + 2 * em) ∧
    (∀ t ∈ Icc (-h) h, ‖(1 / 2 : ℝ) • ((x t (finProdFinEquiv ((0 : Fin 2), i0))).1 -
        (x t (finProdFinEquiv ((1 : Fin 2), i0))).1)‖ ≤ Cw1 * h + em) ∧
    (∀ t ∈ Icc (-h) h, ‖(1 / 2 : ℝ) • ((x t (finProdFinEquiv ((0 : Fin 2), i0))).1 -
        (x t (finProdFinEquiv ((1 : Fin 2), i0))).1) - y t‖ ≤ em) ∧
    (∀ t ∈ Icc (-h) h, ∀ j, j ≠ finProdFinEquiv ((0 : Fin 2), i0) → j ≠ finProdFinEquiv ((1 : Fin 2), i0) →
      4 * B ≤ ‖(x t (finProdFinEquiv ((0 : Fin 2), i0))).1 - (x t j).1‖ ∧
        4 * B ≤ ‖(x t (finProdFinEquiv ((1 : Fin 2), i0))).1 - (x t j).1‖) := by
  have hgeo := fun t (ht : t ∈ Icc (-h) h) =>
    tide_geom C P W (X := x t) (abs_le.2 ⟨ht.1, ht.2⟩) hR (hW t ht) (hWneg t) (hX t ht)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => (hgeo t ht).2.2.2 i0, fun t ht => ?_, fun t ht j hj0 hj1 => ?_⟩
  · have g := (hgeo t ht).2.1 0 i0 l; rwa [hDC] at g
  · have g := (hgeo t ht).2.1 1 i0 l; rwa [hDC] at g
  · have g := (hgeo t ht).2.2.1 i0; rwa [hy] at g
  · obtain ⟨⟨a', i'⟩, rfl⟩ := finProdFinEquiv.surjective j
    have hi' : i' ≠ i0 := by
      rintro rfl
      revert hj0 hj1
      revert a'
      rw [Fin.forall_fin_two]
      exact ⟨fun h' _ => h' rfl, fun _ h' => h' rfl⟩
    have hs8 := hsep8 i0 i' (Ne.symm hi')
    have g0 := (hgeo t ht).1 0 a' i0 i'
    have g1 := (hgeo t ht).1 1 a' i0 i'
    exact ⟨by linarith only [hS, hs8, g0], by linarith only [hS, hs8, g1]⟩

theorem chart_W {d n : ℕ} {lam h Cw : ℝ} {K : Set (PairParam d)} (κ0 : PairParam d) (hκ0 : κ0 ∈ K)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (hKo : ∀ j : Fin n, j.val ≠ 0 → (ρ j).2.2 ∈ K)
    (hwin : ∀ κ ∈ K, ∀ t, |t| ≤ h → ‖(I1C2.Psi lam (2 * n) κ t 0).1‖ ≤ Cw * h) (hh : 0 ≤ h) :
    (∀ t ∈ Icc (-h) h, ∀ κ ∈ K, ∀ a : Fin 2, ‖(I1C2.Psi lam (2 * n) κ t a).1‖ ≤ max Cw 0 * h) ∧
    (∀ t ∈ Icc (-h) h, ∀ i a, ‖((fun (i : Fin n) (t' : ℝ) =>
        if i.val = 0 then I1C2.Psi lam (2 * n) κ0 t' else I1C2.Psi lam (2 * n) (ρ i).2.2 t') i t a).1‖ ≤
          max Cw 0 * h) ∧
    (∀ t, ∀ i, ((fun (i : Fin n) (t' : ℝ) =>
        if i.val = 0 then I1C2.Psi lam (2 * n) κ0 t' else I1C2.Psi lam (2 * n) (ρ i).2.2 t') i t 1).1 =
      -((fun (i : Fin n) (t' : ℝ) =>
        if i.val = 0 then I1C2.Psi lam (2 * n) κ0 t' else I1C2.Psi lam (2 * n) (ρ i).2.2 t') i t 0).1) := by
  have hkey : ∀ t ∈ Icc (-h) h, ∀ κ ∈ K, ∀ a : Fin 2, ‖(I1C2.Psi lam (2 * n) κ t a).1‖ ≤ max Cw 0 * h := by
    intro t ht κ hκ
    have h1 := hwin κ hκ t (abs_le.2 ⟨ht.1, ht.2⟩)
    have h2 : Cw * h ≤ max Cw 0 * h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh
    rw [Fin.forall_fin_two]
    refine ⟨h1.trans h2, ?_⟩
    rw [psi_fst_one, norm_neg]; exact h1.trans h2
  refine ⟨hkey, fun t ht i a => ?_, fun t i => ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hkey t ht κ0 hκ0 a
    · exact hkey t ht _ (hKo i hi) a
  · dsimp only
    split_ifs <;> exact psi_fst_one _ _ _ _

theorem tide_eps {lam δa ε Cw Kb : ℝ} (hlam : 0 < lam) (hδa : 0 < δa) (hε : 0 < ε) :
    ∃ ε1 ε2 ε3 : ℝ, 0 < ε1 ∧ 0 < ε2 ∧ 0 < ε3 ∧ 28 * ε1 / δa ^ 3 ≤ ε / (3 * lam) ∧
      48 * (28 * max Cw 0 / δa ^ 3 + 1) * Real.exp (Kb / 2) * ε2 ≤ ε / (3 * lam) ∧
      ε3 ≤ ε / (3 * lam) ∧ ε3 ≤ 1 := by
  have hA : 0 < 28 * max Cw 0 / δa ^ 3 + 1 := by positivity
  refine ⟨ε * δa ^ 3 / (84 * lam), ε / (3 * lam * (48 * (28 * max Cw 0 / δa ^ 3 + 1) * Real.exp (Kb / 2))),
    min 1 (ε / (3 * lam)), by positivity, by positivity, lt_min one_pos (by positivity), ?_, ?_,
    min_le_right _ _, min_le_left _ _⟩
  · apply le_of_eq; field_simp; ring
  · apply le_of_eq; field_simp

/-- **5e-TIDE G5**, one instance: assembly of G1-G4 at fixed `n, l, σ, ρ, pr, z, ξ`. -/
theorem tide_at {d n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {lam δa ε C Kb Cw Ct R ε1 ε2 ε3 τ h : ℝ}
    {K : Set (PairParam d)} (hlam : 0 < lam) (hδa : 0 < δa) (hε : 0 < ε) (hC0 : 0 ≤ C) (hKb : 0 ≤ Kb)
    (hCt0 : 0 ≤ Ct) (hτ : 0 < τ) (hKdom : ∀ κ ∈ K, IsPairParamDomain 0 κ)
    (htp : ∀ (c : ℝ) (D D₁ D₂ Y y ξ : Pos d), δa ≤ ‖D‖ → ‖D‖ ≤ 2 * max R 0 → ‖D₁ - D‖ ≤ δa / 4 →
      ‖D₂ - D‖ ≤ δa / 4 → ‖Y‖ ≤ δa / 4 →
      ‖(-(c / 2)) • ((dkZero (D₁ + Y) ξ - dkZero (D₁ - Y) ξ) + (dkZero (D₂ + Y) ξ - dkZero (D₂ - Y) ξ)) -
          (-(2 * c)) • tideVec D y ξ‖ ≤
        |c| * Ct * ((‖D₁ - D‖ + ‖D₂ - D‖) * ‖Y‖ + ‖Y‖ ^ 2 + ‖Y - y‖) * ‖ξ‖)
    (hε1' : 28 * ε1 / δa ^ 3 ≤ ε / (3 * lam))
    (hε2' : 48 * (28 * max Cw 0 / δa ^ 3 + 1) * Real.exp (Kb / 2) * ε2 ≤ ε / (3 * lam)) (hε20 : 0 ≤ ε2)
    (hε3 : ε3 ≤ ε / (3 * lam)) (hε31 : ε3 ≤ 1)
    (hh' : h = ((2 * n : ℕ) : ℝ) ^ (-1000 : ℝ))
    (E5 : C * ((2 * n : ℕ) : ℝ) ^ (-980 : ℝ) ≤ 1)
    (E6 : (2 * max R 0 + 2 * max Cw 0 + 2) / 4 * ((2 * n : ℕ) : ℝ) ^ (-997 : ℝ) ≤ 1)
    (E7 : (2 * max R 0 + max Cw 0 + 2) * ((2 * n : ℕ) : ℝ) ^ (-1000 : ℝ) ≤ δa / 4)
    (E8 : Ct * (2 * (2 * max R 0 + max Cw 0 + 2) * (max Cw 0 + 1) + (max Cw 0 + 1) ^ 2) *
      ((2 * n : ℕ) : ℝ) ^ (-1000 : ℝ) ≤ ε3 / 3)
    (E9 : Ct * C * ((2 * n : ℕ) : ℝ) ^ (-980 : ℝ) ≤ ε3 / 3)
    (E10 : 6 / 16 * C * ((2 * n : ℕ) : ℝ) ^ (-973 : ℝ) ≤ ε3 / 3)
    (hwin : ∀ κ ∈ K, ∀ t, |t| ≤ h → ‖(I1C2.Psi lam (2 * n) κ t 0).1‖ ≤ Cw * h)
    (l : Fin n) (hl : k - 1 ≤ l.val) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k) (hz : z ∈ fiv5SIn hk l σ ρ pr K R δa) (ξ : Pos d)
    (κ0 : PairParam d) (hκ0def : κ0 = chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1)
    (hlog : h⁻¹ * ∫ t in (-h)..h, t ^ 2 * pairKappa 0 lam (2 * n) / ‖(I1C2.Psi lam (2 * n) κ0 t 0).1‖ ^ 2 ≤ ε2)
    (hI1 : ‖(h ^ 2)⁻¹ • (∫ t in (0 : ℝ)..h, σ • (I1C2.Psi lam (2 * n) κ0 (σ * t) 0).1) -
      (1 / 2 : ℝ) • (κ0.1 • (if σ = 1 then pairNPlus 0 κ0 else pairNMinus 0 κ0))‖ ≤ ε1)
    (hI2 : ‖(h ^ 3)⁻¹ • (∫ t in (0 : ℝ)..h, (h - t) • σ • (I1C2.Psi lam (2 * n) κ0 (σ * t) 0).1) -
      (1 / 6 : ℝ) • (κ0.1 • (if σ = 1 then pairNPlus 0 κ0 else pairNMinus 0 κ0))‖ ≤ ε1)
    (i0 : Fin n) (hi0 : i0.val = 0) {x v : ℝ → Config d (2 * n)}
    (hxNC : ∀ t ∈ Icc (-h) h, NoCollision (x t))
    (hmot : ∀ t ∈ Icc (-h) h, ∀ j : Fin (2 * n),
      ‖(x t j).1 - (grpConfig (chartC l ρ z) (chartP ρ z) (fun (i : Fin n) (t' : ℝ) =>
          if i.val = 0 then I1C2.Psi lam (2 * n) κ0 t' else I1C2.Psi lam (2 * n) (ρ i).2.2 t') t j).1‖ ≤
        C * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * t ^ 2)
    (hbar : ∀ t ∈ Icc (-h) h,
      0 < ‖(I1C2.Psi lam (2 * n) κ0 t 0).1‖ ∧
      t ^ 2 * (12 * (lam / ((2 * n : ℕ) : ℝ)) / ‖(I1C2.Psi lam (2 * n) κ0 t 0).1‖ ^ 2) ≤
        1 / 4 + Kb * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2 ∧
      ∀ u : Pos d,
        2 * ‖(lam / ((2 * n : ℕ) : ℝ)) • fderiv ℝ (rieszForce 0)
            ((x t (finProdFinEquiv ((0 : Fin 2), i0))).1 - (x t (finProdFinEquiv ((1 : Fin 2), i0))).1) u‖ ≤
          (12 * (lam / ((2 * n : ℕ) : ℝ)) / ‖(I1C2.Psi lam (2 * n) κ0 t 0).1‖ ^ 2) * ‖u‖)
    (hv0 : v 0 = fun j : Fin (2 * n) => if (finProdFinEquiv.symm j).2 = l then ((ξ, 0) : Pos d × Pos d) else 0)
    (hvd : ∀ t ∈ Icc (-h) h, HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t)) (Icc (-h) h) t)
    (hvE : ∀ t ∈ Icc (-h) h, ∀ j : Fin (2 * n),
      ‖(v t j).1 - (v 0 j).1‖ ≤ C * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * t ^ 2 * ‖ξ‖) :
    ‖(1 / 2 : ℝ) • ((v (σ * h) (finProdFinEquiv ((0 : Fin 2), i0))).2 -
          (v (σ * h) (finProdFinEquiv ((1 : Fin 2), i0))).2) +
        (lam * h ^ 2 / ((2 * n : ℕ) : ℝ)) • tideVec ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1 ξ‖ ≤
      ε * (h ^ 2 / ((2 * n : ℕ) : ℝ)) * ‖ξ‖ ∧
    ‖(1 / 2 : ℝ) • ((v (σ * h) (finProdFinEquiv ((0 : Fin 2), i0))).1 -
          (v (σ * h) (finProdFinEquiv ((1 : Fin 2), i0))).1) +
        (σ * lam * h ^ 3 / (3 * ((2 * n : ℕ) : ℝ))) • tideVec ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1 ξ‖ ≤
      ε * (h ^ 3 / ((2 * n : ℕ) : ℝ)) * ‖ξ‖ := by
  have hN : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  obtain ⟨hb, hsep8, hKo, -, -, -, hκ0, hDa, hDw⟩ := hz
  rw [← hκ0def] at hκ0
  obtain ⟨em, hem⟩ : ∃ em : ℝ, em = C * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * h ^ 2 := ⟨_, rfl⟩
  obtain ⟨hh, hB0, hem0, hem', -, hS, ha1δ, ha2δ, ha1b, ha2b⟩ :=
    tide_consts (B := sepB 3 (2 * n)) hN hh' rfl hem E5 E6 E7 (le_max_right _ _) (le_max_right _ _) hC0
  obtain ⟨hkey, hWb, hWneg⟩ := chart_W κ0 hκ0 ρ hKo hwin hh.le
  have hl0 : l ≠ i0 := by
    intro e; rw [e, hi0] at hl; omega
  have hCi0 : chartC l ρ z i0 = (z.1 ⟨0, by omega⟩).1 := by
    unfold chartC
    rw [dif_pos (by omega)]
    exact congrArg (fun q => (z.1 q).1) (Fin.ext hi0)
  have hCl : chartC l ρ z l = z.2.2 := by
    unfold chartC
    rw [dif_neg (by omega), if_pos rfl]
  have hDC : chartC l ρ z i0 - chartC l ρ z l = (z.1 ⟨0, by omega⟩).1 - z.2.2 := by rw [hCi0, hCl]
  have hRb : ∀ i, ‖chartC l ρ z i‖ ≤ max R 0 ∧ ‖chartP ρ z i‖ ≤ max R 0 := fun i =>
    ⟨(hb i).1.trans (le_max_left _ _), (hb i).2.trans (le_max_left _ _)⟩
  have hDR : ‖(z.1 ⟨0, by omega⟩).1 - z.2.2‖ ≤ 2 * max R 0 := by
    rw [← hDC]
    refine (norm_sub_le _ _).trans ?_
    linarith [(hRb i0).1, (hRb l).1]
  have hw : z.2.1 ≠ 0 := by
    intro h0; rw [h0, inner_zero_right, abs_zero] at hDw; linarith
  have hXb : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (grpConfig (chartC l ρ z) (chartP ρ z)
      (fun (i : Fin n) (t' : ℝ) =>
        if i.val = 0 then I1C2.Psi lam (2 * n) κ0 t' else I1C2.Psi lam (2 * n) (ρ i).2.2 t') t j).1‖ ≤ em :=
    fun t ht j => (hmot t ht j).trans (by
      rw [hem]; exact mul_le_mul_of_nonneg_left (sq_le_sq' ht.1 ht.2) (by positivity))
  obtain ⟨ga1, ga1', ga2, ga3, gsep⟩ := chart_geo (chartC l ρ z) (chartP ρ z)
    (fun (i : Fin n) (t' : ℝ) =>
      if i.val = 0 then I1C2.Psi lam (2 * n) κ0 t' else I1C2.Psi lam (2 * n) (ρ i).2.2 t') i0 l _ hDC
    (fun t => (I1C2.Psi lam (2 * n) κ0 t 0).1)
    (fun t => congrArg (fun q : Config d 2 => (q 0).1) (if_pos hi0)) hRb hWb hWneg hXb hsep8 hS
  obtain ⟨hV0, hV0'⟩ := chart_V0 l ξ hv0
  have hIM := chart_IM κ0 hh hlog
  have hkw : κ0.1 • (if σ = 1 then pairNPlus 0 κ0 else pairNMinus 0 κ0) = z.2.1 := by
    rw [hκ0def]; exact chartK_smul_n hσ _ _ _ _ hw
  rw [hkw] at hI1 hI2
  have h01 : finProdFinEquiv ((0 : Fin 2), i0) ≠ finProdFinEquiv ((1 : Fin 2), i0) :=
    finProdFinEquiv.injective.ne (by simp)
  have hll : finProdFinEquiv ((0 : Fin 2), l) ≠ finProdFinEquiv ((1 : Fin 2), l) :=
    finProdFinEquiv.injective.ne (by simp)
  have h00 : finProdFinEquiv ((0 : Fin 2), l) ≠ finProdFinEquiv ((0 : Fin 2), i0) :=
    finProdFinEquiv.injective.ne (by simp [hl0])
  have h01' : finProdFinEquiv ((0 : Fin 2), l) ≠ finProdFinEquiv ((1 : Fin 2), i0) :=
    finProdFinEquiv.injective.ne (by simp)
  have h10 : finProdFinEquiv ((1 : Fin 2), l) ≠ finProdFinEquiv ((0 : Fin 2), i0) :=
    finProdFinEquiv.injective.ne (by simp)
  have h11 : finProdFinEquiv ((1 : Fin 2), l) ≠ finProdFinEquiv ((1 : Fin 2), i0) :=
    finProdFinEquiv.injective.ne (by simp [hl0])
  have hE : ∀ t ∈ Icc (-h) h, ∀ j, ‖(v t j).1 - (v 0 j).1‖ ≤ C * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * h ^ 2 * ‖ξ‖ :=
    fun t ht j => (hvE t ht j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sq_le_sq' ht.1 ht.2) (by positivity)) (norm_nonneg _))
  have hyc : Continuous fun t => (I1C2.Psi lam (2 * n) κ0 t 0).1 :=
    I1C2.continuous_Psi_fst lam (2 * n) κ0 ((hKdom κ0 hκ0).2.2.1 rfl)
  obtain ⟨F1, F2⟩ := tide_endpoint (N := 2 * n) (h := h) (σ := σ) (Ct := Ct) (δ := δa) (R := 2 * max R 0)
    (a1 := 2 * h * max R 0 + max Cw 0 * h + 2 * em) (a2 := max Cw 0 * h + em) (a3 := em)
    (e := C * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * h ^ 2 * ‖ξ‖) (s := 4 * sepB 3 (2 * n)) (Kb := Kb) (τ := τ)
    (Cy := max Cw 0 * h) (ε1 := ε1) (IM := 24 * h * ε2)
    hlam.le hσ hh hKb hτ hCt0 (mul_pos four_pos hB0) hδa ξ ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1
    (fun t => (I1C2.Psi lam (2 * n) κ0 t 0).1)
    h01 hll h00 h01' h10 h11 htp hDa.le hDR hxNC hvd hV0 hV0' ga1 ga1' ha1δ ga2 ha2δ ga3 gsep hE
    (fun t ht => (hbar t ht).1) hyc (fun t ht => hkey t ht κ0 hκ0 0) (fun t ht => (hbar t ht).2.1)
    (fun t ht => (hbar t ht).2.2) hIM hI1 hI2 rfl rfl
  rw [pairVelCLM_apply] at F1
  rw [pairPosCLM_apply] at F2
  obtain ⟨hη, hη0⟩ := tide_eta_inst (B := sepB 3 (2 * n)) hN hh hlam.le (norm_nonneg ξ) hh' rfl hem hem'
    (le_max_right _ _) (le_max_right _ _) hCt0 hC0 hem0 ha1b ha2b E8 E9 E10
  have S := tide_scalar (Kb := Kb) (ε2 := ε2) (Cw1 := max Cw 0) (A0 := 28 * max Cw 0 / δa ^ 3 + 1)
    hlam hN hh (norm_nonneg ξ) hδa rfl rfl hη hε3 hε31 hε2' hε20 hε1' hη0
  refine ⟨F1.trans S, F2.trans ?_⟩
  have S2 := mul_le_mul_of_nonneg_left S hh.le
  have e1 : ∀ A T : ℝ, h * A + 2 * (lam / ((2 * n : ℕ) : ℝ)) * h ^ 3 * T =
      h * (A + 2 * (lam / ((2 * n : ℕ) : ℝ)) * h ^ 2 * T) := fun A T => by ring
  rw [e1, show ε * (h ^ 3 / ((2 * n : ℕ) : ℝ)) * ‖ξ‖ = h * (ε * (h ^ 2 / ((2 * n : ℕ) : ℝ)) * ‖ξ‖) by ring]
  exact S2


/-- **[5e-TIDE]** (FIV5_IFACES v3.1), unconditional. -/
theorem fiv5eTide (d : ℕ) :
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ K : Set (PairParam d), IsCompact K →
  (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ, 0 < δa → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2),
    ∀ z ∈ fiv5SIn hk l σ ρ pr K R δa, ∀ ξ : Pos d,
      ‖fderiv ℝ (fun z' : Fiv5In d k => (fiv5Out lam 1000 hkn hk l σ ρ pr pat z').2.2.1) z
            ((0 : Fin (k - 1) → Pos d × Pos d), (0 : Pos d), ξ) +
          (lam * stepH 1000 (2 * n) ^ 2 / ((2 * n : ℕ) : ℝ)) •
            tideVec ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1 ξ‖ ≤
        ε * (stepH 1000 (2 * n) ^ 2 / ((2 * n : ℕ) : ℝ)) * ‖ξ‖ ∧
      ‖fderiv ℝ (fun z' : Fiv5In d k => (fiv5Out lam 1000 hkn hk l σ ρ pr pat z').2.2.2) z
            ((0 : Fin (k - 1) → Pos d × Pos d), (0 : Pos d), ξ) +
          (σ * lam * stepH 1000 (2 * n) ^ 3 / (3 * ((2 * n : ℕ) : ℝ))) •
            tideVec ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1 ξ‖ ≤
        ε * (stepH 1000 (2 * n) ^ 3 / ((2 * n : ℕ) : ℝ)) * ‖ξ‖ := by
  intro hd lam hlam k hk K hK hKdom R δa hδa ε hε
  obtain ⟨C, Kb, hC0, hKb, hcv⟩ := chart_var d hd lam hlam k hk K hK hKdom R δa hδa
  obtain ⟨c₀, Cw, -, hwin⟩ := I1C2.Psi_window (d := d) (H := 1000) hlam (by norm_num) hK hKdom
  obtain ⟨Ct, hCt0, htp⟩ := tide_pair (E := Pos d) (R := 2 * max R 0) hδa
  obtain ⟨ε1, ε2, ε3, hε10, hε20, hε30, hε1', hε2', hε3, hε31⟩ := tide_eps (Cw := Cw) (Kb := Kb) hlam hδa hε
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n)) tendsto_id
  have hlog := I1C2.Psi_logInt (H := 1000) hlam hK hKdom ε2 hε20
  have hint := fiv5e_integrals_sigma d lam 1000 K hlam (by norm_num) hK hKdom ε1 hε10
  filter_upwards [hcv, h2n.eventually hwin, h2n.eventually hlog, h2n.eventually hint,
    eventually_two_mul_rpow_le (K := C) (by norm_num : (-980 : ℝ) < 0) one_pos,
    eventually_two_mul_rpow_le (K := (2 * max R 0 + 2 * max Cw 0 + 2) / 4) (by norm_num : (-997 : ℝ) < 0) one_pos,
    eventually_two_mul_rpow_le (K := 2 * max R 0 + max Cw 0 + 2) (by norm_num : (-1000 : ℝ) < 0)
      (by positivity : (0 : ℝ) < δa / 4),
    eventually_two_mul_rpow_le (K := Ct * (2 * (2 * max R 0 + max Cw 0 + 2) * (max Cw 0 + 1) + (max Cw 0 + 1) ^ 2))
      (by norm_num : (-1000 : ℝ) < 0) (by positivity : (0 : ℝ) < ε3 / 3),
    eventually_two_mul_rpow_le (K := Ct * C) (by norm_num : (-980 : ℝ) < 0) (by positivity : (0 : ℝ) < ε3 / 3),
    eventually_two_mul_rpow_le (K := 6 / 16 * C) (by norm_num : (-973 : ℝ) < 0)
      (by positivity : (0 : ℝ) < ε3 / 3)]
    with n hcvn hwinn hlogn hintn E5 E6 E7 E8 E9 E10
  intro hkn l hl σ hσ ρ pr pat z hz ξ
  obtain ⟨x, hxsol, -, hmot, ⟨τ, hτ, hbar⟩, hvar⟩ := hcvn hkn l hl σ hσ ρ pr pat z hz
  obtain ⟨v, hv0, hvd, hvE, hd1, hd2⟩ := hvar ξ
  rw [hd1, hd2]
  have hκ0 : chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1 ∈ K := hz.2.2.2.2.2.2.1
  exact tide_at hk hkn hlam hδa hε hC0 hKb hCt0 hτ hKdom htp hε1' hε2' hε20.le hε3 hε31 rfl E5 E6 E7 E8 E9 E10
    (fun κ hκ t ht => (hwinn κ hκ t ht).1) l hl σ hσ ρ pr z hz ξ _ rfl (hlogn _ hκ0) (hintn _ hκ0 σ hσ).1
    (hintn _ hκ0 σ hσ).2 ⟨0, by omega⟩ rfl hxsol.2.1 (fun t ht j => (hmot t ht j).1) hbar hv0 hvd
    (fun t ht j => (hvE t ht j).1)

end KineticRiesz.Impl.LaneD.Fiv5
