module

public import KineticRiesz.Impl.LaneT.LemEst.PairDer
public import KineticRiesz.Impl.LaneT.LemEst.FlowDer
public import KineticRiesz.Impl.LaneT.LemEst.ScoreDer
public import KineticRiesz.Impl.LaneJ.LemEst.PairKernelChi
public import KineticRiesz.Impl.LaneP.LemEst.LE10f
public import KineticRiesz.Frozen.LaneF.TransKernel
public import KineticRiesz.Frozen.LaneF.IsDyadicPartition

/-!
# lem:est LE-18d (helper S2, author T; reviewer QB): pointwise kernel bounds with all premises discharged

`compFlow_kernel_bounds` is the statement `Workers/T/notes/LE18d_STATEMENT.lean.txt` (sha256
940db422922ae58a1191a12ffc3dab80b595aba91eb33f3aada772260474a893, fit confirmed by A for LE-21).  At positivity points `z, z'` of
`μ_{i,t}, μ_{j,t}`, `t ∈ [0,T]`, `u ∈ [0, √b]`, `b ∈ (0, b_*]` it bounds `|transKernel|` and `‖∇_v transKernel‖`
(and gives differentiability in the first velocity) by `C b^{-a} (1 + u/b)^{0,1} (1_{D_u ≤ 2b} + M b^p) · (cut-score weight)`,
in the weight form `ι_z² + ι_{z'}²` (+ `ι_z² + ι_z³`) and in the `C_n` form `L²` (+ `L² + L³`), `L = 2 H log n`.
Provenance: A `LemEstTC2.compFlow_tc2` (supports, `M`), P `LE10f.{exists_gridW, compDens_transport}` (`n ω_j ≤ W`, transport of
positivity), J `PairKernelChi.pairKernel_pos_bound_chi` (17a-χ), T `PairDer.pairKernel_fderiv_bound` (17b),
`FlowDer.compFlow_vel_bounds` (17b-flow), `ScoreDer.compFlow_score_bounds` (17b-score).  The window `t + u ≤ T_*` is handled
by the choice of `b₀ = min (1/2) ((T_* - T)²)`; it is not a premise.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneT.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA

theorem kb_val {X C0 C g E I : ℝ} (hX : X ≤ C0 * g * E * I) (hC : C0 ≤ C) (hg : 0 ≤ g) (hE : 0 ≤ E)
    (hI : 0 ≤ I) : X ≤ C * g * E * I :=
  hX.trans (by gcongr)

theorem kb_der {X C1 W E P I gχ g1 cχ cG Cx Cv C : ℝ}
    (hX : X ≤ C1 * W * E * P * I * ((cχ * gχ) * (1 + Cx) + (cG * g1) * Cv))
    (hC1 : 0 ≤ C1) (hW : 0 ≤ W) (hE : 0 ≤ E) (hP : 0 ≤ P) (hI : 0 ≤ I) (hgχ : 0 ≤ gχ) (hg1 : 0 ≤ g1)
    (hcχ : 0 ≤ cχ) (hcG : 0 ≤ cG) (hCx : 0 ≤ Cx) (hCv : 0 ≤ Cv)
    (hC : C1 * W * (cχ * (1 + Cx) + cG * Cv) ≤ C) :
    X ≤ C * E * P * I * (gχ + g1) := by
  have key : (cχ * gχ) * (1 + Cx) + (cG * g1) * Cv ≤ (cχ * (1 + Cx) + cG * Cv) * (gχ + g1) := by
    have h1 : 0 ≤ cχ * (1 + Cx) * g1 := by positivity
    have h2 : 0 ≤ cG * Cv * gχ := by positivity
    nlinarith
  have hκ : 0 ≤ C1 * W * E * P * I := by positivity
  calc X ≤ C1 * W * E * P * I * ((cχ * gχ) * (1 + Cx) + (cG * g1) * Cv) := hX
    _ ≤ C1 * W * E * P * I * ((cχ * (1 + Cx) + cG * Cv) * (gχ + g1)) := mul_le_mul_of_nonneg_left key hκ
    _ = (C1 * W * (cχ * (1 + Cx) + cG * Cv)) * E * P * I * (gχ + g1) := by ring
    _ ≤ C * E * P * I * (gχ + g1) := by gcongr

theorem compFlow_kernel_bounds (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → b ≤ bst →
      ∀ u : ℝ, 0 ≤ u → u ≤ Real.sqrt b →
      ∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
        -- value, weight form
        (|transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u z z'| ≤
            C * (((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ j t 0 z'))⁻¹) ^ 2) * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ))) ∧
         -- value, C_n form
         |transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u z z'| ≤
            C * (2 * (H * Real.log (nG N))) ^ 2 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ)))) ∧
        -- derivative in the first velocity, weight form
        (DifferentiableAt ℝ (fun v => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v) z') z.2 ∧
          ‖fderiv ℝ (fun v => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v) z') z.2‖ ≤
            C * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + u / b) * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ))) * ((((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ j t 0 z'))⁻¹) ^ 2) + (((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ i t 0 z))⁻¹) ^ 3))) ∧
        -- derivative, C_n form
        ‖fderiv ℝ (fun v => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v) z') z.2‖ ≤
            C * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + u / b) * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ))) * ((2 * (H * Real.log (nG N))) ^ 2 + ((2 * (H * Real.log (nG N))) ^ 2 + (2 * (H * Real.log (nG N))) ^ 3)) := by
  intro Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨K, δ, Rb, M, B, e, N₁, hKc, hδ, hK1, -, hTC⟩ :=
    LemEstTC2.compFlow_tc2 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0
      f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨W, N₂, hW⟩ := KineticRiesz.Impl.LaneP.LemEst.exists_gridW (d := d) s q β η lam A A' A'' R θ
    nG side hgrid hgrid0
  obtain ⟨Cx, Cv, hCx, hCv, N₃, hFl⟩ := compFlow_vel_bounds d q s hd hs0 hs hq hp horb hextra β η lam A A'
    A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨cχ, cG, hcχ, hcG, N₄, hSc⟩ := compFlow_score_bounds d q s hd hs0 hs hq hp horb hextra β η lam A A'
    A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ h0 h1
  have hTT0 : 0 < Tst - T := by linarith
  refine ⟨0, min (1 / 2) ((Tst - T) ^ 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro H hH0 bst hbst hbb φ φfar hφ
  have hn1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le hn1
  obtain ⟨C1, hC1, hPD⟩ := pairKernel_fderiv_bound d q s hs0 hq hp K hKc δ hδ hφ1 hφ.2.1 Rb
  obtain ⟨C2, hC2, hPC⟩ := KineticRiesz.Impl.LaneJ.LemEst.PairChi.pairKernel_pos_bound_chi d q s hs0 hq hp K
    hKc δ hδ hφ1 hφ.2.1 Rb
  have hW0 : 0 ≤ max W 0 := le_max_right _ _
  refine ⟨C2 * cχ * max W 0 + C1 * max W 0 * (cχ * (1 + Cx) + cG * Cv), max M 0, by positivity,
    le_max_right _ _, max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro N hN Ψ hΨ i j hij t ht b hb hbbst u hu hub z z' hz hz'
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN4 : N₄ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, htT.1.trans htT.2⟩
  have hb2 : b ≤ 1 / 2 := hbbst.trans (hbb.trans (min_le_left _ _))
  have hsq : Real.sqrt b ≤ Tst - T :=
    Real.sqrt_le_iff.mpr ⟨hTT0.le, hbbst.trans (hbb.trans (min_le_right _ _))⟩
  have htu : t + u ≤ Tst := by linarith [ht.2, hub, hsq]
  have hτ : t + u ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1], htu⟩
  obtain ⟨Bk, Rk, hreg⟩ := hΨ.regular
  have hmeas : ∀ l, Measurable (compDens f₀ Ψ l (t + u)) := fun l =>
    (hreg l (t + u) hτ).1.continuous.measurable
  have hfM : ∀ l y, compDens f₀ Ψ l (t + u) y ≤ max M 0 := fun l y =>
    (((hTC N hN1 Ψ hΨ l).1 (t + u) hτ).2.1 y).trans (le_max_left _ _)
  have hfS : ∀ l y, compDens f₀ Ψ l (t + u) y ≠ 0 →
      y.1 ∈ K ∧ (∀ k, δ ≤ planeRadius q hq k y.1) ∧ ‖y.2‖ ≤ Rb := fun l y hy => by
    obtain ⟨hyK, hyR⟩ := ((hTC N hN1 Ψ hΨ l).1 (t + u) hτ).1 y hy
    exact ⟨hyK, (hK1 _ hyK).2, (norm_snd_le y).trans hyR⟩
  have hWN : ∀ l, ((nG N : ℕ) : ℝ) * gridWeight N (side N) l ≤ max W 0 := fun l =>
    (hW N hN2 l).trans (le_max_left _ _)
  have hwz : 0 < compDens f₀ Ψ i (t + u) (Ψ i t (t + u) z) := by
    rw [KineticRiesz.Impl.LaneP.LemEst.compDens_transport hΨ i htT hτ z]; exact hz
  have hwz' : 0 < compDens f₀ Ψ j (t + u) (Ψ j t (t + u) z') := by
    rw [KineticRiesz.Impl.LaneP.LemEst.compDens_transport hΨ j htT hτ z']; exact hz'
  have hhi : h (Ψ i (t + u) 0 (Ψ i t (t + u) z)) = h (Ψ i t 0 z) := by
    rw [show Ψ i (t + u) 0 (Ψ i t (t + u) z) = Ψ i t 0 z from
      congrFun (hΨ.flow_comp i t htT (t + u) hτ 0 h0m) z]
  have hhj : h (Ψ j (t + u) 0 (Ψ j t (t + u) z')) = h (Ψ j t 0 z') := by
    rw [show Ψ j (t + u) 0 (Ψ j t (t + u) z') = Ψ j t 0 z' from
      congrFun (hΨ.flow_comp j t htT (t + u) hτ 0 h0m) z']
  obtain ⟨⟨hvi1, hvi2⟩, DA, hDA, hdA1, hdA2⟩ := hSc N hN4 Ψ hΨ i (t + u) hτ H hH0
    (Ψ i t (t + u) z) hwz
  obtain ⟨⟨hvj1, hvj2⟩, -⟩ := hSc N hN4 Ψ hΨ j (t + u) hτ H hH0 (Ψ j t (t + u) z') hwz'
  rw [hhi] at hvi1 hvi2 hdA1
  rw [hhj] at hvj1 hvj2
  obtain ⟨DY, hDY, hDYx, hDYv⟩ := hFl N hN3 Ψ hΨ i t htT u hu htu z
  have hE : 0 ≤ b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) := Real.rpow_nonneg hb.le _
  have hInd : 0 ≤ ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) +
      max M 0 * b ^ (((d - q : ℕ) : ℝ))) := by
    refine add_nonneg (by split_ifs <;> norm_num) (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hb.le _))
  have hP : 0 ≤ 1 + u / b := by positivity
  have hι : 0 ≤ ((h (Ψ i t 0 z))⁻¹) ^ 2 := sq_nonneg _
  have hι' : 0 ≤ ((h (Ψ j t 0 z'))⁻¹) ^ 2 := sq_nonneg _
  have hι3 : 0 ≤ ((h (Ψ i t 0 z))⁻¹) ^ 3 := by
    have hz0 : 0 < h (Ψ i t 0 z) := by
      by_contra hneg
      have hle : h (Ψ i t 0 z) ≤ 0 := not_lt.mp hneg
      have := hbump.2.2.1 (Ψ i t 0 z)
      have hpos : 0 < compDens f₀ Ψ i t z := hz
      rw [show compDens f₀ Ψ i t z = f₀ (Ψ i t 0 z) from rfl, this] at hpos
      simp only [not_lt.mpr hle, ↓reduceIte] at hpos
      exact lt_irrefl _ hpos
    positivity
  have hL : 0 ≤ (2 * (H * Real.log (nG N))) ^ 2 := sq_nonneg _
  have hLn : 0 ≤ 2 * (H * Real.log (nG N)) := by
    have : 0 ≤ Real.log (nG N) := Real.log_natCast_nonneg _
    positivity
  have hker : ∀ Gc : ℝ,
      |χ (H * Real.log (nG N) * h (Ψ i t 0 z))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) ((Ψ i t (t + u) z).1, v)))
          (Ψ i t (t + u) z).2‖ ≤ Gc →
      |χ (H * Real.log (nG N) * h (Ψ j t 0 z'))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j (t + u) ((Ψ j t (t + u) z').1, v)))
          (Ψ j t (t + u) z').2‖ ≤ Gc →
      |transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u z z'| ≤
        C2 * Gc * max W 0 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) +
            max M 0 * b ^ (((d - q : ℕ) : ℝ))) := fun Gc hGi hGj =>
    hPC b hb hb2 f₀ h χ H N (side N) Ψ i j (t + u) (Ψ i t (t + u) z) (Ψ j t (t + u) z') (max M 0)
      (max W 0) Gc (le_max_right _ _) hWN hmeas hfM hfS (by rw [hhi]; exact hGi) (by rw [hhj]; exact hGj) hwz hwz'
  have hder : ∀ Gc G1 : ℝ, 0 ≤ Gc → 0 ≤ G1 →
      |χ (H * Real.log (nG N) * h (Ψ i t 0 z))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) ((Ψ i t (t + u) z).1, v)))
          (Ψ i t (t + u) z).2‖ ≤ Gc →
      |χ (H * Real.log (nG N) * h (Ψ j t 0 z'))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j (t + u) ((Ψ j t (t + u) z').1, v)))
          (Ψ j t (t + u) z').2‖ ≤ Gc →
      ‖DA‖ ≤ G1 →
      DifferentiableAt ℝ (fun v => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v) z') z.2 ∧
      ‖fderiv ℝ (fun v => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v) z') z.2‖ ≤
        C1 * max W 0 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + u / b) *
          ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) +
            max M 0 * b ^ (((d - q : ℕ) : ℝ))) * (Gc * (1 + Cx) + G1 * Cv) :=
    fun Gc G1 hG0 hG1 hGi hGj hDAb =>
    hPD b hb hb2 f₀ h χ H N (side N) Ψ i j t u z z' (max M 0) (max W 0) Gc G1 Cx Cv hu (le_max_right _ _)
      hG0 hG1 hCx hCv hWN hmeas hfM hfS hwz hwz' (by rw [hhi]; exact hGi) (by rw [hhj]; exact hGj) DA hDA hDAb DY hDY hDYx hDYv
  have hCa : C2 * cχ * max W 0 ≤
      C2 * cχ * max W 0 + C1 * max W 0 * (cχ * (1 + Cx) + cG * Cv) :=
    le_add_of_nonneg_right (by positivity)
  have hCb : C1 * max W 0 * (cχ * (1 + Cx) + cG * Cv) ≤
      C2 * cχ * max W 0 + C1 * max W 0 * (cχ * (1 + Cx) + cG * Cv) :=
    le_add_of_nonneg_left (by positivity)
  -- weight-form values
  have gw : cχ * ((h (Ψ i t 0 z))⁻¹) ^ 2 ≤ cχ * (((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ j t 0 z'))⁻¹) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hι') hcχ
  have gw' : cχ * ((h (Ψ j t 0 z'))⁻¹) ^ 2 ≤ cχ * (((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ j t 0 z'))⁻¹) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hι) hcχ
  have hGwi := hvi1.trans gw
  have hGwj := hvj1.trans gw'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have := hker _ hGwi hGwj
    exact kb_val (this.trans_eq (by ring)) hCa (add_nonneg hι hι') hE hInd
  · have := hker _ hvi2 hvj2
    exact kb_val (this.trans_eq (by ring)) hCa hL hE hInd
  · have := hder _ _ (by positivity) (by positivity) hGwi hGwj hdA1
    refine ⟨this.1, kb_der (gχ := ((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ j t 0 z'))⁻¹) ^ 2)
      (g1 := ((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ i t 0 z))⁻¹) ^ 3) this.2 hC1 hW0 hE hP hInd
      (add_nonneg hι hι') (add_nonneg hι hι3) hcχ hcG hCx hCv hCb⟩
  · have := hder _ _ (by positivity) (by positivity) hvi2 hvj2 hdA2
    exact kb_der (gχ := (2 * (H * Real.log (nG N))) ^ 2)
      (g1 := (2 * (H * Real.log (nG N))) ^ 2 + (2 * (H * Real.log (nG N))) ^ 3) this.2 hC1 hW0 hE hP hInd
      hL (add_nonneg hL (pow_nonneg hLn 3)) hcχ hcG hCx hCv hCb

end KineticRiesz.Impl.LaneT.LemEst
