module

public import KineticRiesz.Impl.LaneA.LemEstC2Field
public import KineticRiesz.Impl.LaneA.LemEstC2Step

/-!
# lem:est LE-9b, part 3 along the grid family (author A): uniform `C^{1,1}` of `Ψ_{i,t,0}` for `N ≥ N₀`

`compFlow_C11_ev`: for bump data there are constants `ℓ, M` (chosen before `N` and `Ψ`) and `N₀` such that for
`N ≥ N₀`, every comparison flow `Ψ`, every species `i` and `t ∈ [0, T_*]`: `Ψ_{i,t,0}` is `C¹`, `‖DΨ_{i,t,0}‖ ≤ ℓ`
and `DΨ_{i,t,0}` is `M`-Lipschitz. These are the uniform `L, M` of TC-2 (H) (9b-4).

Inputs (all staged): `ℓ = 2c` from `LemEstC1Ev.compFlow_C1_ev` (at `ε = 1/(2(c+1))`); the support radius `Rb` from
`LemEstCloseEv.compFlow_KRM_ev`; `∑ ω = 1` from `gridWeight_sum_ev`; `‖D(ζS_i)‖ ≤ Cs1`, `‖D²(ζS_i)‖ ≤ Cs2`
(`LemEstC2Field.cutoffSelf_iter_bound`, P-3); `H₁, H₂` of `f₀` (`bump_C2_bounds`).
Constants (PRD-67 P-2): `L = max 1 (Cs1 + H₁ ℓ c_R)`, `A₂ = Cs2 + H₂ ℓ² c_R`, `B₂ = H₁ c_R` (`c_R = fieldConst d s Rb`),
`τ` from `LemEstC2Step.exists_tau`, `M = 2 b K (2a)^K` of `LemEstC2Step.uniform_lip`. Per-`Ψ` constants
(`compFlow_C1`'s `M`, `IsCompFlow.regular`, `compForce_bound_lipschitz`) are used only qualitatively (`C¹`, `C²`,
the a-priori start of `absorb_iter`, the bound of `V r 0`) and never in `ℓ` or `M`.
Route: notes/LE9B_ROUTE.txt, UPDATE (R13).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstC2Ev

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- Norm of the phase-field derivative `p ↦ (v, DE(x) v_x)`. -/
theorem dv_norm_le {DE : Pos d →L[ℝ] Pos d} {C : ℝ} (hC : ‖DE‖ ≤ C) :
    ‖(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod (DE.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))‖
      ≤ max 1 C := by
  have hK0 : 0 ≤ max 1 C := le_trans zero_le_one (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun w => ?_
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · show ‖w.2‖ ≤ max 1 C * ‖w‖
    exact (norm_snd_le w).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · show ‖DE w.1‖ ≤ max 1 C * ‖w‖
    calc ‖DE w.1‖ ≤ ‖DE‖ * ‖w.1‖ := DE.le_opNorm _
      _ ≤ max 1 C * ‖w‖ := mul_le_mul (hC.trans (le_max_right _ _)) (norm_fst_le w) (norm_nonneg _) hK0

/-- Lipschitz constant of the phase-field derivative. -/
theorem dv_lip_le {DE DE' : Pos d →L[ℝ] Pos d} {K : ℝ} (hK : 0 ≤ K) {p p' : Phase d}
    (hl : ‖DE - DE'‖ ≤ K * ‖p.1 - p'.1‖) :
    ‖(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod (DE.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) -
      (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod (DE'.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))‖
      ≤ K * ‖p - p'‖ := by
  have hpp : ‖p.1 - p'.1‖ ≤ ‖p - p'‖ := by simpa using norm_fst_le (p - p')
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg _)) fun w => ?_
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · show ‖w.2 - w.2‖ ≤ K * ‖p - p'‖ * ‖w‖
    rw [sub_self, norm_zero]; positivity
  · show ‖DE w.1 - DE' w.1‖ ≤ K * ‖p - p'‖ * ‖w‖
    rw [← sub_apply]
    calc ‖(DE - DE') w.1‖ ≤ ‖DE - DE'‖ * ‖w.1‖ := (DE - DE').le_opNorm _
      _ ≤ (K * ‖p - p'‖) * ‖w‖ :=
          mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left hpp hK)) (norm_fst_le w) (norm_nonneg _)
            (mul_nonneg hK (norm_nonneg _))

/-- **LE-9b (3) along the grid family.** Uniform `C^{1,1}` of the backward comparison maps for `N ≥ N₀`, with
`ℓ, M` chosen before `N` and `Ψ`. -/
theorem compFlow_C11_ev (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {cb : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq cb h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (p : ℕ) (eo : ℝ)
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond p q s eo β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N) :
    ∃ ℓ M : ℝ, 0 ≤ ℓ ∧ 0 ≤ M ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst,
        ContDiff ℝ 1 (Ψ i t 0) ∧ (∀ z, ‖fderiv ℝ (Ψ i t 0) z‖ ≤ ℓ) ∧
        ∀ z z', ‖fderiv ℝ (Ψ i t 0) z - fderiv ℝ (Ψ i t 0) z'‖ ≤ M * ‖z - z'‖ := by
  have hd1 : 1 ≤ d := by omega
  have hsd1 : s + 1 < (d : ℝ) := by linarith
  have hf₀ : ∀ z, 0 ≤ f₀ z := Impl.LaneF.bump_nonneg hbump
  have hζ' := hζ
  obtain ⟨-, -, -, -, Φ, hΦ, -⟩ := hζ'
  obtain ⟨c, hc0, hC1⟩ := LemEstC1Ev.compFlow_C1_ev hd hs0 hsd hbump hTst hT hΦ hζ p eo β η lam A A' A''
    R θ nG side hgrid hgrid0
  have hε : (0 : ℝ) < 1 / (2 * (c + 1)) := by positivity
  have hcε : c * (1 / (2 * (c + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨N₁, hN₁⟩ := hC1 _ hε hcε
  obtain ⟨K, δ, Rb, Mb, N₂, -, -, -, hKRM⟩ := LemEstCloseEv.compFlow_KRM_ev hd hs0 hsd hbump hTst hT hζ p eo
    β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨hf2, H₁, H₂, hH₁0, hH₂0, hH₁, hH₂⟩ := LemEstC2Field.bump_C2_bounds hbump
  obtain ⟨Cs1, hCs10, hev1⟩ := LemEstC2Field.cutoffSelf_iter_bound hs0 hζ p eo β η lam A A' A'' R θ nG side
    hgrid 1
  obtain ⟨Cs2, hCs20, hev2⟩ := LemEstC2Field.cutoffSelf_iter_bound hs0 hζ p eo β η lam A A' A'' R θ nG side
    hgrid 2
  have hℓ0 : 0 ≤ 2 * c := by positivity
  have hfc : 0 ≤ fieldConst d s Rb := fieldConst_nonneg hsd1 Rb
  have hL0 : 0 ≤ max 1 (Cs1 + H₁ * (2 * c) * fieldConst d s Rb) := le_trans zero_le_one (le_max_left _ _)
  have hA₂0 : 0 ≤ Cs2 + H₂ * (2 * c) * (2 * c) * fieldConst d s Rb := by positivity
  have hB₂0 : 0 ≤ H₁ * fieldConst d s Rb := by positivity
  obtain ⟨τ, hτ, hsmall⟩ := LemEstC2Step.exists_tau hℓ0 hB₂0 hL0
  refine ⟨2 * c, 2 * ((2 * c) * (Cs2 + H₂ * (2 * c) * (2 * c) * fieldConst d s Rb) *
      Real.exp (max 1 (Cs1 + H₁ * (2 * c) * fieldConst d s Rb) * τ) ^ 2 *
      (τ * Real.exp (max 1 (Cs1 + H₁ * (2 * c) * fieldConst d s Rb) * τ))) * ⌈Tst / τ⌉₊ *
      (2 * Real.exp (max 1 (Cs1 + H₁ * (2 * c) * fieldConst d s Rb) * τ) ^ 2) ^ ⌈Tst / τ⌉₊,
    hℓ0, by positivity, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((((hev1.and hev2).and
    (LemEstCloseEv.gridWeight_sum_ev (fun hq => (hgrid hq).2) hgrid0)).and (eventually_ge_atTop N₁)).and
    (eventually_ge_atTop N₂))
  refine ⟨N₀, fun N hN Ψ hΨ => ?_⟩
  obtain ⟨⟨⟨⟨hS1, hS2⟩, hsum⟩, hN1⟩, hN2⟩ := hN₀ N hN
  have hW : ∑ j, |gridWeight N (side N) j| = 1 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => abs_of_nonneg ?_
    simp only [gridWeight]
    positivity
  obtain ⟨_, Mp, hC1p⟩ := LemEstFlowC1.compFlow_C1 hd1 hs0 hsd1 hf₀ hζ hΨ
  obtain ⟨_, Bf, hLB⟩ := LemEstForce.compForce_bound_lipschitz hd1 hs0 hsd1 hζ hΨ
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  have hGℓ : ∀ j, ∀ r ∈ Icc (0 : ℝ) Tst, ∀ z, ‖fderiv ℝ (Ψ j r 0) z‖ ≤ 2 * c := fun j r hr z => by
    have hl : LipschitzWith (2 * c).toNNReal (Ψ j r 0) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hℓ0]
      exact (hN₁ N hN1 Ψ hΨ j r hr x y).2
    exact (norm_fderiv_le_of_lipschitz ℝ hl).trans_eq (Real.coe_toNNReal _ hℓ0)
  have hGM : ∀ j, ∀ r ∈ Icc (0 : ℝ) Tst, ∀ z z',
      ‖fderiv ℝ (Ψ j r 0) z - fderiv ℝ (Ψ j r 0) z'‖ ≤ max Mp 0 * ‖z - z'‖ := fun j r hr z z' =>
    ((hC1p j r hr 0 h0T).2.2 z z').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  -- the mean field at time `r`, given a bound `X` of `Lip DΨ_{j,r,0}` for all species
  have hfield : ∀ r ∈ Icc (0 : ℝ) Tst, ∀ X : ℝ, 0 ≤ X →
      (∀ j z z', ‖fderiv ℝ (Ψ j r 0) z - fderiv ℝ (Ψ j r 0) z'‖ ≤ X * ‖z - z'‖) → ∀ x : Pos d,
      HasFDerivAt (compField s f₀ (gridWeight N (side N)) Ψ r)
        (fderiv ℝ (compField s f₀ (gridWeight N (side N)) Ψ r) x) x ∧
      ‖fderiv ℝ (compField s f₀ (gridWeight N (side N)) Ψ r) x‖ ≤ H₁ * (2 * c) * fieldConst d s Rb ∧
      ∀ x' : Pos d, ‖fderiv ℝ (compField s f₀ (gridWeight N (side N)) Ψ r) x -
          fderiv ℝ (compField s f₀ (gridWeight N (side N)) Ψ r) x'‖ ≤
        (H₂ * (2 * c) * (2 * c) + H₁ * X) * fieldConst d s Rb * ‖x - x'‖ := by
    intro r hr X hX0 hX x
    have hcf := LemEstC2Field.compField_C11_const hd1 hs0 hsd1 hf₀ (Ψ := Ψ) (u := r)
      (gridWeight N (side N)) (R := Rb) (B₁ := H₁ * (2 * c)) (B₂ := H₂ * (2 * c) * (2 * c) + H₁ * X)
      (fun j => (hreg j r hr).1) (fun j y hy => ((hKRM N hN2 Ψ hΨ j r hr).1 y hy).2)
      (fun j y => (LemEstC2Field.comp_C2_bounds hf2 hH₁ hH₂ (hC1p j r hr 0 h0T).1 hX0 (hGℓ j r hr)
        (hX j) y).1)
      (fun j y => (LemEstC2Field.comp_C2_bounds hf2 hH₁ hH₂ (hC1p j r hr 0 h0T).1 hX0 (hGℓ j r hr)
        (hX j) y).2) x
    rw [hW, one_mul, one_mul] at hcf
    obtain ⟨h1, h2, h3⟩ := hcf
    exact ⟨h1, h2, h3⟩
  have hsc : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => ζ y • selfForce s q hq N (side N i) y) := fun i =>
    LemEstForce.contDiff_cutoffSelf s q hq hζ N (side N i)
  have hs1 : ∀ i x, ‖fderiv ℝ (fun y => ζ y • selfForce s q hq N (side N i) y) x‖ ≤ Cs1 := fun i x => by
    have := hS1 i x
    rwa [norm_iteratedFDeriv_one] at this
  have hs2 : ∀ i x x', ‖fderiv ℝ (fun y => ζ y • selfForce s q hq N (side N i) y) x -
      fderiv ℝ (fun y => ζ y • selfForce s q hq N (side N i) y) x'‖ ≤ Cs2 * ‖x - x'‖ := fun i x x' => by
    have hdiff : Differentiable ℝ (fderiv ℝ (fun y => ζ y • selfForce s q hq N (side N i) y)) :=
      ((hsc i).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
    have hb : ∀ y, ‖fderiv ℝ (fderiv ℝ (fun y => ζ y • selfForce s q hq N (side N i) y)) y‖ ≤ Cs2 :=
      fun y => by
        have := hS2 i y
        rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hdiff y) (fun y _ => hb y)
      (mem_univ x') (mem_univ x)
  have hE : ∀ i, ∀ r ∈ Icc (0 : ℝ) Tst, ∀ x : Pos d,
      HasFDerivAt (fun y => ζ y • selfForce s q hq N (side N i) y +
          compField s f₀ (gridWeight N (side N)) Ψ r y)
        (fderiv ℝ (fun y => ζ y • selfForce s q hq N (side N i) y) x +
          fderiv ℝ (compField s f₀ (gridWeight N (side N)) Ψ r) x) x := fun i r hr x =>
    (((hsc i).differentiable (by simp)) x).hasFDerivAt.add
      (hfield r hr _ (le_max_right Mp 0) (fun j => hGM j r hr) x).1
  have key := LemEstC2Step.uniform_lip (κ := Fin (nG N)) (E := Phase d) (T := Tst)
    (Gm := fun i r => Ψ i r 0) (Z := Ψ)
    (V := fun i r p => (p.2, ζ p.1 • selfForce s q hq N (side N i) p.1 +
      compField s f₀ (gridWeight N (side N)) Ψ r p.1))
    (DV := fun i r p => (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
      ((fderiv ℝ (fun y => ζ y • selfForce s q hq N (side N i) y) p.1 +
        fderiv ℝ (compField s f₀ (gridWeight N (side N)) Ψ r) p.1).comp
        (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))))
    (Bv := max Bf 0) hτ hℓ0 hL0 hA₂0 hB₂0 (le_max_right _ _) hsmall
    (fun i t ht u hu => hΨ.flow_comp i t ht u hu 0 h0T)
    (fun i t ht z => by rw [hΨ.flow_id i t ht]; rfl)
    (fun i z t ht r hr => hΨ.flow_ode i z t ht r hr)
    (fun i r hr => (hC1p i r hr 0 h0T).1) hGℓ ⟨max Mp 0, hGM⟩
    (fun i r hr p => hasFDerivAt_snd.prodMk ((hE i r hr p.1).comp p hasFDerivAt_fst))
    (fun i r hr p => dv_norm_le ((norm_add_le _ _).trans (add_le_add (hs1 i p.1)
      (hfield r hr _ (le_max_right Mp 0) (fun j => hGM j r hr) p.1).2.1)))
    (fun i r hr => by
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · show ‖(0 : Phase d).2‖ ≤ max Bf 0
        simp
      · exact ((hLB i r hr).2 _).trans (le_max_left _ _))
    (fun r hr X hX0 hX i p p' => by
      refine dv_lip_le (by positivity) ?_
      have e : (fderiv ℝ (fun y => ζ y • selfForce s q hq N (side N i) y) p.1 +
            fderiv ℝ (compField s f₀ (gridWeight N (side N)) Ψ r) p.1) -
          (fderiv ℝ (fun y => ζ y • selfForce s q hq N (side N i) y) p'.1 +
            fderiv ℝ (compField s f₀ (gridWeight N (side N)) Ψ r) p'.1) =
          (fderiv ℝ (fun y => ζ y • selfForce s q hq N (side N i) y) p.1 -
            fderiv ℝ (fun y => ζ y • selfForce s q hq N (side N i) y) p'.1) +
          (fderiv ℝ (compField s f₀ (gridWeight N (side N)) Ψ r) p.1 -
            fderiv ℝ (compField s f₀ (gridWeight N (side N)) Ψ r) p'.1) := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 := hs2 i p.1 p'.1
      have h2 := (hfield r hr X hX0 hX p.1).2.2 p'.1
      have hn := norm_nonneg (p.1 - p'.1)
      nlinarith)
    (fun i z z' => by
      show fderiv ℝ (Ψ i 0 0) z = fderiv ℝ (Ψ i 0 0) z'
      rw [hΨ.flow_id i 0 h0T, fderiv_id, fderiv_id])
  exact fun i t ht => ⟨(hC1p i t ht 0 h0T).1, hGℓ i t ht, key i t ht⟩

end KineticRiesz.Impl.LaneA.LemEstC2Ev
