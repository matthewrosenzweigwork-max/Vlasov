module

public import KineticRiesz.Impl.LaneG.FailFiv5VarFlow
public import KineticRiesz.Impl.LaneG.FailFlowE1Inst

/-!
# th:failure (iv), Fiv5 5d, [CHART-VAR] part (4): E1 for the `C_l` direction (lane F)

The isolated `C_l`-variation is the constant translation `ζ = zetaL l ξ` (it solves the isolated variational
equation because `intField` sees only differences inside a group). The staged E1 comparison `var1_bound_logcrude`
with `c = 0` (no internal crude term: `ζ` has no internal differences) and `Z₁ = ‖ξ‖` gives
`|v - ζ| ≤ 12 λ r⁻² e^{K/2} |ξ| t²`, `|v̇| ≤ 12 λ r⁻² e^{K/2} |ξ| t` on `[0, T]` (source l.6540-6567).
Negative times: time reversal `t ↦ -t` with velocity reversal `revC` (`fderiv_odeField_revC`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.Perturb

variable {d : ℕ}

theorem zetaL_snd {n : ℕ} (l : Fin n) (ξ : Pos d) (j : Fin (2 * n)) : (zetaL l ξ j).2 = 0 := by
  unfold zetaL; split <;> rfl

theorem zetaL_fst_norm_le {n : ℕ} (l : Fin n) (ξ : Pos d) (j : Fin (2 * n)) : ‖(zetaL l ξ j).1‖ ≤ ‖ξ‖ := by
  unfold zetaL; split
  · exact le_rfl
  · simp

theorem zetaL_fst_sub {n : ℕ} (l : Fin n) (ξ : Pos d) {j j' : Fin (2 * n)} (h : grpOf j' = grpOf j) :
    (zetaL l ξ j).1 - (zetaL l ξ j').1 = 0 := by
  have h' : (finProdFinEquiv.symm j').2 = (finProdFinEquiv.symm j).2 := h
  simp only [zetaL, h', sub_self]

theorem fderiv_intField_zetaL {n : ℕ} (lam : ℝ) {G : Config d (2 * n)} (hG : IntNoColl G) (l : Fin n)
    (ξ : Pos d) : fderiv ℝ (intField 0 lam) G (zetaL l ξ) = 0 := by
  funext j
  rw [fderiv_intField_apply 0 lam hG, zetaL_snd]
  have hs : ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
      fderiv ℝ (rieszForce 0) ((G j).1 - (G j').1) ((zetaL l ξ j).1 - (zetaL l ξ j').1) = 0 := by
    refine Finset.sum_eq_zero fun j' hj' => ?_
    rw [zetaL_fst_sub l ξ (Finset.mem_filter.1 hj').2.2, map_zero]
  rw [hs, smul_zero]
  rfl

/-- E1 for the `C_l` direction on `[0, T]`. -/
theorem e1_transl {n : ℕ} {lam T a r K ρmin : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) (hr : 0 < r) (hK : 0 ≤ K)
    {τ₀ : Fin n → ℝ} (hτ₀ : ∀ i, 0 < τ₀ i) (hρmin : 0 < ρmin) {l : Fin n} {ξ : Pos d}
    {x g v : ℝ → Config d (2 * n)} (hv0 : v 0 = zetaL l ξ)
    (hxNC : ∀ t ∈ Icc 0 T, NoCollision (x t)) (hgNC : ∀ t ∈ Icc 0 T, IntNoColl (g t))
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t)) (Icc 0 T) t)
    {ρ : Fin n → ℝ → ℝ} (hρ : ∀ i, ∀ t ∈ Icc 0 T, ρmin ≤ ρ i t)
    (hsg : ∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j → ρ (grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖)
    (hxg : ∀ t ∈ Icc 0 T, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2)
    (hsm : ∀ i, ∀ t ∈ Icc 0 T, 4 * (a * t ^ 2) ≤ ρ i t)
    (hMt : ∀ i, ∀ t ∈ Icc 0 T, t ^ 2 * Mint 0 lam 2 (2 * n) (ρ i t) ≤
      1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2)
    (hLT : 6 * lam * (r ^ 2)⁻¹ * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4)
    (hsep : ∀ t ∈ Icc 0 T, ∀ j j', grpOf j' ≠ grpOf j → r ≤ ‖(x t j).1 - (x t j').1‖) :
    ∀ t ∈ Icc 0 T, ∀ j,
      ‖(v t j).1 - (zetaL l ξ j).1‖ ≤ 12 * lam * (r ^ 2)⁻¹ * ‖ξ‖ * Real.exp (K / 2) * t ^ 2 ∧
      ‖(v t j).2‖ ≤ 12 * lam * (r ^ 2)⁻¹ * ‖ξ‖ * Real.exp (K / 2) * t := by
  obtain ⟨C₀, -, hC⟩ := var1_bound_logcrude (d := d)
  have hζ : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun _ : ℝ => zetaL (d := d) l ξ)
      (fderiv ℝ (intField 0 lam) (g t) ((fun _ : ℝ => zetaL (d := d) l ξ) t)) (Icc 0 T) t := fun t ht => by
    rw [fderiv_intField_zetaL lam (hgNC t ht)]
    exact hasDerivWithinAt_const t _ _
  have hB := hC (m := 2) (n := n) (lam := lam) (T := T) (a := a) (c := 0) (Nn := 0) (r := r) (Z₁ := ‖ξ‖)
    (K := K) (ρmin := ρmin) hlam ha le_rfl hr (norm_nonneg _) hK hτ₀ hρmin (x := x) (g := g) (ξ := v)
    (ζ := fun _ => zetaL l ξ) hv0 hxNC hgNC hv hζ hρ hsg hxg hsm hMt hLT
    (fun t _ j j' _ hg => by rw [zetaL_fst_sub l ξ hg, norm_zero]; simp)
    hsep (fun t _ k => zetaL_fst_norm_le l ξ k)
  intro t ht j
  obtain ⟨h1, h2⟩ := hB t ht j
  have he : 2 * (C₀ * 0 * 0 ^ 2 * a * (1 + K) + 6 * lam * (r ^ 2)⁻¹ * ‖ξ‖) * Real.exp (K / 2) =
      12 * lam * (r ^ 2)⁻¹ * ‖ξ‖ * Real.exp (K / 2) := by ring
  rw [he] at h1 h2
  rw [zetaL_snd, sub_zero] at h2
  exact ⟨h1, h2⟩

theorem noCollision_revC {N : ℕ} {X : Config d N} (hX : NoCollision X) : NoCollision (revC X) := hX

/-- The first variation commutes with velocity reversal. -/
theorem fderiv_odeField_revC {N : ℕ} (lam : ℝ) {X : Config d N} (hX : NoCollision X) (U : Config d N) :
    fderiv ℝ (odeField 0 lam) (revC X) (revC U) = revC (-(fderiv ℝ (odeField 0 lam) X U)) := by
  funext j
  rw [fderiv_odeField_apply 0 lam (noCollision_revC hX)]
  simp only [revC, Pi.neg_apply]
  rw [fderiv_odeField_apply 0 lam hX]
  simp

/-- Reversal of the variational equation. -/
theorem hasDerivWithinAt_rev_var {N : ℕ} (lam : ℝ) {h : ℝ} {x v : ℝ → Config d N}
    (hxNC : ∀ t ∈ Icc (-h) h, NoCollision (x t))
    (hv : ∀ t ∈ Icc (-h) h, HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t)) (Icc (-h) h) t) :
    ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun t => revC (v (-t)))
      (fderiv ℝ (odeField 0 lam) (revC (x (-t))) (revC (v (-t)))) (Icc 0 h) t := by
  intro t ht
  have hmaps : MapsTo (fun t : ℝ => -t) (Icc 0 h) (Icc (-h) h) :=
    fun u hu => ⟨by simp only; linarith [hu.1, hu.2], by simp only; linarith [hu.1, hu.2]⟩
  have hmt : -t ∈ Icc (-h) h := hmaps ht
  have hneg : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Icc 0 h) t := (hasDerivAt_neg t).hasDerivWithinAt
  have h1 := (hv (-t) hmt).scomp t hneg hmaps
  have h2 := (revCLM d N).hasFDerivAt.comp_hasDerivWithinAt t h1
  rw [fderiv_odeField_revC lam (hxNC (-t) hmt)]
  rw [revCLM_apply, neg_one_smul] at h2
  exact h2

theorem revC_zetaL {n : ℕ} (l : Fin n) (ξ : Pos d) : revC (zetaL l ξ) = zetaL l ξ := by
  funext j; unfold revC zetaL; split <;> simp

/-- E1 for the `C_l` direction on `[-h, h]` (forward on `[0, h]`, reversed on `[-h, 0]`). -/
theorem e1_twosided {n : ℕ} {lam h a r K ρmin : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) (hr : 0 < r) (hK : 0 ≤ K)
    {τ₀ : Fin n → ℝ} (hτ₀ : ∀ i, 0 < τ₀ i) (hρmin : 0 < ρmin) {l : Fin n} {ξ : Pos d}
    {x g v : ℝ → Config d (2 * n)} (hv0 : v 0 = zetaL l ξ)
    (hxNC : ∀ t ∈ Icc (-h) h, NoCollision (x t)) (hgNC : ∀ t ∈ Icc (-h) h, IntNoColl (g t))
    (hv : ∀ t ∈ Icc (-h) h, HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t)) (Icc (-h) h) t)
    {ρ : Fin n → ℝ → ℝ} (hρ : ∀ i, ∀ t ∈ Icc (-h) h, ρmin ≤ ρ i t)
    (hsg : ∀ t ∈ Icc (-h) h, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
      ρ (grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖)
    (hxg : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2)
    (hsm : ∀ i, ∀ t ∈ Icc (-h) h, 4 * (a * t ^ 2) ≤ ρ i t)
    (hMt : ∀ i, ∀ t ∈ Icc (-h) h, t ^ 2 * Mint 0 lam 2 (2 * n) (ρ i t) ≤
      1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2)
    (hLT : 6 * lam * (r ^ 2)⁻¹ * h ^ 2 * Real.exp (K / 2) ≤ 1 / 4)
    (hsep : ∀ t ∈ Icc (-h) h, ∀ j j', grpOf j' ≠ grpOf j → r ≤ ‖(x t j).1 - (x t j').1‖) :
    ∀ t ∈ Icc (-h) h, ∀ j,
      ‖(v t j).1 - (zetaL l ξ j).1‖ ≤ 12 * lam * (r ^ 2)⁻¹ * ‖ξ‖ * Real.exp (K / 2) * t ^ 2 ∧
      ‖(v t j).2‖ ≤ 12 * lam * (r ^ 2)⁻¹ * ‖ξ‖ * Real.exp (K / 2) * |t| := by
  intro t ht j
  have hpos : ∀ s ∈ Icc 0 h, s ∈ Icc (-h) h := fun s hs => ⟨by linarith [hs.1, hs.2], hs.2⟩
  have hneg : ∀ s ∈ Icc 0 h, -s ∈ Icc (-h) h := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩
  by_cases h0 : 0 ≤ t
  · have hsub : Icc 0 h ⊆ Icc (-h) h := fun s hs => hpos s hs
    have hB := e1_transl (T := h) hlam ha hr hK hτ₀ hρmin hv0 (fun s hs => hxNC s (hpos s hs))
      (fun s hs => hgNC s (hpos s hs)) (fun s hs => (hv s (hpos s hs)).mono hsub)
      (fun i s hs => hρ i s (hpos s hs)) (fun s hs => hsg s (hpos s hs)) (fun s hs => hxg s (hpos s hs))
      (fun i s hs => hsm i s (hpos s hs)) (fun i s hs => hMt i s (hpos s hs)) hLT
      (fun s hs => hsep s (hpos s hs)) t ⟨h0, ht.2⟩ j
    rw [abs_of_nonneg h0]
    exact hB
  · have hs : -t ∈ Icc 0 h := ⟨by linarith, by linarith [ht.1]⟩
    have hv0' : (fun s => revC (v (-s))) 0 = zetaL l ξ := by
      simp only [neg_zero, hv0, revC_zetaL]
    have hB := e1_transl (T := h) (x := fun s => revC (x (-s))) (g := fun s => revC (g (-s)))
      (v := fun s => revC (v (-s))) (ρ := fun i s => ρ i (-s)) hlam ha hr hK hτ₀ hρmin hv0'
      (fun s hs => noCollision_revC (hxNC (-s) (hneg s hs)))
      (fun s hs => hgNC (-s) (hneg s hs))
      (hasDerivWithinAt_rev_var lam hxNC hv)
      (fun i s hs => hρ i (-s) (hneg s hs)) (fun s hs => hsg (-s) (hneg s hs))
      (fun s hs j => by simpa only [neg_sq, revC] using hxg (-s) (hneg s hs) j)
      (fun i s hs => by simpa only [neg_sq] using hsm i (-s) (hneg s hs))
      (fun i s hs => by simpa only [neg_sq] using hMt i (-s) (hneg s hs)) hLT
      (fun s hs => hsep (-s) (hneg s hs)) (-t) hs j
    simp only [neg_neg, revC, norm_neg, neg_sq] at hB
    rw [abs_of_neg (lt_of_not_ge h0)]
    exact hB

end KineticRiesz.Impl.LaneG.FailEnt
