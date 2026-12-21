module

public import KineticRiesz.Pro.TopDiff
public import KineticRiesz.Impl.LaneA.LocalUniqSetup
public import KineticRiesz.Impl.LaneM.Packet.TopEvalBound
public import KineticRiesz.Impl.LaneSF.Packet.TopOrder

/-! # Uniform low-order estimates for the differentiated density formula
Source lines 7428–7454. The fixed compact datum is smooth. A single low-order
smallness threshold for the perturbation of the affine map suffices. -/

set_option autoImplicit false

@[expose] public section
namespace KineticRiesz.Pro.Top

open MeasureTheory Set Metric Filter Topology MvPolynomial
open KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneO.Packet
open KineticRiesz.Impl.LaneH.Packet.TopCarrier KineticRiesz.Impl.LaneSF.Packet.TopOrder
open KineticRiesz.Impl.LaneSF.Packet.CoeffC2
open KineticRiesz.Impl.LaneSF.Packet
open scoped ContDiff Nat

variable {d m : ℕ} {K : ℝ} {Y W : Phase d → Pos d} {G : Phase d → ℝ}

/-- Bounds used in Step 2a. Phase carries the product norm. -/
structure Low (m : ℕ) (K : ℝ) (Y W : Phase d → Pos d) (G : Phase d → ℝ) : Prop where
  m8 : 8 ≤ m
  one : 1 ≤ K
  smooth : ContDiff ℝ ∞ Y
  datum : ContDiff ℝ ∞ G
  compact : HasCompactSupport G
  inv : ContDiff ℝ ∞ W
  right : ∀ ξ z : Pos d, Y (ξ,W (ξ,z)) = z
  pos : ∀ ξ w : Pos d, 0 < (fderiv ℝ (fun t => Y (ξ,t)) w).det
  det : ∀ p : Phase d, 1 ≤ K * |(fderiv ℝ (fun t => Y (p.1,t)) p.2).det|
  yb : ∀ i : ℕ, 1 ≤ i → i ≤ m-1 → ∀ p, ‖iteratedFDeriv ℝ i Y p‖ ≤ K
  gb : ∀ i : ℕ, i ≤ m → ∀ p, ‖iteratedFDeriv ℝ i G p‖ ≤ K
  wb : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ p, ‖iteratedFDeriv ℝ i W p‖ ≤ K

theorem Low.y4 (h : Low m K Y W G) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) :
    ∀ p, ‖iteratedFDeriv ℝ i Y p‖ ≤ K :=
  h.yb i hi (by have := h.m8; omega)

theorem Low.g3 (h : Low m K Y W G) (i : ℕ) (hi : i ≤ 3) :
    ∀ p, ‖iteratedFDeriv ℝ i G p‖ ≤ K :=
  h.gb i (by have := h.m8; omega)

theorem Low.ws (h : Low m K Y W G) (y : Pos d) :
    ContDiff ℝ 2 (fun ξ => W (ξ,y)) :=
  (h.inv.of_le (by simpa using natCast_le_infty 2)).comp
    (contDiff_id.prodMk contDiff_const)

/-- The first-factor version of LocalUniq.norm_iteratedFDeriv_slice_le. -/
theorem Low.w2 (h : Low m K Y W G) (y : Pos d) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2)
    (ξ : Pos d) : ‖iteratedFDeriv ℝ i (fun ξ => W (ξ,y)) ξ‖ ≤ K := by
  let ι := ContinuousLinearMap.inl ℝ (Pos d) (Pos d)
  have he : (fun a => W (a,y)) = (fun z => W (((0,y) : Phase d) + z)) ∘ ι := by
    funext a; simp [ι]
  have hc : ContDiff ℝ ∞ (fun z => W (((0,y) : Phase d) + z)) :=
    h.inv.comp (contDiff_const.add contDiff_id)
  rw [he, ι.iteratedFDeriv_comp_right hc ξ (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _q : Fin i, ‖ι‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg ι) norm_inl_le
  exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans (h.wb i hi hi' _)

/-- Obtain the determinant lower bound by differentiating the inverse.
Only a first derivative bound on W is used here. -/
theorem det_bound (d : ℕ) (B : ℝ) :
    ∃ C : ℝ, ∀ (Y W : Phase d → Pos d), ContDiff ℝ ∞ Y → ContDiff ℝ ∞ W →
      (∀ ξ w : Pos d, W (ξ,Y (ξ,w)) = w) → (∀ ξ z : Pos d, Y (ξ,W (ξ,z)) = z) →
      (∀ p, ‖iteratedFDeriv ℝ 1 W p‖ ≤ B) →
      ∀ p : Phase d, 1 ≤ C * |(fderiv ℝ (fun t => Y (p.1,t)) p.2).det| := by
  obtain ⟨C,hC⟩ := det_derivs_bounded d 0 B
  refine ⟨C, ?_⟩
  intro Y W hY hW hl hr hWb p
  let M := (fderiv ℝ W (p.1, Y p)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  have hm : ‖M‖ ≤ B :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) norm_inr_le)).trans
      (by simpa using hWb (p.1, Y p))
  have hdet : |M.det| ≤ C := by simpa using hC 0 le_rfl M hm
  have he := det_mul_det_eq_one (hY.differentiable (by simp)) (hW.differentiable (by simp))
    hr p.1 (Y (p.1,p.2))
  rw [hl] at he
  have he' : (fderiv ℝ (fun t => Y (p.1,t)) p.2).det * M.det = 1 := he
  calc
    1 = |(fderiv ℝ (fun t => Y (p.1,t)) p.2).det * M.det| := by rw [he', abs_one]
    _ ≤ _ := by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hdet (abs_nonneg _)

/-- The low-order hypotheses are consequences of the single smallness estimate
for Y minus the affine map. In particular no determinant bound is assumed. -/
theorem low_of_small (m : ℕ) (hm : 8 ≤ m) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
    ∃ ε₀ K : ℝ, 0 < ε₀ ∧ 1 ≤ K ∧ ∀ (τ ε : ℝ), 1/2 ≤ τ → τ < 1 → ε ≤ ε₀ →
      ∀ (Y W : Phase d → Pos d), ContDiff ℝ ∞ Y →
        (∀ j : ℕ, j ≤ m-1 → ∀ p, ‖iteratedFDeriv ℝ j
          (fun z : Phase d => Y z - (z.1 + τ • z.2)) p‖ ≤ ε) →
        (∀ ξ w : Pos d, W (ξ,Y (ξ,w)) = w) → (∀ ξ z : Pos d, Y (ξ,W (ξ,z)) = z) →
        Low m K Y W G := by
  obtain ⟨ε₁, hε₁, hDF⟩ := density_formula (d := d) m (by omega)
  obtain ⟨ε₂, hε₂, B, _, hWB⟩ := W_bounds (d := d) m (by omega)
  obtain ⟨C,hC⟩ := det_bound d B
  have hgb : ∀ j : ℕ, ∃ A : ℝ, ∀ p, ‖iteratedFDeriv ℝ j G p‖ ≤ A :=
    fun j => (hG.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv j)
  choose b hb using hgb
  obtain ⟨A,hA⟩ := ((Set.finite_Iic m).image b).bddAbove
  let K := max 3 (max B (max C A))
  have hK : 3 ≤ K := le_max_left _ _
  have hKB : B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKC : C ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKA : A ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨min (1/4) (min ε₁ ε₂), K, lt_min (by norm_num) (lt_min hε₁ hε₂), by linarith, ?_⟩
  intro τ ε hτ ht he Y W hY hB hl hr
  have hε : ε ≤ 1 / 4 := he.trans (min_le_left _ _)
  have hW := inverse_smooth hY hτ hε (hB 1 (by omega)) hl
  have hy : ContDiff ℝ ∞ (fun z : Phase d => Y z - (z.1 + τ • z.2)) :=
    hY.sub (contDiff_fst.add (contDiff_snd.const_smul τ))
  obtain ⟨hp, -, -, -⟩ := hDF τ ε hτ ht
    (he.trans ((min_le_right _ _).trans (min_le_left _ _))) Y
    (hy.of_le (natCast_le_infty (m - 1))) hB W hl hr (hW.of_le (natCast_le_infty (m - 1))) G hG hc
  have hw := hWB τ ε hτ ht (he.trans ((min_le_right _ _).trans (min_le_right _ _))) Y
    (hy.of_le (natCast_le_infty (m - 1))) hB W hl hr
  refine ⟨hm, by linarith, hY, hG, hc, hW, hr, hp, fun p =>
    (hC Y W hY hW hl hr (hw 1 le_rfl (by omega)) p).trans
      (mul_le_mul_of_nonneg_right hKC (abs_nonneg _)), ?_, fun j hj p =>
        (hb j p).trans ((hA ⟨j,hj,rfl⟩).trans hKA),
    fun j h1 h2 p => (hw j h1 (by omega) p).trans hKB⟩
  intro i hi hi' p
  let L := ContinuousLinearMap.fst ℝ (Pos d) (Pos d) + τ • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  have hL : ‖L‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => ?_
    show ‖q.1 + τ • q.2‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact (add_le_add (norm_fst_le q)
      ((mul_le_of_le_one_left (norm_nonneg _) ht.le).trans (norm_snd_le q))).trans
        (by rw [two_mul])
  have hi0 := norm_iteratedFDeriv_clm_add_le L hi
    (hy.contDiffAt.of_le (show (i : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)) (x := p)
  have heq : (fun z : Phase d => L z + (Y z - (z.1 + τ • z.2))) = Y := by
    funext z; simp [L]
  rw [heq] at hi0
  exact hi0.trans ((add_le_add hL (hB i hi' p)).trans (by linarith))

#print axioms low_of_small

end KineticRiesz.Pro.Top
end
