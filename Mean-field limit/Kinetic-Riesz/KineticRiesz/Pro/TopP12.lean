module

public import KineticRiesz.Pro.TopDensity

/-! # The differentiated formula with uniform bounds (Step 2a)
Constants depend on the initial datum, dimension, order and directions only.
The determinant and each coefficient bound are consequences of closeness to
the affine map. The scalar remainder is integrated on the fixed projection
of the support of the initial datum. -/

set_option autoImplicit false

@[expose] public section
namespace KineticRiesz.Pro.Top

open MeasureTheory Set Metric Filter Topology MvPolynomial
open KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneO.Packet
open KineticRiesz.Impl.LaneH.Packet.TopCarrier KineticRiesz.Impl.LaneSF.Packet.TopOrder
open KineticRiesz.Impl.LaneSF.Packet.CoeffC2
open KineticRiesz.Impl.LaneM.Packet.TopEvalBound KineticRiesz.Impl.LaneM.Packet.TopAffine
open scoped ContDiff Nat

variable {d m : ℕ} {K : ℝ} {Y W : Phase d → Pos d} {G : Phase d → ℝ}

/-- At a fixed terminal slice, the top jet pair. -/
noncomputable def jets (m : ℕ) (Y : Phase d → Pos d) (p : Phase d) : TopPair d m :=
  (iteratedFDeriv ℝ m Y p, iteratedFDeriv ℝ (m+1) Y p)

theorem Low.cont_jets (h : Low m K Y W G) (y : Pos d) :
    Continuous (fun ξ => jets m Y (ξ,W (ξ,y))) :=
  ((h.smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).prodMk
    (h.smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top))).comp
      (continuous_id.prodMk (h.ws y).continuous)

theorem integrable_projected {E : Type} [NormedAddCommGroup E] {f : Pos d → E}
    (hc : HasCompactSupport G) (hf : Continuous f)
    (hs : ∀ ξ ∉ Prod.fst '' tsupport G, f ξ = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
      fun ξ hξ => Classical.byContradiction fun hn => hξ (hs ξ hn))

theorem integral_projected {f : Pos d → ℝ}
    (hc : HasCompactSupport G) (hs : ∀ ξ ∉ Prod.fst '' tsupport G, f ξ = 0)
    {A : ℝ} (hb : ∀ ξ, |f ξ| ≤ A) :
    |∫ ξ, f ξ| ≤ volume.real (Prod.fst '' tsupport G) * A := by
  have ht := hc.image continuous_fst
  rw [← Real.norm_eq_abs]
  have hi : Integrable ((Prod.fst '' tsupport G).indicator (fun _ => A)) :=
    (integrable_indicator_iff ht.measurableSet).2 (integrableOn_const ht.measure_lt_top.ne)
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun ξ => ?_)).trans ?_
  · by_cases hξ : ξ ∈ Prod.fst '' tsupport G
    · rw [indicator_of_mem hξ, Real.norm_eq_abs]; exact hb ξ
    · rw [indicator_of_notMem hξ, hs ξ hξ, norm_zero]
  · rw [integral_indicator_const _ ht.measurableSet, smul_eq_mul]

/-- P12. The derivative of the exact density formula. The constants are fixed
before the terminal time, the perturbed position map, and the target point. -/
theorem density_split (m : ℕ) (hm : 8 ≤ m) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (il : List (Fin d)) (hil : il.length ≤ m) :
    ∃ ε₀ K B C : ℝ, 0 < ε₀ ∧ 1 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (τ ε : ℝ), 1/2 ≤ τ → τ < 1 → ε ≤ ε₀ →
      ∀ (Y W : Phase d → Pos d), ContDiff ℝ ∞ Y →
        (∀ j : ℕ, j ≤ m-1 → ∀ p, ‖iteratedFDeriv ℝ j
          (fun z : Phase d => Y z - (z.1 + τ • z.2)) p‖ ≤ ε) →
        (∀ ξ w : Pos d, W (ξ,Y (ξ,w)) = w) → (∀ ξ z : Pos d, Y (ξ,W (ξ,z)) = z) →
        Low m K Y W G ∧ ∀ y : Pos d, ∃ (L : Pos d → TopPair d m →L[ℝ] ℝ) (r : ℝ),
          CkBOn 2 B L ∧ (∀ ξ ∉ Prod.fst '' tsupport G, L ξ = 0) ∧
          Integrable (fun ξ => L ξ (jets m Y (ξ,W (ξ,y)))) ∧ |r| ≤ C ∧
          pdList il (fun z => ∫ ξ, G (ξ,W (ξ,z)) /
            |(fderiv ℝ (fun t => Y (ξ,t)) (W (ξ,z))).det|) y =
            (∫ ξ, L ξ (jets m Y (ξ,W (ξ,y)))) + r := by
  obtain ⟨ε₀, K, hε, hK, hlow⟩ := low_of_small m hm hG hc
  obtain ⟨A,A',R,he,ha,ha',hr,hdeg,hdeg',hrdeg,-⟩ := affine_top_structure d m (by omega) il hil
  have had : ∀ a σ, A' a σ ∈ supported ℝ {v : TVar d | twt v ≤ 1} := by
    intro a σ
    exact supported_mono (show {v : TVar d | twt v = 0} ⊆ {v : TVar d | twt v ≤ 1} from
      fun v hv => show twt v ≤ 1 by rw [show twt v = 0 from hv]; omega) (ha' a σ)
  obtain ⟨B, hB, hL⟩ := array_contraction m m (by omega) K
    (ContinuousLinearMap.fst ℝ _ _) A ha hdeg
  obtain ⟨B', hB', hL'⟩ := array_contraction m (m+1) (by omega) K
    (ContinuousLinearMap.snd ℝ _ _) A' had hdeg'
  obtain ⟨C, hC, hR⟩ := rest_bound m il.length hil K R hr
  refine ⟨ε₀,K,B+B',volume.real (Prod.fst '' tsupport G) * C,hε,hK,
    add_nonneg hB hB',mul_nonneg ENNReal.toReal_nonneg hC, ?_⟩
  intro τ ε hτ ht hε' Y W hY hb hl hw
  have h := hlow τ ε hτ ht hε' Y W hY hb hl hw
  refine ⟨h, fun y => ?_⟩
  obtain ⟨b, hb, hs, heq⟩ := hL Y W G h y
  obtain ⟨b', hb', hs', heq'⟩ := hL' Y W G h y
  let L := fun ξ => b ξ + b' ξ
  let rest := fun ξ => eval (genValPh Y G (ξ,W (ξ,y))) R
  let a := fun ξ => L ξ (jets m Y (ξ,W (ξ,y)))
  have hL0 : ∀ ξ ∉ Prod.fst '' tsupport G, L ξ = 0 := by
    intro ξ hξ; simp [L, hs ξ hξ, hs' ξ hξ]
  have hrc : ∀ ξ ∉ Prod.fst '' tsupport G, rest ξ = 0 :=
    fun ξ hξ => eval_eq_zero_of_not_mem (W := fun x => W (x,y)) R hrdeg ξ hξ
  have hri : Integrable rest := integrable_projected hc (h.eval_cont y R) hrc
  have hbi := ck_add hb hb'
  have hai : Integrable a :=
    integrable_projected hc (hbi.1.continuous.clm_apply (h.cont_jets y))
      (fun ξ hξ => by show L ξ _ = 0; rw [hL0 ξ hξ]; rfl)
  refine ⟨L,∫ ξ, rest ξ,hbi,hL0,hai,integral_projected hc hrc (fun ξ => hR Y W G h ξ y), ?_⟩
  rw [derivative_formula hY h.inv hG hc hw h.pos, ← integral_add hai hri]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  let T := jets m Y (ξ,W (ξ,y))
  change eval (genValPh Y G (ξ,W (ξ,y))) (DopList il H0pol) =
    b ξ T + b' ξ T + eval (genValPh Y G (ξ,W (ξ,y))) R
  rw [he, map_add, map_add, heq ξ T rfl, heq' ξ T rfl]

#print axioms density_split

end KineticRiesz.Pro.Top
end
