module
public import KineticRiesz.Pro.MainCClipSum
public import KineticRiesz.Pro.MainCClipReference

/-! Lines 3118–3149. The clipped integrand is majorized by a measurable
function of time. Its uniform dyadic majorant comes from one even moment,
whereas the exponential dependence on m uses the fixed-scale square limit. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}

theorem slab_slice {W : ℝ → Phase d → Phase d → ℝ}
    (hW : Measurable fun p : ℝ × Phase d × Phase d =>
      W (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    Measurable (Function.uncurry (W t)) := by
  have h := hW.comp (show Measurable fun p : Phase d × Phase d => (t,p)
    from measurable_prodMk_left)
  have he : (projIcc 0 (T:ℝ) T.2 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
  simp only [Function.comp_def,he] at h
  exact h

theorem clip_pair_limit (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hf₀ : IsLengthAdmissible w f₀) {ξ c₀ E L : ℝ}
    (hξ : 0 < ξ) (hc : 0 < c₀) (hE : 0 ≤ E) (hL : 0 < L) :
    ∃ i₀ j : ℕ, Even j ∧ 2 ≤ j ∧
    ∀ i ≥ i₀, ∀ N₀ : ℕ, ∀ R C : ℝ, 0 ≤ R → 0 ≤ C →
    ∀ W : ℕ → ℕ → ℝ → Phase d → Phase d → ℝ,
    ∀ V : (N : ℕ) → ℕ → ℝ → Config d N → ℝ,
    (∀ N, ∀ n ∈ kept i N₀ N c₀,
      Measurable fun p : ℝ × Phase d × Phase d =>
        W N n (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2) →
    (∀ N, ∀ n ∈ kept i N₀ N c₀, ∀ t ∈ Icc (0:ℝ) T,
      let r := (2:ℝ)^(-(n:ℝ))
      let ν := densMeas (f t)
      IsCentered ν ν (W N n t) ∧
      eLpNorm (Function.uncurry (W N n t)) 2 (ν.prod ν) ≤ ENNReal.ofReal (L*r^(2*ξ)) ∧
      eLpNorm (ustat (W N n t)) j (prodLaw (f t) N) ≤ ENNReal.ofReal (C*r^(2*ξ)) ∧
      Measurable (V N n t) ∧ eLpNorm (V N n t) 2 (prodLaw (f t) N) ≤ ENNReal.ofReal (R*r^(-E))) →
    (∀ n ≥ i, ∀ t ∈ Icc (0:ℝ) T,
      let ν := densMeas (f t)
      ∃ b : Phase d → Phase d → ℝ, AEStronglyMeasurable (Function.uncurry b) (ν.prod ν) ∧
        Tendsto (fun N => eLpNorm (Function.uncurry (W N n t) - Function.uncurry b) 2
          (ν.prod ν)) atTop (𝓝 0)) →
    ∀ m : ℕ, 1 ≤ m →
    limsup (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, ∑ n ∈ kept i N₀ N c₀,
      clipLoss (amplitude ξ m n) (V N n t z) (ustat (W N n t) z) ∂prodLaw (f t) N) atTop ≤
      ENNReal.ofReal (((R^2+2)*2*(T:ℝ)) * Real.exp (-6*(m:ℝ))) := by
  obtain ⟨A,hA,hx⟩ := eventual_excess (d := d)
  obtain ⟨i₀,hq⟩ := clipQ_event hξ hE hA hL
  obtain ⟨j,hj,hj',hj''⟩ := clip_moment_index (E := E) hξ
  refine ⟨i₀,j,hj,hj',?_⟩
  intro i hi N₀ R C hR hC W V hw hb hl m hm
  let S := fun N => kept i N₀ N c₀
  let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
  let D := R^2 + (2*C)^j
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hF (N n : ℕ) : ∃ F : ℝ → ℝ≥0∞, Measurable F ∧
      (n ∉ S N → ∀ t, F t = 0) ∧
      (n ∈ S N → ∀ t ∈ Icc (0:ℝ) T, F t = clipRef R E ξ D m n
        (∫⁻ z, ENNReal.ofReal (|ustat (W N n t) z| - amplitude ξ m n/2) ∂prodLaw (f t) N)) := by
    by_cases hn : n ∈ S N
    · obtain ⟨F,hmF,hF⟩ := ustat_extension_mem hsol hf₀ (W := W N n) (hw N n hn)
        N (amplitude ξ m n/2)
      exact ⟨_,clipRef_meas R E ξ D m n hmF,fun h => (h hn).elim,
        fun _ t ht => congrArg (clipRef R E ξ D m n) (hF t ht)⟩
    · exact ⟨fun _ => 0,measurable_const,fun _ _ => rfl,fun h => (hn h).elim⟩
  choose F hFm hFz hFe using hF
  have hpol (N n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : F N n t ≤ ENNReal.ofReal (D*r n) := by
    by_cases hn : n ∈ S N
    · rw [hFe N n hn t ht]
      exact min_le_left _ _
    · rw [hFz N n hn t]
      exact zero_le
  have hexp (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      limsup (fun N => F N n t) atTop ≤
        ENNReal.ofReal (((R^2 + 2) * Real.exp (-6*(m:ℝ)))*r n) := by
    by_cases hn : i ≤ n
    · have hr : 0 < r n := by unfold r; positivity
      have hr1 : r n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
      have he : ∀ᶠ N in atTop, n ∈ S N := end_mem hc hn
      have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
      obtain ⟨b,hbm,hbl⟩ := hl n hn t ht
      have hq' := hq n (hi.trans hn) m hm'
      let z := fun N => ∫⁻ Z, ENNReal.ofReal (|ustat (W N n t) Z| - amplitude ξ m n/2) ∂prodLaw (f t) N
      have hz : limsup z atTop ≤
          ENNReal.ofReal (A * (L*(r n)^(2*ξ)) * Real.exp (-(clipQ E (r n) m))) := by
        refine hx (densMeas (f t)) (fun N => W N n t) b (L := L*(r n)^(2*ξ)) (by positivity)
          (clipQ_ge hE hm' hr hr1) hq' ?_ hbm hbl
        exact he.mono fun N hN => ⟨(hb N n hN t ht).1,(hb N n hN t ht).2.1⟩
      refine le_trans (limsup_le_limsup ?_) (clip_major_limit hA hL hr hr1 hE hm' hq' hz)
      filter_upwards [he] with N hN
      rw [hFe N n hN t ht]
      exact min_le_right _ _
    · refine limsup_le_of_le (h := Eventually.of_forall fun N => ?_)
      rw [hFz N n (fun h => hn (mem_kept.mp h).2.2.1) t]
      exact zero_le
  rw [show (R^2+2)*2*(T:ℝ)*Real.exp (-6*(m:ℝ)) =
      (R^2+2)*Real.exp (-6*(m:ℝ))*2*(T:ℝ) by ring]
  refine le_trans (limsup_le_limsup ?_) (time_count_limsup (I := S) (F := F)
    (C := D) (D := (R^2+2)*Real.exp (-6*(m:ℝ))) (T := T)
    (by unfold D; positivity) (by positivity) hFm hFz hpol hexp)
  apply Eventually.of_forall
  intro N
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hu (n) (hn : n ∈ S N) : Measurable (ustat (N := N) (W N n t)) :=
    measurable_ustat (slab_slice (W := W N n) (hw N n hn) ht)
  rw [lintegral_finsetSum _ (fun n hn => clipLoss_meas (hu n hn) (hb N n hn t ht).2.2.2.1)]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [hFe N n hn t ht]
  obtain ⟨_,_,hmom,hv,hv₂⟩ := hb N n hn t ht
  exact clip_ref_le hm hC hR (by omega : 1 ≤ j) hj'' (hu n hn) hv hmom hv₂

#print axioms clip_pair_limit
end KineticRiesz.Pro.MainC
