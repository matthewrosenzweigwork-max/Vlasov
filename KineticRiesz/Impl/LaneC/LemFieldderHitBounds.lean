module

public import KineticRiesz.Impl.LaneC.PropGradientMeas
public import KineticRiesz.Impl.LaneC.LemFieldderShiftHits
public import KineticRiesz.Impl.LaneC.LemFieldderHit
public import KineticRiesz.Impl.LaneC.LemFieldderWeighted
public import KineticRiesz.Impl.LaneC.LemFieldderRepeatBand

/-!
# lem:fieldder provider support: hit indicators (l.2140, l.2262-2270)

Measurability of the hit indicator (`measurable_hit`), invariance of the good event under updating label `j`
(`goodEvent_update_iff`), and `hit_bounds`: for all three hit kinds and `r ∈ (0,1]`, the fiber integral of the hit
indicator over `z_j` is `≤ C r^d`, and its singular-weighted version `≤ C r^d (r + τ)^{-α}` on the good event.
Consumer: `fieldder_generic` (LemFieldderGeneric).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}


/-- The good event of the sources `≠ j` does not see label `j`. -/
theorem goodEvent_update_iff {a e r₀ δ H M : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {t : ℝ} {N : ℕ} {j : Fin N}
    (Z : Config d N) (x : Phase d) :
    GoodEvent a e r₀ δ H M Zf t (Finset.univ.erase j) (Function.update Z j x) ↔
      GoodEvent a e r₀ δ H M Zf t (Finset.univ.erase j) Z := by
  have h : ∀ k ∈ Finset.univ.erase j, Function.update Z j x k = Z k :=
    fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  have e1 : ∀ z, ∑ k ∈ Finset.univ.erase j, Jmaj N δ H (alpha d e) M r₀ Zf t z
      (Function.update Z j x k) = ∑ k ∈ Finset.univ.erase j, Jmaj N δ H (alpha d e) M r₀ Zf t z (Z k) :=
    fun z => Finset.sum_congr rfl fun k hk => by rw [h k hk]
  have e2 : ∀ z, ∑ k ∈ Finset.univ.erase j, Jfar H (alpha d e) r₀ Zf t z (Function.update Z j x k) =
      ∑ k ∈ Finset.univ.erase j, Jfar H (alpha d e) r₀ Zf t z (Z k) :=
    fun z => Finset.sum_congr rfl fun k hk => by rw [h k hk]
  unfold GoodEvent
  simp only [e1, e2]

theorem ofReal_hit_eq (v : Pos d) (ρ : ℝ) :
    ENNReal.ofReal (if ‖v‖ ≤ ρ then 1 else 0) = (closedBall (0 : Pos d) ρ).indicator 1 v := by
  by_cases h : ‖v‖ ≤ ρ
  · rw [if_pos h, Set.indicator_of_mem (mem_closedBall_zero_iff.2 h)]; simp
  · rw [if_neg h, Set.indicator_of_notMem (fun hm => h (mem_closedBall_zero_iff.1 hm))]; simp

/-- `Z ↦ 1{|Y_{ij}| ≤ 2r}` is measurable, for each hit kind. -/
theorem measurable_hit (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) {H : ℝ} (hH : 0 < H) (α : ℝ) {N : ℕ}
    (kind : HitKind) (i j : Fin N) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T)
    (ρ : ℝ) :
    Measurable fun Z : Config d N =>
      if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ ρ then (1 : ℝ) else 0 := by
  classical
  have hc : Continuous fun Z : Config d N => hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u := by
    obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
    have hfl : ∀ m : Fin N, Continuous fun Z : Config d N => flowAt Zf u t (Z m) := fun m =>
      hfc.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_apply m)))
    rcases kind with _ | ζ | _
    · exact ((hfl i).fst).sub ((hfl j).fst)
    · have h1 := PropGradientAux.Xtilde_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α
        Finset.univ i j ζ ht
      have h2 := PropGradientAux.Xtilde_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α
        Finset.univ j i ζ ht
      exact (h1.comp (continuous_const.prodMk continuous_id)).sub
        (h2.comp (continuous_const.prodMk continuous_id))
    · obtain ⟨E1, hE1, hE1e⟩ := PropGradientAux.Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀
        hsol hZ hr₀ hM δ H α Finset.univ i j ht
      obtain ⟨E2, hE2, hE2e⟩ := PropGradientAux.Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀
        hsol hZ hr₀ hM δ H α Finset.univ j i ht
      have e : (fun Z : Config d N => hitDiff K χ r₀ M δ H α f Zf Finset.univ (Sum.inr (Sum.inr ()))
          Z i j t u) = fun Z => ((flowAt Zf u t (Z i)).1 + E1 (u, Z)) -
            ((flowAt Zf u t (Z j)).1 + E2 (u, Z)) := by
        funext Z
        simp only [hitDiff, Xhat, hE1e u hu Z, hE2e u hu Z]
      rw [e]
      exact (((hfl i).fst).add (hE1.comp (continuous_const.prodMk continuous_id))).sub
        (((hfl j).fst).add (hE2.comp (continuous_const.prodMk continuous_id)))
  exact Measurable.ite (measurableSet_le hc.norm.measurable measurable_const) measurable_const
    measurable_const


/-- `C · |B_{2r}| ≤ C 2^d |B_1| r^d` in real form. -/
theorem vol_ball_two_mul (r : ℝ) (hr : 0 ≤ r) (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    C * volume (closedBall (0 : Pos d) (2 * r)) =
      ENNReal.ofReal (C.toReal * (2 ^ d * (volume (closedBall (0 : Pos d) 1)).toReal) * r ^ d) := by
  rw [vol_closedBall_pos (0 : Pos d) (by positivity : (0 : ℝ) ≤ 2 * r), ← ENNReal.ofReal_toReal hC,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, mul_pow]
  congr 1; ring

/-- **S5, all hit kinds** (sec:geometry, l.2028-2037): first hit and eq:weighted in `z_j` for the
three position differences, on the good event of the sources `≠ j`. -/
theorem hit_bounds (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e) {α' : ℝ} (hα0 : 0 ≤ α') (hαd : α' < d) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ (Z : Config d N) (i j : Fin N), i ≠ j →
      GoodEvent 1 e r₀ δ H M Zf t (Finset.univ.erase j) Z → ∀ kind : HitKind,
      (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
      ∀ u : ℝ, 0 ≤ u → u ≤ t → t - u ≤ τ₀ →
      (kind = (Sum.inr (Sum.inr ()) : HitKind) → t - H ≤ u) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∫⁻ z, ENNReal.ofReal (if ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ kind
          (Function.update Z j z) i j t u‖ ≤ 2 * r then 1 else 0) *
          ENNReal.ofReal (shearWeight w t z) ≤ ENNReal.ofReal (C * r ^ d)) ∧
      (∀ y' : Pos d, ∫⁻ z, ENNReal.ofReal (if ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ
          kind (Function.update Z j z) i j t u‖ ≤ 2 * r then 1 else 0) *
          ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α')) * ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal (C * r ^ d * (r + (t - u)) ^ (-α'))) := by
  intro δ hδ0 hδ1
  have hd : 2 ≤ d := by omega
  obtain ⟨C₁, hC₁, h1u⟩ := hit_first_unshifted hd hKreg hs0 hK hrange hw hf hZ
  obtain ⟨τu, hτu, Cwu, hCwu, h2u⟩ := hit_weighted_unshifted hd hKreg hs0 hK hrange hw hf hZ hα0 hαd
  obtain ⟨τv, hτv, Cv, hCv, Nv, hv⟩ := hit_vel_shift hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT
    f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs hα0 hαd δ hδ0 hδ1
  obtain ⟨τp, hτp, Cp, hCp, Np, hp⟩ := hit_pos_shift hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT
    f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs hα0 hαd δ hδ0 hδ1
  set vB : ℝ := 2 ^ d * (volume (closedBall (0 : Pos d) 1)).toReal with hvB
  have hvB0 : 0 ≤ vB := by positivity
  set C : ℝ := (C₁.toReal + Cv + Cp) * vB + (Cwu + Cv + Cp) with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨min τu (min τv τp), lt_min hτu (lt_min hτv hτp), C, hC0, max Nv Np,
    fun N hN H M hR t ht Z i j hij hgood kind hkind u hu0 hut hτ hpos r hr0 hr1 => ?_⟩
  have hτu' : t - u ≤ τu := hτ.trans (min_le_left _ _)
  have hτv' : t - u ≤ τv := hτ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτp' : t - u ≤ τp := hτ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu0, hut.trans ht.2⟩
  have hrd : 0 ≤ r ^ d := by positivity
  have hW0 : 0 ≤ r ^ d * (r + (t - u)) ^ (-α') := by
    have : 0 ≤ r + (t - u) := by linarith
    positivity
  -- the two target forms
  have tgt1 : ∀ c : ℝ, 0 ≤ c → c ≤ C₁.toReal + Cv + Cp →
      ENNReal.ofReal (c * vB * r ^ d) ≤ ENNReal.ofReal (C * r ^ d) := fun c hc hcC =>
    ENNReal.ofReal_le_ofReal (by
      have : c * vB ≤ C := by rw [hCdef]; nlinarith
      nlinarith)
  have tgt2 : ∀ c : ℝ, c ≤ Cwu + Cv + Cp →
      ENNReal.ofReal (c * r ^ d * (r + (t - u)) ^ (-α')) ≤
        ENNReal.ofReal (C * r ^ d * (r + (t - u)) ^ (-α')) := fun c hcC =>
    ENNReal.ofReal_le_ofReal (by
      have : c ≤ C := by
        have : 0 ≤ (C₁.toReal + Cv + Cp) * vB := by positivity
        rw [hCdef]; linarith
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right this hW0)
  simp_rw [ofReal_hit_eq]
  rcases kind with ⟨⟩ | ζ | ⟨⟩
  · -- unshifted: `Y_{ij} = X_i - X_j`
    have e : ∀ z : Phase d, (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ (Sum.inl ()) (Function.update Z j z) i j t u) =
        (closedBall ((flowAt Zf u t (Z i)).1) (2 * r)).indicator 1 ((flowAt Zf u t z).1) := by
      intro z
      simp only [hitDiff, Function.update_self, Function.update_of_ne hij]
      by_cases hm : ‖(flowAt Zf u t (Z i)).1 - (flowAt Zf u t z).1‖ ≤ 2 * r
      · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 hm),
          Set.indicator_of_mem (by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hm)]
        rfl
      · rw [Set.indicator_of_notMem (fun h => hm (mem_closedBall_zero_iff.1 h)),
          Set.indicator_of_notMem (by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hm)]
    simp only [e]
    refine ⟨?_, fun y' => ?_⟩
    · refine (h1u u huT t ht _ r).trans ?_
      rw [vol_ball_two_mul r hr0.le C₁ hC₁.ne, ← hvB]
      exact tgt1 _ ENNReal.toReal_nonneg (by linarith)
    · exact (h2u u huT t ht hut hτu' _ y' r hr0 hr1).trans (tgt2 _ (by linarith))
  · -- velocity shift
    obtain ⟨hv1, hv2⟩ := hv N ((le_max_left _ _).trans hN) H M hR t ht Z i j hij hgood ζ
      (hkind ζ rfl) u huT
    refine ⟨?_, fun y' => ?_⟩
    · refine (hv1 r).trans ?_
      rw [vol_ball_two_mul r hr0.le _ ENNReal.ofReal_ne_top, ← hvB, ENNReal.toReal_ofReal hCv]
      exact tgt1 _ hCv (by linarith [ENNReal.toReal_nonneg (a := C₁)])
    · exact (hv2 hut hτv' y' r hr0 hr1).trans (tgt2 _ (by linarith))
  · -- position shift
    obtain ⟨hp1, hp2⟩ := hp N ((le_max_right _ _).trans hN) H M hR t ht Z i j hij hgood u
      ⟨max_le (hpos rfl) hu0, hut⟩ hτp'
    refine ⟨?_, fun y' => ?_⟩
    · refine (hp1 r).trans ?_
      rw [vol_ball_two_mul r hr0.le _ ENNReal.ofReal_ne_top, ← hvB, ENNReal.toReal_ofReal hCp]
      exact tgt1 _ hCp (by linarith [ENNReal.toReal_nonneg (a := C₁)])
    · exact (hp2 y' r hr0 hr1).trans (tgt2 _ (by linarith))

end KineticRiesz.Impl.LaneC.LemFieldderAux
