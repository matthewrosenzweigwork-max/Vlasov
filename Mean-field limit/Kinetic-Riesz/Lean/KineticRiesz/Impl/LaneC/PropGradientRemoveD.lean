module

public import KineticRiesz.Impl.LaneC.PropGradientRemoveC

/-!
# prop:gradient, node G6e (part 5): natural orientations of the bridge and disconnected estimates

Author B. `bridge_pi_zd` and `disj_pi_zd_nat` restate `path3_pi_zd` and `disj_pi_zd` with the hit indicators in the orientation in which
they appear in the pair terms `T_{ab}`, `T_{ef}` and in the bridge `(p,q)` with `p ∈ {a, c}`, `q ∈ {e, f}`; they change orientation by
the antisymmetry `ind_hitDiff_swap`. `hitInl_meas_version` is a jointly measurable version of the unshifted hit indicator in `(v, Y)`
(for Tonelli in the bridge time).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneM.Grad
open scoped ENNReal NNReal

variable {d : ℕ}

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hw hsol hZ in
/-- A jointly measurable version of the unshifted hit indicator in `(v, Y)`. -/
theorem hitInl_meas_version (δ H α ρ : ℝ) {N : ℕ} (src : Finset (Fin N)) (i j : Fin N) (t : ℝ) :
    ∃ G : ℝ × Config d N → ℝ≥0∞, Measurable G ∧ ∀ v : ℝ, ∀ Y : Config d N,
      (Metric.closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H α f Zf src (Sum.inl ()) Y i j t v) = G (v, Y) := by
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hfl : ∀ m : Fin N, Continuous fun q : ℝ × Config d N => flowAt Zf q.1 t (q.2 m) := fun m =>
    hfc.comp (continuous_fst.prodMk (continuous_const.prodMk ((continuous_apply m).comp continuous_snd)))
  have hc : Continuous fun q : ℝ × Config d N => (flowAt Zf q.1 t (q.2 i)).1 - (flowAt Zf q.1 t (q.2 j)).1 :=
    (hfl i).fst.sub (hfl j).fst
  refine ⟨(Metric.closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞) ∘
      fun q : ℝ × Config d N => (flowAt Zf q.1 t (q.2 i)).1 - (flowAt Zf q.1 t (q.2 j)).1,
    (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp hc.measurable,
    fun v Y => ?_⟩
  simp only [Function.comp, hitDiff]

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6e-4' (bridge, natural orientations).** `E[σ(z_a)² 1{hit a c}(u₁) 1{unshifted hit p q}(u₂) 1{hit e f}(u₃)]
≤ C ρ₁^d ρ₂^d ρ₃^d + b⁻² P(¬ good(ext))` for `p ∈ {a, c}`, `q ∈ {e, f}`, at `Zdel`. -/
theorem bridge_pi_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ a c x y p q : Fin N, c ≠ a → x ≠ a → y ≠ a → x ≠ c → y ≠ c → y ≠ x →
      (p = a ∨ p = c) → (q = x ∨ q = y) → a ∉ ext → c ∉ ext → x ∉ ext → y ∉ ext →
      a ∉ del → c ∉ del → x ∉ del → y ∉ del →
      ∀ src₁ src₃ : Finset (Fin N), (src₁ \ ext).card ≤ 10 → (src₃ \ ext).card ≤ 10 →
      ∀ ρ₁ ρ₂ ρ₃ : ℝ, 0 < ρ₁ → ρ₁ ≤ 3 → 0 < ρ₂ → ρ₂ ≤ 3 → 0 < ρ₃ → ρ₃ ≤ 3 →
      ∀ u₁ ∈ Icc (max (t - H) 0) t, ∀ u₂ ∈ Icc (max (t - H) 0) t, ∀ u₃ ∈ Icc (max (t - H) 0) t,
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y a) ^ 2) *
            ((closedBall (0 : Pos d) ρ₁).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₁ (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) a c t u₁) *
              (closedBall (0 : Pos d) ρ₂).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) p q
                  t u₂) *
              (closedBall (0 : Pos d) ρ₃).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₃ (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) x y t u₃))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * (ρ₁ ^ d * ρ₂ ^ d * ρ₃ ^ d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨C, hC0, N₀, hpath⟩ := path3_pi_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs ha₀ hT δ hδ0 hδ1
  refine ⟨C, hC0, N₀, fun N hN H M hR t ht b hb ext del hed Zfix a c x y p q hca hxa hya hxc hyc hyx hp hq
    haE hcE hxE hyE haD hcD hxD hyD src₁ src₃ hs1 hs3 ρ₁ ρ₂ ρ₃ hρ₁ hρ₁3 hρ₂ hρ₂3 hρ₃ hρ₃3 u₁ hu₁ u₂ hu₂ u₃ hu₃ => ?_⟩
  rcases hq with hq | hq
  · -- `q = x`: the second slot is `x`, the third edge is `(y, x)`
    have h := hpath N hN H M hR t ht b hb ext del hed Zfix a c x y p hca hxa hya hxc hyc hyx hp haE hcE hxE hyE
      haD hcD hxD hyD src₁ src₃ hs1 hs3 ρ₁ ρ₂ ρ₃ hρ₁ hρ₁3 hρ₂ hρ₂3 hρ₃ hρ₃3 u₁ hu₁ u₂ hu₂ u₃ hu₃
    rw [hq]
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun Y => ?_
    rw [ind_hitDiff_swap src₁ (Sum.inr (Sum.inr ()) : HitKind) (zdMap del Zfix Y) a c t u₁ ρ₁,
      ind_hitDiff_swap (∅ : Finset (Fin N)) (Sum.inl () : HitKind) (zdMap del Zfix Y) p x t u₂ ρ₂,
      ind_hitDiff_swap src₃ (Sum.inr (Sum.inr ()) : HitKind) (zdMap del Zfix Y) x y t u₃ ρ₃]
  · -- `q = y`: the second slot is `y`, the third edge is `(x, y)`
    have h := hpath N hN H M hR t ht b hb ext del hed Zfix a c y x p hca hya hxa hyc hxc hyx.symm hp haE hcE hyE hxE
      haD hcD hyD hxD src₁ src₃ hs1 hs3 ρ₁ ρ₂ ρ₃ hρ₁ hρ₁3 hρ₂ hρ₂3 hρ₃ hρ₃3 u₁ hu₁ u₂ hu₂ u₃ hu₃
    rw [hq]
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun Y => ?_
    rw [ind_hitDiff_swap src₁ (Sum.inr (Sum.inr ()) : HitKind) (zdMap del Zfix Y) a c t u₁ ρ₁,
      ind_hitDiff_swap (∅ : Finset (Fin N)) (Sum.inl () : HitKind) (zdMap del Zfix Y) p y t u₂ ρ₂]

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6e-5' (two components, natural orientations).** `E[σ(z_a)² 1{hit a c}(u₁) 1{hit x y}(u₂)] ≤ C ρ₁^d ρ₂^d + b⁻² P(¬ good(ext))`
for two disjoint pairs, at `Zdel`. -/
theorem disj_pi_zd_nat (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ a c x y : Fin N, x ≠ a → c ≠ a → c ≠ x → y ≠ a → y ≠ x → y ≠ c →
      a ∉ ext → x ∉ ext → c ∉ ext → y ∉ ext → a ∉ del → x ∉ del → c ∉ del → y ∉ del →
      ∀ src₁ src₂ : Finset (Fin N), (src₁ \ ext).card ≤ 10 → (src₂ \ ext).card ≤ 10 →
      ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ ≤ 3 → 0 < ρ₂ → ρ₂ ≤ 3 →
      ∀ u₁ ∈ Icc (max (t - H) 0) t, ∀ u₂ ∈ Icc (max (t - H) 0) t,
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y a) ^ 2) *
            ((closedBall (0 : Pos d) ρ₁).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₁ (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) a c t u₁) *
              (closedBall (0 : Pos d) ρ₂).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₂ (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) x y t u₂))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * (ρ₁ ^ d * ρ₂ ^ d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨C, hC0, N₀, hdis⟩ := disj_pi_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs ha₀ hT δ hδ0 hδ1
  refine ⟨C, hC0, N₀, fun N hN H M hR t ht b hb ext del hed Zfix a c x y hxa hca hcx hya hyx hyc haE hxE hcE hyE
    haD hxD hcD hyD src₁ src₂ hs1 hs2 ρ₁ ρ₂ hρ₁ hρ₁3 hρ₂ hρ₂3 u₁ hu₁ u₂ hu₂ => ?_⟩
  have h := hdis N hN H M hR t ht b hb ext del hed Zfix a x c y hxa hca hcx hya hyx hyc haE hxE hcE hyE
    haD hxD hcD hyD src₁ src₂ hs1 hs2 ρ₁ ρ₂ hρ₁ hρ₁3 hρ₂ hρ₂3 u₁ hu₁ u₂ hu₂
  refine le_trans (le_of_eq ?_) h
  refine lintegral_congr fun Y => ?_
  rw [ind_hitDiff_swap src₁ (Sum.inr (Sum.inr ()) : HitKind) (zdMap del Zfix Y) a c t u₁ ρ₁,
    ind_hitDiff_swap src₂ (Sum.inr (Sum.inr ()) : HitKind) (zdMap del Zfix Y) x y t u₂ ρ₂]

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
