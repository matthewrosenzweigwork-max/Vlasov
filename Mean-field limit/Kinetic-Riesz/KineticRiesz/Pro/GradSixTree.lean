module

public import KineticRiesz.Impl.LaneC.PropGradientTreeEndU
public import KineticRiesz.Impl.LaneC.PropGradientTreeU
public import KineticRiesz.Impl.LaneC.PropGradientInterEnd2
public import KineticRiesz.Impl.LaneC.PropGradientMarg

/-!
# prop:gradient, node G6-Q (part 3): the end estimate of a two-rooted forest with velocity kinds (`τ₀` uniform in `r₀`)

Author B. `tree_end2_u` is `tree_end2` with velocity-shifted edges: two integrated roots `a₁ ≠ a₂` with root weights `φ₁, φ₂` and `m ≤ 2` children
(each parent is a root or an earlier child). Derived from `tree_estimate_u` by integrating the two roots first, exactly as `tree_end2`. It is the
disconnected case of the `Q`-removal estimate (source l.2576-2580).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **G6-Q-6 (two-rooted forest end estimate with velocity kinds, `τ₀` uniform in `r₀`).** -/
theorem tree_end2_u (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (r₀ : ℝ), 0 < r₀ → (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
      ∀ (e κ K₀ : ℝ), 0 < κ → 1 + s ≤ alpha d e →
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ (ext : Finset (Fin N)) (x : Config d N), GoodEvent 1 e r₀ δ H M Zf t ext x →
      ∀ m : ℕ, m ≤ 2 → ∀ (a₁ a₂ : Fin N) (child parent : Fin m → Fin N) (kind : Fin m → HitKind)
        (src : Fin m → Finset (Fin N)) (time rad : Fin m → ℝ),
      a₁ ≠ a₂ → Function.Injective child → (∀ n, child n ≠ a₁) → (∀ n, child n ≠ a₂) →
      (∀ n, parent n = a₁ ∨ parent n = a₂ ∨ ∃ n' < n, child n' = parent n) →
      a₁ ∉ ext → a₂ ∉ ext → (∀ n, child n ∉ ext) → (∀ n, (src n \ ext).card ≤ 10) →
      (∀ n, 0 < rad n ∧ rad n ≤ 3) →
      (∀ n, kind n = Sum.inl () → time n ∈ Icc (max (t - H) 0) t) →
      (∀ n ζ, kind n = Sum.inr (Sum.inl ζ) → ζ ∈ Icc (0 : ℝ) 1 ∧ time n ∈ Icc (0 : ℝ) t ∧ t - time n ≤ τ₀) →
      (∀ n, kind n = Sum.inr (Sum.inr ()) → time n ∈ Icc (max (t - H) 0) t) →
      ((∀ n ζ, kind n ≠ Sum.inr (Sum.inl ζ)) ∨ ∀ n, kind n ≠ Sum.inr (Sum.inr ())) →
      ∀ (φ₁ φ₂ : Phase d → ℝ≥0∞) (g : Fin m → Phase d → ℝ≥0∞) (Cw : ℝ), 0 ≤ Cw → Measurable φ₁ →
      Measurable φ₂ → (∀ n, Measurable (g n)) →
      (∀ n z, g n z ≤ ENNReal.ofReal Cw * ENNReal.ofReal (shearWeight w t z)) →
      (∀ n, Measurable fun Y : Config d N => (closedBall (0 : Pos d) (rad n)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf (src n) (kind n) Y (child n) (parent n) t (time n))) →
      (∫⋯∫⁻_(insert a₁ (insert a₂ (Finset.univ.image child))), (fun Y : Config d N =>
          φ₁ (Y a₁) * (φ₂ (Y a₂) * ((∏ n, g n (Y (child n))) * ∏ n, (closedBall (0 : Pos d) (rad n)).indicator 1
            (hitDiff K χ r₀ M δ H (alpha d e) f Zf (src n) (kind n) Y (child n) (parent n) t (time n)))))
        ∂(fun _ => (volume : Measure (Phase d)))) x ≤
        (∫⁻ z, φ₁ z) * ((∫⁻ z, φ₂ z) * ENNReal.ofReal (Cw ^ m * ∏ n, (C * rad n ^ d))) := by
  obtain ⟨τ₀, hτ₀, htree0⟩ := tree_estimate_u hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ χ hχ
  refine ⟨τ₀, hτ₀, ?_⟩
  intro r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨Ct, hCt, N₀, htree⟩ := htree0 r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  refine ⟨Ct, hCt.le, N₀, fun N hN H M hR t ht ext x hGx m hm a₁ a₂ child parent kind src time rad h12 hinj hc1 hc2
    hdesc ha1E ha2E hcE hsrc hrad hk0 hk1 hk2 hmix φ₁ φ₂ g Cw hCw hφ₁m hφ₂m hgm hg hIm => ?_⟩
  set S : Finset (Fin N) := Finset.univ.image child with hS
  have ha1S : a₁ ∉ S := by
    intro h
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 h
    exact hc1 n hn
  have ha2S : a₂ ∉ S := by
    intro h
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 h
    exact hc2 n hn
  have ha1S2 : a₁ ∉ insert a₂ S := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨h12, ha1S⟩
  set I : Fin m → Config d N → ℝ≥0∞ := fun n Y => (closedBall (0 : Pos d) (rad n)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf (src n) (kind n) Y (child n) (parent n) t (time n)) with hId
  set G : Config d N → ℝ≥0∞ := fun Y => (∏ n, g n (Y (child n))) * ∏ n, I n Y with hGd
  have hGm : Measurable G :=
    (Finset.measurable_prod _ fun n _ => (hgm n).comp (measurable_pi_apply (child n))).mul
      (Finset.measurable_prod _ fun n _ => hIm n)
  have hF2m : Measurable fun Y : Config d N => φ₂ (Y a₂) * G Y := (hφ₂m.comp (measurable_pi_apply a₂)).mul hGm
  have hFm : Measurable fun Y : Config d N => φ₁ (Y a₁) * (φ₂ (Y a₂) * G Y) :=
    (hφ₁m.comp (measurable_pi_apply a₁)).mul hF2m
  set W : Config d N → ℝ≥0∞ := fun Y => (∏ n, ENNReal.ofReal (shearWeight w t (Y (child n)))) * ∏ n, I n Y
    with hWd
  have hωm : Measurable fun z : Phase d => ENNReal.ofReal (shearWeight w t z) := by
    have hωc : Continuous fun z : Phase d => shearWeight w t z := by
      unfold shearWeight
      exact hw.2.1.continuous.comp (by fun_prop)
    exact ENNReal.measurable_ofReal.comp hωc.measurable
  have hWm : Measurable W :=
    (Finset.measurable_prod _ fun n _ => hωm.comp (measurable_pi_apply (child n))).mul
      (Finset.measurable_prod _ fun n _ => hIm n)
  change (∫⋯∫⁻_(insert a₁ (insert a₂ S)), (fun Y => φ₁ (Y a₁) * (φ₂ (Y a₂) * G Y)) ∂(fun _ => volume)) x ≤ _
  rw [lmarginal_insert _ hFm ha1S2 x]
  have hdesc' : ∀ n, (∀ n', child n' ≠ parent n) ∨ ∃ n' < n, child n' = parent n := by
    intro n
    rcases hdesc n with h | h | h
    · exact Or.inl fun n' => by rw [h]; exact hc1 n'
    · exact Or.inl fun n' => by rw [h]; exact hc2 n'
    · exact Or.inr h
  have hcard : (Finset.univ.image child ∪ Finset.univ.image parent).card ≤ 4 := by
    have hsub : Finset.univ.image child ∪ Finset.univ.image parent ⊆ insert a₁ (insert a₂ S) := by
      intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
      · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hk
        rcases hdesc n with h | h | ⟨n', -, h⟩
        · rw [h]; exact Finset.mem_insert_self _ _
        · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [← h]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.2
            ⟨n', Finset.mem_univ _, rfl⟩))
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_insert_le _ _).trans ?_
    refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
    have h2 : S.card ≤ m := by
      rw [hS]
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := child)
    omega
  have hinner : ∀ y₁ y₂, (∫⋯∫⁻_S, G ∂(fun _ => (volume : Measure (Phase d))))
      (Function.update (Function.update x a₁ y₁) a₂ y₂) ≤
        ENNReal.ofReal Cw ^ m * ENNReal.ofReal (∏ n, (Ct * rad n ^ d)) := by
    intro y₁ y₂
    have hle : G ≤ fun Y => ENNReal.ofReal Cw ^ m * W Y := fun Y => by
      calc G Y = (∏ n, g n (Y (child n))) * ∏ n, I n Y := rfl
        _ ≤ (∏ n, (ENNReal.ofReal Cw * ENNReal.ofReal (shearWeight w t (Y (child n))))) * ∏ n, I n Y := by
            gcongr with n _
            exact hg n _
        _ = ENNReal.ofReal Cw ^ m * W Y := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            simp only [hWd]
            ring
    refine (lmarginal_mono hle _).trans ?_
    rw [lmarginal_const_mul _ _ _ hWm]
    gcongr _ * ?_
    have hG1 : GoodEvent 1 e r₀ δ H M Zf t ext (Function.update x a₁ y₁) :=
      (goodEvent_update_of_notMem ha1E x y₁).2 hGx
    have hG2 : GoodEvent 1 e r₀ δ H M Zf t ext (Function.update (Function.update x a₁ y₁) a₂ y₂) :=
      (goodEvent_update_of_notMem ha2E _ y₂).2 hG1
    exact htree N hN H M hR t ht ext _ hG2 m (hm.trans (by norm_num)) child parent kind src time rad hinj hcard
      hdesc' hcE hsrc hrad hk0 hk1 hk2 hmix
  have hmid : ∀ y₁, (∫⋯∫⁻_(insert a₂ S), (fun Y => φ₁ (Y a₁) * (φ₂ (Y a₂) * G Y))
      ∂(fun _ => (volume : Measure (Phase d)))) (Function.update x a₁ y₁) ≤
      φ₁ y₁ * ((∫⁻ z, φ₂ z) * (ENNReal.ofReal Cw ^ m * ENNReal.ofReal (∏ n, (Ct * rad n ^ d)))) := by
    intro y₁
    have ha1' : a₁ ∉ insert a₂ S := ha1S2
    have ha2' : a₂ ∉ S := ha2S
    rw [lmarginal_mul_left_of_notMem _ ha1' φ₁ hF2m, Function.update_self]
    gcongr _ * ?_
    rw [lmarginal_insert _ hF2m ha2' (Function.update x a₁ y₁)]
    calc ∫⁻ y₂, (∫⋯∫⁻_S, (fun Y => φ₂ (Y a₂) * G Y) ∂(fun _ => (volume : Measure (Phase d))))
          (Function.update (Function.update x a₁ y₁) a₂ y₂)
        ≤ ∫⁻ y₂, φ₂ y₂ * (ENNReal.ofReal Cw ^ m * ENNReal.ofReal (∏ n, (Ct * rad n ^ d))) := by
          refine lintegral_mono fun y₂ => ?_
          rw [lmarginal_mul_left_of_notMem _ ha2' φ₂ hGm, Function.update_self]
          exact mul_le_mul' le_rfl (hinner y₁ y₂)
      _ = (∫⁻ z, φ₂ z) * (ENNReal.ofReal Cw ^ m * ENNReal.ofReal (∏ n, (Ct * rad n ^ d))) :=
          lintegral_mul_const _ hφ₂m
  calc ∫⁻ y₁, (∫⋯∫⁻_(insert a₂ S), (fun Y => φ₁ (Y a₁) * (φ₂ (Y a₂) * G Y))
        ∂(fun _ => (volume : Measure (Phase d)))) (Function.update x a₁ y₁)
      ≤ ∫⁻ y₁, φ₁ y₁ * ((∫⁻ z, φ₂ z) * (ENNReal.ofReal Cw ^ m * ENNReal.ofReal (∏ n, (Ct * rad n ^ d)))) :=
        lintegral_mono hmid
    _ = (∫⁻ y₁, φ₁ y₁) * ((∫⁻ z, φ₂ z) * (ENNReal.ofReal Cw ^ m * ENNReal.ofReal (∏ n, (Ct * rad n ^ d)))) :=
        lintegral_mul_const _ hφ₁m
    _ = (∫⁻ z, φ₁ z) * ((∫⁻ z, φ₂ z) * ENNReal.ofReal (Cw ^ m * ∏ n, (Ct * rad n ^ d))) := by
        rw [ENNReal.ofReal_mul (pow_nonneg hCw m), ENNReal.ofReal_pow hCw]

end KineticRiesz.Impl.LaneC.PropGradientAux
#print axioms KineticRiesz.Impl.LaneC.PropGradientAux.tree_end2_u
