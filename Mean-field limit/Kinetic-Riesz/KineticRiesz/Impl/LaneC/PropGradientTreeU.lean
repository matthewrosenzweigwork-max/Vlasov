module

public import KineticRiesz.Impl.LaneC.PropGradientTreeEdge
public import KineticRiesz.Impl.LaneC.ShiftsUD
public import KineticRiesz.Impl.LaneC.ShiftsED
public import KineticRiesz.Impl.LaneC.ShiftsAdd
public import KineticRiesz.Impl.LaneC.ShiftsUDVal
public import KineticRiesz.Impl.LaneC.LemFieldderShiftPos
public import KineticRiesz.Impl.LaneC.LemFieldderRow
public import KineticRiesz.Impl.LaneC.LemFieldderShiftCond
public import KineticRiesz.Impl.LaneB.Vacuum

/-!
# S6U = sec:geometry#forest, the tree estimate with a uniform velocity-lag constant (source l.2095-2137)

**tau0-uniform copy of `PropGradientTree.tree_estimate` (PRD-78).** The staged `tree_estimate` states `∃ τ₀` after `r₀`.
Its proof picks `τ₀ = 1/(1024 (Cr + 1))` with `Cr` the maximum of the `row_lip` / `flowAt_row` constants, which do not
mention `r₀, e, κ, K₀, δ`. Here the statement is `∃ τ₀ > 0, ∀ r₀ e κ K₀ δ …`; everything else (hypotheses, conclusion, proof
after the choice of `τ₀`) is the S6 text. The staged S6 module is untouched; this is a new module.
Original docstring: `tree_estimate` has exactly the type of the accepted interface `Workers/B/shared/S6_interface.lean.txt`
(proposition body byte-identical). Route: rescale `(x, v) ↦ (x/H, v)`; per edge, output `D/H`, `D/τ` or the
relative position (`forest_vol`, triangular antilipschitz bound, Haar volume); average over velocity centres
against the envelope of `ω²` (`forest_int`). Reused (staged, lane C): `shift_UD`, `shift_ED`,
`good_add_sources`, `row_lip`, `flowAt_row`, `calm_nonneg'`, `eventually_small`, `regime_basic`; (lane B):
`envelope_L1_Linfty`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **S6U, the tree estimate with `τ₀` uniform in `r₀, e, κ, K₀, δ`** (sec:geometry#forest, l.2095-2137). -/
theorem tree_estimate_u :
  ∀ (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ),
  ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e),
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
    ∀ (ext : Finset (Fin N)) (Z : Config d N), GoodEvent 1 e r₀ δ H M Zf t ext Z →
    ∀ m : ℕ, m ≤ 3 →
    ∀ (child parent : Fin m → Fin N) (kind : Fin m → HitKind) (src : Fin m → Finset (Fin N))
      (time rad : Fin m → ℝ),
    -- forest on at most four points, listed in order of descent: each parent is a fixed root or an earlier child
    Function.Injective child →
    (Finset.univ.image child ∪ Finset.univ.image parent).card ≤ 4 →
    (∀ n, (∀ n', child n' ≠ parent n) ∨ ∃ n' < n, child n' = parent n) →
    -- exterior good event: integrated labels are not exterior; each shift adds ≤ 10 sources
    (∀ n, child n ∉ ext) → (∀ n, (src n \ ext).card ≤ 10) →
    -- radii (hits 2r, unshifted 2L or 3L, all ≤ 3)
    (∀ n, 0 < rad n ∧ rad n ≤ 3) →
    -- times: unshifted and position-shifted lags ≤ H; velocity-shifted lags ≤ τ₀, ζ ∈ [0,1]
    (∀ n, kind n = Sum.inl () → time n ∈ Icc (max (t - H) 0) t) →
    (∀ n ζ, kind n = Sum.inr (Sum.inl ζ) → ζ ∈ Icc (0 : ℝ) 1 ∧ time n ∈ Icc (0 : ℝ) t ∧ t - time n ≤ τ₀) →
    (∀ n, kind n = Sum.inr (Sum.inr ()) → time n ∈ Icc (max (t - H) 0) t) →
    -- either the velocity case or the position case (H = h), not mixed
    ((∀ n ζ, kind n ≠ Sum.inr (Sum.inl ζ)) ∨ ∀ n, kind n ≠ Sum.inr (Sum.inr ())) →
    (∫⋯∫⁻_(Finset.univ.image child), (fun Y : Config d N =>
        (∏ n, ENNReal.ofReal (shearWeight w t (Y (child n)))) *
          ∏ n, (closedBall (0 : Pos d) (rad n)).indicator 1
            (hitDiff K χ r₀ M δ H (alpha d e) f Zf (src n) (kind n) Y (child n) (parent n) t (time n)))
      ∂(fun _ => (volume : Measure (Phase d)))) Z ≤
      ENNReal.ofReal (∏ n, C * rad n ^ d)
:= by
  intro hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ χ hχ
  have hd : 2 ≤ d := by omega
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨Cr1, hCr1, hrowL⟩ := LemFieldderAux.row_lip hd hKreg hs0 hK hrange hw hf hZ
  obtain ⟨Cr2, hCr2, hrowA⟩ := LemFieldderAux.flowAt_row hd hKreg hs0 hK hrange hw hf hZ
  set Cr := max Cr1 Cr2 with hCrdef
  have hCr0 : 0 ≤ Cr := le_trans hCr1 (le_max_left _ _)
  refine ⟨1 / (1024 * (Cr + 1)), by positivity, ?_⟩
  intro r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨CU, hCU, NU, hU⟩ := shift_UD hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ
    χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨CE, hCE, NE, hE⟩ := shift_ED hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ
    χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨NG, hG2⟩ := good_add_sources hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ
    r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨Cenv, Menv, -, -, henv⟩ := KineticRiesz.Impl.LaneB.Vacuum.envelope_L1_Linfty hw
  obtain ⟨μv, hμm, hμi, hμb, -, hμω⟩ := henv 1 zero_le_one
  obtain ⟨N₁, hN₁⟩ := LemFieldderAux.eventually_small CU (1 / 1024) δ (by norm_num) hδ0
  obtain ⟨N₂, hN₂⟩ := LemFieldderAux.eventually_small CE (1 / 1024) δ (by norm_num) hδ0
  obtain ⟨N₃, hN₃⟩ := LemFieldderAux.eventually_small 1 (1 / (1024 * (Cr + 1))) (4 * κ)
    (by positivity) (by positivity)
  set C₂ : ℝ := 2 * CU + 1 with hC₂def
  have hC₂ : 0 ≤ C₂ := by linarith
  set cB := volume (closedBall (0 : Pos d) 1) with hcB
  have hI : cB⁻¹ * ∫⁻ v, ENNReal.ofReal (μv v) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (measure_closedBall_pos volume _ one_pos).ne')
      hμi.lintegral_lt_top.ne
  set Kc : ℝ := (cB⁻¹ * ∫⁻ v, ENNReal.ofReal (μv v)).toReal with hKcdef
  have hKc0 : 0 ≤ Kc := ENNReal.toReal_nonneg
  set Afun : ℕ → ℝ := fun m => (forest_vol d m).choose with hAfun
  have hA : ∀ m, 0 < Afun m := fun m => (forest_vol d m).choose_spec.1
  set Asum := ∑ m ∈ Finset.range 4, Afun m with hAsum
  have hAsum0 : 0 ≤ Asum := Finset.sum_nonneg fun m _ => (hA m).le
  have hX0 : 0 ≤ (3 + C₂) ^ d := pow_nonneg (by linarith) d
  refine ⟨(Kc + 1) * Asum * (3 + C₂) ^ d + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by linarith) hAsum0) hX0) one_pos,
    max (max (max NU NE) (max NG N₁)) (max N₂ (max N₃ 2)), ?_⟩
  intro N hN H M hR t ht ext Z hGZ m hm child parent kind src time rad hinj hcard4 hdesc hext hsrc hrad
    hk0 hk1 hk2 hmix
  obtain ⟨⟨⟨hNU, hNE⟩, hNG, hN1'⟩, hN2', hN3', hNn⟩ := by simpa only [max_le_iff] using hN
  obtain ⟨-, hM0, hH0, -, hH1, -, -, -⟩ := regime_basic hκ hR
  have hHk : H ≤ (N : ℝ) ^ (-κ) := by
    have hR' := hR
    obtain ⟨-, -, -, -, -, -, -, hHk, -⟩ := hR'
    exact hHk
  set η : ℝ := (N : ℝ) ^ (-(δ / 4)) with hηdef
  have hη0 : 0 ≤ η := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hCUη : CU * η ≤ 1 / 1024 := hN₁ N hN1'
  have hCEη : CE * η ≤ 1 / 1024 := hN₂ N hN2'
  have hHs : H ≤ 1 / (1024 * (Cr + 1)) := by
    have := hN₃ N hN3'
    rw [show -(4 * κ / 4) = -κ by ring, one_mul] at this
    exact hHk.trans this
  have hCrH : Cr * H ≤ 1 / 1024 := crle hCr0 hH0.le hHs
  -- the good event on every configuration agreeing with `Z` off the integrated labels
  have hGY : ∀ n (Y : Config d N), (∀ k ∉ Finset.univ.image child, Y k = Z k) →
      GoodEvent 2 e r₀ δ H M Zf t (src n) Y := by
    intro n Y hY
    have hagree : ∀ k ∈ ext, Y k = Z k := fun k hk => hY k fun hk' => by
      obtain ⟨n', -, rfl⟩ := Finset.mem_image.1 hk'
      exact hext n' hk
    have hG := hG2 N hNG H M hR t ht ext (src n \ ext) (hsrc n) Z Y hagree hGZ
    refine goodEvent_mono hNn hH0.le hM0 ht.1 (fun k hk => ?_) hG
    by_cases hke : k ∈ ext
    · exact Finset.mem_union_left _ hke
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, hke⟩)
  -- times
  have htime : ∀ n, 0 ≤ time n ∧ time n ≤ t ∧ t - time n ≤ 1 / (1024 * (Cr + 1)) := by
    intro n
    rcases hkn : kind n with ⟨⟩ | ζ | ⟨⟩
    · have h := hk0 n hkn
      exact ⟨le_trans (le_max_right _ _) h.1, h.2, by linarith [le_max_left (t - H) 0, h.1]⟩
    · obtain ⟨-, h, h'⟩ := hk1 n ζ hkn
      exact ⟨h.1, h.2, h'⟩
    · have h := hk2 n hkn
      exact ⟨le_trans (le_max_right _ _) h.1, h.2, by linarith [le_max_left (t - H) 0, h.1]⟩
  -- the edge bounds
  have hedge : ∀ n, (∀ z z' : Fin m → Phase d,
      ‖(hitDiff K χ r₀ M δ H (alpha d e) f Zf (src n) (kind n) (embedZ Z child z) (child n) (parent n) t
          (time n) - (((embedZ Z child z (child n)).1 - (embedZ Z child z (parent n)).1) -
            (t - time n) • ((embedZ Z child z (child n)).2 - (embedZ Z child z (parent n)).2))) -
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf (src n) (kind n) (embedZ Z child z') (child n) (parent n)
          t (time n) - (((embedZ Z child z' (child n)).1 - (embedZ Z child z' (parent n)).1) -
            (t - time n) • ((embedZ Z child z' (child n)).2 - (embedZ Z child z' (parent n)).2)))‖ ≤
        1 / 16 * max H (t - time n) * ‖unscale H z - unscale H z'‖) ∧
      (H < t - time n → ∀ z : Fin m → Phase d,
      ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf (src n) (kind n) (embedZ Z child z) (child n) (parent n) t
          (time n) - (((embedZ Z child z (child n)).1 - (embedZ Z child z (parent n)).1) -
            (t - time n) • ((embedZ Z child z (child n)).2 - (embedZ Z child z (parent n)).2))‖ ≤
        C₂ * (t - time n)) := by
    intro n
    obtain ⟨ht0, htt, hts⟩ := htime n
    have huT : time n ∈ Icc (0 : ℝ) T := ⟨ht0, htt.trans ht.2⟩
    refine edge_bound K χ r₀ M δ H (alpha d e) f Zf (src n) Z hinj hH0 hH1 htt hCr0 hCrH
      (crle hCr0 (by linarith) hts) hCU.le hCUη hCEη hη0 hCE.le ?_ ?_ (kind n) (child n) (parent n)
      ?_ ?_ ?_
    · intro z z'
      exact (row_conv (X := fun q => (flowAt Zf (time n) t q).1) (hrowL (time n) huT t ht) z z').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (norm_nonneg _))
    · intro z
      exact (row_conv0 (X := fun q => (flowAt Zf (time n) t q).1) z (hrowA (time n) huT t ht z).2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    · intro hkn
      have h := hk0 n hkn
      linarith [le_max_left (t - H) 0, h.1]
    · intro ζ hkn
      obtain ⟨hζ, -, -⟩ := hk1 n ζ hkn
      refine ⟨hζ, fun i j z z' => ?_, fun i j z => ?_⟩
      · exact lip_of_calm_sum (fun Y => Ushift K χ r₀ M δ H (alpha d e) f Zf (src n) Y i j t) Z hinj hm
          hH0 (fun Y hY => (hU N hNU H M hR t ht (src n) 2 le_rfl Y (hGY n Y hY) i j).2) z z'
      · exact (hU N hNU H M hR t ht (src n) 2 le_rfl _ (hGY n _ (embedZ_agree Z child z)) i j).1
    · intro hkn
      have hI2 := hk2 n hkn
      have hτH : t - time n ≤ H := by linarith [le_max_left (t - H) 0, hI2.1]
      refine ⟨hτH, fun i j z z' => ?_⟩
      refine lip_of_calm_sum (fun Y => Eshift K χ r₀ M δ H (alpha d e) f Zf (src n) Y i j t (time n)) Z
        hinj hm hH0 (fun Y hY => ?_) z z'
      obtain ⟨-, Lx, Lv, -, -, -, hx, hv, -, -, -, hsx, hsv, -, -⟩ :=
        hE N hNE H M hR t ht (src n) 2 le_rfl Y (hGY n Y hY) i j (time n) hI2
      refine ⟨Lx, Lv, hx, hv, ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have a := mul_le_mul_of_nonneg_left hsx hH0.le
      have b := mul_le_mul_of_nonneg_left hτH (mul_nonneg hCE.le hη0)
      nlinarith
  -- the integrand
  set D : Fin m → (Fin m → Phase d) → Pos d := fun n z =>
    hitDiff K χ r₀ M δ H (alpha d e) f Zf (src n) (kind n) (embedZ Z child z) (child n) (parent n) t
      (time n) with hDdef
  set S : Set (Fin m → Phase d) := {z | ∀ n, ‖D n z‖ ≤ rad n} with hSdef
  have hDc : ∀ n, Continuous (D n) := by
    intro n
    have hc := continuous_embedZ Z child (d := d)
    have h1 := (continuous_apply (child n)).comp hc
    have h2 := (continuous_apply (parent n)).comp hc
    have hL : Continuous (fun z : Fin m → Phase d =>
        ((embedZ Z child z (child n)).1 - (embedZ Z child z (parent n)).1) -
          (t - time n) • ((embedZ Z child z (child n)).2 - (embedZ Z child z (parent n)).2)) :=
      (h1.fst.sub h2.fst).sub ((h1.snd.sub h2.snd).const_smul (t - time n))
    have hP := continuous_of_le_mul (continuous_unscale (d := d) (m := m) H)
      (f := fun z : Fin m → Phase d => D n z -
        (((embedZ Z child z (child n)).1 - (embedZ Z child z (parent n)).1) -
          (t - time n) • ((embedZ Z child z (child n)).2 - (embedZ Z child z (parent n)).2)))
      (K := 1 / 16 * max H (t - time n)) (fun a b => by
        rw [dist_eq_norm, dist_eq_norm]; exact (hedge n).1 a b)
    exact (hP.add hL).congr fun z => sub_add_cancel _ _
  have hS : MeasurableSet S := by
    rw [hSdef, Set.ofPred_forall]
    exact (isClosed_iInter fun n => isClosed_le (hDc n).norm continuous_const).measurableSet
  have hεm : (1 / 16 : ℝ) * 2 ^ (m + 1) ≤ 1 := by
    have : (2 : ℝ) ^ (m + 1) ≤ 16 := by
      calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 16 := by norm_num
    linarith
  have hvol : ∀ vc : Fin m → Pos d,
      volume {z : Fin m → Phase d | z ∈ S ∧ ∀ i, ‖(z i).2 - vc i‖ ≤ 1} ≤
        ∏ n, ENNReal.ofReal (Afun m * (3 + C₂) ^ d * rad n ^ d) := by
    intro vc
    refine (forest_vol d m).choose_spec.2 (H := H) (ε := 1 / 16) (C₂ := C₂)
      (τ := fun n => t - time n) (rad := rad) (D := D)
      (px := fun n z => (embedZ Z child z (parent n)).1) (pv := fun n z => (embedZ Z child z (parent n)).2)
      vc (fun n => if h : ∃ n', child n' = parent n then vc h.choose else (Z (parent n)).2)
      hH0 (by norm_num) hεm hC₂ (fun n => by linarith [(htime n).2.1]) (fun n => (hrad n).1)
      (fun n => ?_) (fun n z z' => ?_) (fun n hlt z => ?_) (fun n z hz => ?_)
    · rcases hdesc n with hroot | ⟨n', hn', hcp⟩
      · exact Or.inl ⟨(Z (parent n)).1, (Z (parent n)).2, fun z => by
          simp only [embedZ_off Z child z hroot, and_self]⟩
      · refine Or.inr ⟨n', hn', fun z => ?_⟩
        simp only [← hcp, embedZ_child Z hinj, and_self]
    · have h := (hedge n).1 z z'
      simp only [embedZ_child Z hinj] at h
      exact h
    · have h := (hedge n).2 hlt z
      simp only [embedZ_child Z hinj] at h
      exact h
    · by_cases h : ∃ n', child n' = parent n
      · simp only [dif_pos h]
        have e : embedZ Z child z (parent n) = z h.choose := dif_pos h
        rw [e]; exact hz _
      · simp only [dif_neg h]
        rw [embedZ_off Z child z (fun n' hn' => h ⟨n', hn'⟩), sub_self, norm_zero]
        exact zero_le_one
  have hω : ∀ (x v vc : Pos d), ‖v - vc‖ ≤ 1 → shearWeight w t (x, v) ≤ μv vc :=
    fun x v vc h => hμω t x vc v h
  have hint := forest_int (shearWeight w t) μv hμm hω S hS _ hvol
  have hKc : cB⁻¹ * ∫⁻ v, ENNReal.ofReal (μv v) = ENNReal.ofReal Kc := (ENNReal.ofReal_toReal hI).symm
  rw [lmarginal_eq_embed Z hinj]
  calc ∫⁻ z : Fin m → Phase d, (∏ n, ENNReal.ofReal (shearWeight w t (embedZ Z child z (child n)))) *
        ∏ n, (closedBall (0 : Pos d) (rad n)).indicator 1
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf (src n) (kind n) (embedZ Z child z) (child n) (parent n)
            t (time n))
      = ∫⁻ z : Fin m → Phase d, (∏ n, ENNReal.ofReal (shearWeight w t (z n))) * S.indicator 1 z := by
        refine lintegral_congr fun z => ?_
        simp only [embedZ_child Z hinj]
        exact congrArg _ (prod_indicator_ball D rad z)
    _ ≤ (cB⁻¹ * ∫⁻ v, ENNReal.ofReal (μv v)) ^ m *
          ∏ n, ENNReal.ofReal (Afun m * (3 + C₂) ^ d * rad n ^ d) := hint
    _ = ∏ n : Fin m, ENNReal.ofReal (Kc * (Afun m * (3 + C₂) ^ d * rad n ^ d)) := by
        have hpow : ENNReal.ofReal Kc ^ m = ∏ _n : Fin m, ENNReal.ofReal Kc := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hKc, hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun n _ => ?_
        rw [ENNReal.ofReal_mul hKc0]
    _ ≤ ∏ n : Fin m, ENNReal.ofReal (((Kc + 1) * Asum * (3 + C₂) ^ d + 1) * rad n ^ d) := by
        refine Finset.prod_le_prod' fun n _ => ENNReal.ofReal_le_ofReal ?_
        have hR0 : 0 ≤ rad n ^ d := pow_nonneg (hrad n).1.le d
        have hAm : Afun m ≤ Asum :=
          Finset.single_le_sum (fun i _ => (hA i).le) (Finset.mem_range.2 (by omega))
        have h1 : Kc * Afun m ≤ (Kc + 1) * Asum := by nlinarith [hA m]
        calc Kc * (Afun m * (3 + C₂) ^ d * rad n ^ d) = Kc * Afun m * (3 + C₂) ^ d * rad n ^ d := by ring
          _ ≤ (Kc + 1) * Asum * (3 + C₂) ^ d * rad n ^ d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hX0) hR0
          _ ≤ ((Kc + 1) * Asum * (3 + C₂) ^ d + 1) * rad n ^ d := by rw [add_mul, one_mul]; linarith
    _ = ENNReal.ofReal (∏ n, ((Kc + 1) * Asum * (3 + C₂) ^ d + 1) * rad n ^ d) :=
        (ENNReal.ofReal_prod_of_nonneg fun n _ =>
          mul_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by linarith) hAsum0) hX0)
            one_pos).le (pow_nonneg (hrad n).1.le d)).symm

end KineticRiesz.Impl.LaneC.PropGradientAux
