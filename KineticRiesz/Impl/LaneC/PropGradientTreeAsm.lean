module

public import KineticRiesz.Impl.LaneC.PropGradientTreeInt
public import KineticRiesz.Impl.LaneC.PropGradientTreeCalm
public import KineticRiesz.Impl.LaneC.PropGradientTreePert

/-!
# S6 (sec:geometry#forest), assembly helpers

- `embedZ`: the configuration with the integrated labels `child n` set to `z n` and all other labels
  fixed at `Z`; `lmarginal_eq_embed` rewrites the marginal over `image child` as an integral over
  `Fin m → Phase d`.
- `hitDiff_form`: the three kinds of `hitDiff` in the common shape
  `X(x_i, v_i - a) + b - (X(x_j, v_j - a') + b')` (`a = ζ U` for velocity shifts, `b = E` for position shifts).
- `edge_lip`: the Lipschitz bound of the perturbation of one edge in the rescaled variables.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Exponents
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The configuration with the integrated labels replaced. -/
@[expose] def embedZ {N m : ℕ} (Z : Config d N) (child : Fin m → Fin N) (z : Fin m → Phase d) : Config d N :=
  fun k => if h : ∃ n, child n = k then z h.choose else Z k

theorem embedZ_child {N m : ℕ} (Z : Config d N) {child : Fin m → Fin N}
    (hinj : Function.Injective child) (z : Fin m → Phase d) (n : Fin m) :
    embedZ Z child z (child n) = z n := by
  have h : ∃ n', child n' = child n := ⟨n, rfl⟩
  simp only [embedZ, h, dif_pos]
  rw [hinj h.choose_spec]

theorem embedZ_off {N m : ℕ} (Z : Config d N) (child : Fin m → Fin N) (z : Fin m → Phase d)
    {k : Fin N} (hk : ∀ n, child n ≠ k) : embedZ Z child z k = Z k := by
  have h : ¬ ∃ n, child n = k := fun ⟨n, hn⟩ => hk n hn
  simp only [embedZ, h, dif_neg, not_false_eq_true]

theorem embedZ_agree {N m : ℕ} (Z : Config d N) (child : Fin m → Fin N) (z : Fin m → Phase d) :
    ∀ k ∉ Finset.univ.image child, embedZ Z child z k = Z k := by
  intro k hk
  refine embedZ_off Z child z fun n hn => hk ?_
  rw [← hn]; exact Finset.mem_image_of_mem _ (Finset.mem_univ n)

/-- Transport of the marginal over the integrated labels. -/
theorem lmarginal_eq_embed {N m : ℕ} (Z : Config d N) {child : Fin m → Fin N}
    (hinj : Function.Injective child) (F : Config d N → ℝ≥0∞) :
    (∫⋯∫⁻_(Finset.univ.image child), F ∂(fun _ => (volume : Measure (Phase d)))) Z =
      ∫⁻ z : Fin m → Phase d, F (embedZ Z child z) := by
  set s := Finset.univ.image child with hs
  have hmem : ∀ n, child n ∈ s := fun n => Finset.mem_image_of_mem _ (Finset.mem_univ n)
  let e : Fin m ≃ s := Equiv.ofBijective (fun n => ⟨child n, hmem n⟩)
    ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨k, hk⟩ => by
      obtain ⟨n, -, hn⟩ := Finset.mem_image.1 hk
      exact ⟨n, Subtype.ext hn⟩⟩
  have he : ∀ n, (e n : Fin N) = child n := fun n => rfl
  have hmp := measurePreserving_piCongrLeft (fun _ : s => (volume : Measure (Phase d))) e
  unfold lmarginal
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hvol : (Measure.pi fun _ : Fin m => (volume : Measure (Phase d))) = volume := rfl
  rw [hvol]
  congr 1
  funext z
  congr 1
  funext k
  unfold Function.updateFinset
  by_cases hk : k ∈ s
  · rw [dif_pos hk]
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 hk
    subst hn
    have h1 : (⟨child n, hk⟩ : s) = e n := Subtype.ext (he n).symm
    rw [h1, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, embedZ_child Z hinj]
  · rw [dif_neg hk, embedZ_off]
    intro n hn; exact hk (hn ▸ hmem n)

/-- Coordinates of the embedded configurations move at most like the rescaled variables. -/
theorem embedZ_le {N m : ℕ} (Z : Config d N) {child : Fin m → Fin N}
    (hinj : Function.Injective child) {H : ℝ} (hH : 0 < H) (z z' : Fin m → Phase d) (k : Fin N) :
    ‖(embedZ Z child z k).1 - (embedZ Z child z' k).1‖ ≤ H * ‖unscale H z - unscale H z'‖ ∧
      ‖(embedZ Z child z k).2 - (embedZ Z child z' k).2‖ ≤ ‖unscale H z - unscale H z'‖ := by
  by_cases hk : ∃ n, child n = k
  · obtain ⟨n, rfl⟩ := hk
    rw [embedZ_child Z hinj, embedZ_child Z hinj]
    exact le_of_unscale hH z z' n
  · push_neg at hk
    rw [embedZ_off Z child z hk, embedZ_off Z child z' hk]
    simp only [sub_self, norm_zero]
    exact ⟨by positivity, norm_nonneg _⟩

/-- Velocity part of a shift (`ζ U` for the velocity shift, `0` otherwise). -/
@[expose] def shiftA (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (src : Finset (Fin N))
    (kind : HitKind) (Y : Config d N) (i j : Fin N) (t : ℝ) : Pos d :=
  match kind with
  | Sum.inr (Sum.inl ζ) => ζ • Ushift K χ r₀ M δ H α f Zf src Y i j t
  | _ => 0

/-- Position part of a shift (`E` for the position shift, `0` otherwise). -/
@[expose] def shiftB (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (src : Finset (Fin N))
    (kind : HitKind) (Y : Config d N) (i j : Fin N) (t u : ℝ) : Pos d :=
  match kind with
  | Sum.inr (Sum.inr _) => Eshift K χ r₀ M δ H α f Zf src Y i j t u
  | _ => 0

theorem hitDiff_form (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (src : Finset (Fin N)) (kind : HitKind) (Y : Config d N) (i j : Fin N) (t u : ℝ) :
    hitDiff K χ r₀ M δ H α f Zf src kind Y i j t u =
      (flowAt Zf u t ((Y i).1, (Y i).2 - shiftA K χ r₀ M δ H α f Zf src kind Y i j t)).1 +
        shiftB K χ r₀ M δ H α f Zf src kind Y i j t u -
      ((flowAt Zf u t ((Y j).1, (Y j).2 - shiftA K χ r₀ M δ H α f Zf src kind Y j i t)).1 +
        shiftB K χ r₀ M δ H α f Zf src kind Y j i t u) := by
  rcases kind with _ | _ | _ <;>
    simp [hitDiff, shiftA, shiftB, Xtilde, Xhat]

/-- **Edge Lipschitz bound.** For the edge from `l` to `p` (both coordinates of the embedded
configuration), if the shift parts are `εa`- and `εb`-Lipschitz in the rescaled variables, the
perturbation `P` is `(2τ εa + 2 Cr τ² (H + 1 + εa) + 2 εb)`-Lipschitz there. -/
theorem edge_lip {N m : ℕ} (Z : Config d N) {child : Fin m → Fin N}
    (hinj : Function.Injective child) {X : Phase d → Pos d} {H τ Cr εa εb : ℝ} (hH : 0 < H)
    (hτ : 0 ≤ τ) (hCr : 0 ≤ Cr) (hεa : 0 ≤ εa)
    (hrow : ∀ z z' : Phase d,
      ‖(X z - z.1 + τ • z.2) - (X z' - z'.1 + τ • z'.2)‖ ≤ Cr * τ ^ 2 * ‖z - z'‖)
    (l p : Fin N) (aL aP bL bP : Config d N → Pos d)
    (haL : ∀ z z', ‖aL (embedZ Z child z) - aL (embedZ Z child z')‖ ≤ εa * ‖unscale H z - unscale H z'‖)
    (haP : ∀ z z', ‖aP (embedZ Z child z) - aP (embedZ Z child z')‖ ≤ εa * ‖unscale H z - unscale H z'‖)
    (hbL : ∀ z z', ‖bL (embedZ Z child z) - bL (embedZ Z child z')‖ ≤ εb * ‖unscale H z - unscale H z'‖)
    (hbP : ∀ z z', ‖bP (embedZ Z child z) - bP (embedZ Z child z')‖ ≤ εb * ‖unscale H z - unscale H z'‖)
    (z z' : Fin m → Phase d) :
    let Y := embedZ Z child z
    let Y' := embedZ Z child z'
    ‖((X ((Y l).1, (Y l).2 - aL Y) + bL Y - (X ((Y p).1, (Y p).2 - aP Y) + bP Y)) -
        (((Y l).1 - (Y p).1) - τ • ((Y l).2 - (Y p).2))) -
      ((X ((Y' l).1, (Y' l).2 - aL Y') + bL Y' - (X ((Y' p).1, (Y' p).2 - aP Y') + bP Y')) -
        (((Y' l).1 - (Y' p).1) - τ • ((Y' l).2 - (Y' p).2)))‖ ≤
      (2 * τ * εa + 2 * Cr * τ ^ 2 * (H + 1 + εa) + 2 * εb) * ‖unscale H z - unscale H z'‖ := by
  intro Y Y'
  set Δ := ‖unscale H z - unscale H z'‖ with hΔ
  have hΔ0 : 0 ≤ Δ := norm_nonneg _
  have h := pert_lip (X := X) hτ hrow (Y l) (Y p) (Y' l) (Y' p) (aL Y) (aP Y) (bL Y) (bP Y)
    (aL Y') (aP Y') (bL Y') (bP Y')
  have hq : ∀ k (a a' : Config d N → Pos d),
      (∀ z z', ‖a (embedZ Z child z) - a (embedZ Z child z')‖ ≤
        εa * ‖unscale H z - unscale H z'‖) →
      ‖(((Y k).1, (Y k).2 - a Y) : Phase d) - ((Y' k).1, (Y' k).2 - a Y')‖ ≤ (H + 1 + εa) * Δ := by
    intro k a _ ha
    obtain ⟨h1, h2⟩ := embedZ_le Z hinj hH z z' k
    have h3 := ha z z'
    rw [Prod.mk_sub_mk, Prod.norm_mk]
    refine max_le ?_ ?_
    · nlinarith
    · have e : (Y k).2 - a Y - ((Y' k).2 - a Y') = ((Y k).2 - (Y' k).2) - (a Y - a Y') := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      nlinarith
  have hl := hq l aL aL haL
  have hp := hq p aP aP haP
  have hal := haL z z'
  have hap := haP z z'
  have hbl := hbL z z'
  have hbp := hbP z z'
  refine h.trans ?_
  have hτ2 : 0 ≤ Cr * τ ^ 2 := by positivity
  have e1 : τ * (‖aL Y - aL Y'‖ + ‖aP Y - aP Y'‖) ≤ τ * (2 * εa * Δ) := by
    refine mul_le_mul_of_nonneg_left ?_ hτ; linarith
  have e2 : Cr * τ ^ 2 * (‖(((Y l).1, (Y l).2 - aL Y) : Phase d) - ((Y' l).1, (Y' l).2 - aL Y')‖ +
      ‖(((Y p).1, (Y p).2 - aP Y) : Phase d) - ((Y' p).1, (Y' p).2 - aP Y')‖) ≤
      Cr * τ ^ 2 * (2 * ((H + 1 + εa) * Δ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hτ2; linarith
  nlinarith

/-- A product of `{0,1}` indicators is the indicator of the intersection. -/
theorem prod_indicator_ball {m : ℕ} {α : Type*} (D : Fin m → α → Pos d) (rad : Fin m → ℝ) (z : α) :
    ∏ n, (closedBall (0 : Pos d) (rad n)).indicator (1 : Pos d → ℝ≥0∞) (D n z) =
      {z | ∀ n, ‖D n z‖ ≤ rad n}.indicator 1 z := by
  by_cases h : ∀ n, ‖D n z‖ ≤ rad n
  · rw [Set.indicator_of_mem (show z ∈ {z | ∀ n, ‖D n z‖ ≤ rad n} from h)]
    refine Finset.prod_eq_one fun n _ => ?_
    rw [Set.indicator_of_mem (by rw [mem_closedBall_zero_iff]; exact h n)]; rfl
  · rw [Set.indicator_of_notMem (show z ∉ {z | ∀ n, ‖D n z‖ ≤ rad n} from h)]
    push_neg at h
    obtain ⟨n, hn⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
    rw [Set.indicator_of_notMem (by rw [mem_closedBall_zero_iff]; exact not_le.2 hn)]

end KineticRiesz.Impl.LaneC.PropGradientAux
