module
public import KineticRiesz.Pro.ClassSmall

/-! Uniform deterministic acceleration errors on the event of survival. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneF
variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s c T Tst : ℝ}
variable {μ h : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {ζ : Pos d → ℝ}
variable {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
variable {β η lam A A' A'' R θ : ℝ}

theorem approx_acceleration (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hp : 2 ≤ d - q) (hq0 : 0 < q)
    (hP : PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    {K : Set (Pos d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hT0 : 0 < T) (hTT : T ≤ Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s μ)
    (hb : BumpWith q hq c h μ) (hΦ : IsRieszCharSol s μ T Φ)
    (hζ : IsCompCutoff s q hq μ Tst ζ) (Csp M V W : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ N, 0 ≤ e N) ∧
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq μ ζ N (sd N) Tst Ψ →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, |compDens μ Ψ j t y| ≤ M) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, compDens μ Ψ j t y ≠ 0 → ‖y‖ ≤ V) →
    (∀ j, (nG N : ℝ) * gridWeight N (sd N) j ≤ W) →
    ∀ Y S acc, survivors s hq lam A A' A'' K δ T Csp N (m N) (sd N) Y S acc →
    ∀ x ∈ S, ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
      ‖acc t x i - rieszField s ((pushDensity μ Φ t).map Prod.fst) (Y t x i).1‖ ≤
        e N + ‖fluct s hq N (sd N) μ Ψ t i (Y t x i) (Y t x)‖ := by
  obtain ⟨_,_,_,_,Φr,hΦr,_⟩ := id hζ
  obtain ⟨eF, heF, hF0, hF⟩ := close_compField hd hs0 hsd hq0 hP hG
    (hT0.trans_le hTT) hTst hb hΦr hζ V
  obtain ⟨eS, heS, hS⟩ := LemEstSelf.lemEst_self q s hs0 hq (d-q) (orbitExcess d q s)
    β η lam A A' A'' R θ nG sd (fun _ => ⟨hP,m,hG⟩) K hK δ hδ 0
  obtain ⟨hβ,_,_,hl,_,_,_,_,_,_,_,_,_,_,_,hA,_⟩ := hP
  have hQ := quadrature_bound (μ := μ) (T := T) (Csp := Csp) (A' := A') (A'' := A'')
    hq hs0 hsd hp hq0 hβ hl hA hG hK hδ 1
  have hn := ThClassFbGrowth.tendsto_nG hG hβ hl
  have hinv := tendsto_inv_atTop_zero.comp hn
  refine ⟨fun N => (nG N : ℝ)⁻¹ + |eS N| + eF N +
    (nG N : ℝ)⁻¹ * |W| * |M * fieldConst d s V|, ?_, fun N => by
      have := hF0 N
      positivity, ?_⟩
  · simpa only [Function.comp_def, zero_add, abs_zero, zero_mul] using
      ((hinv.add heS.abs).add heF).add ((hinv.mul_const |W|).mul_const |M * fieldConst d s V|)
  filter_upwards [hQ, hF, hS, hn.eventually (eventually_gt_atTop 0)] with N hQn hFn hSn hn'
  intro Ψ hΨ hM hV hW Y S acc hsurv x hx i t ht
  have ht' : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT⟩
  have hm (j) : Measurable (compDens μ Ψ j t) := by
    obtain ⟨_, _, h⟩ := hΨ.regular
    exact (h j t ht').1.continuous.measurable
  have hsd' : s + 1 < (d:ℝ) := by linarith
  have hd' : 1 ≤ d := by omega
  have hI (j) := LemEstInv.compDens_rot_invariant hd' hs0 hsd' hb hζ hΨ j t ht'
  have hQ' := hQn Y S acc hsurv Ψ x hx i t ht M V hm hI (hM t ht) (hV t ht)
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one] at hQ'
  have hF' := hFn Ψ hΨ t ht' (hV t ht) (Y t x i).1
  have heq : Φ t = Φr t := KineticRiesz.LaneA.rieszCharSol_eqOn_of_bump hd hs0 hsd hb hΦ
      (KineticRiesz.LaneA.rieszCharSol_mono hΦr hTT) t ht
  unfold pushDensity at hF'
  rw [← heq] at hF'
  have hR := norm_densMeas_field_le hd' hs0 hsd' (hm i) (hM t ht i) (hV t ht i) (Y t x i).1
  obtain ⟨_, _, _, _, _, _, hs⟩ := hsurv
  have hK' := (hs x hx).2.2.2.1 t ht i
  have hself := hSn i _ hK'.1 hK'.2
  rw [norm_iteratedFDeriv_zero] at hself
  exact residual_bound hQ' (hself.trans (le_abs_self _)) hF' hn'
    (ThClassFb.gridWeight_nonneg _ _ _) (hW i) hR

end KineticRiesz.Pro.Class
