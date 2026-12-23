module

public import KineticRiesz.Impl.LaneH.RemStab.WinInd
public import KineticRiesz.Impl.LaneA.LocalUniqRev

/-! # Lane H checked helper: rem:stability node RS4, part f (time reversal; two-sided uniform bounds)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability).
Source: rem:stability l.9841-9856 (the windows cover the fixed interval `[a, b] ∋ 0`); time reversal as in the proof of
lem:local ("Time reversal gives the other direction", l.9837).
* REUSE: the velocity flip `vflip` (`(x, v) ↦ (x, -v)`) and its density/field invariance are lane A's (staged
  `LaneA.LocalUniqRev`, used there for `isSmoothRieszSol_rev`); `spatialDensity_comp_vflip`, `rieszFieldSmooth_comp_vflip`
  restate them for `g ∘ vflip`.
* `perturbed_reverse`: `t ↦ F (-t) ∘ vflip` is a perturbed solution on `[-b, -a]` for the field `t ↦ G (-t)` and the data
  `f₀ ∘ vflip`.
* `stab_bounds` (**RS4**): for the fixed data `f₀`, every perturbed solution on `[a', b']` with `-B ≤ a' ≤ 0 ≤ b' ≤ B`,
  `|κ| ≤ Kκ`, external-field bounds `CXf j` and low bounds `wq_1..3 ≤ M` satisfies weighted phase bounds of every order on
  `[a', b']` with a constant depending only on `(s, d, f₀, Kκ, M, CXf, B, m)`: `fwd_bounds` on `[0, b']`, and on the reversed
  solution for `[a', 0]`.
Hypotheses on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneH.RemStab

open KineticRiesz.Impl.LaneD.L4Mol
open KineticRiesz.LaneA.LocalUniq (vflip vflip_apply vflip_vflip)

variable {d : ℕ}

theorem spatialDensity_comp_vflip (g : Phase d → ℝ) : spatialDensity (g ∘ vflip) = spatialDensity g :=
  KineticRiesz.LaneA.LocalUniq.spatialDensity_vflip g

theorem rieszFieldSmooth_comp_vflip (s : ℝ) (g : Phase d → ℝ) :
    rieszFieldSmooth s (g ∘ vflip) = rieszFieldSmooth s g :=
  KineticRiesz.LaneA.LocalUniq.rieszFieldSmooth_vflip s g

theorem decay_vflip {g : Phase d → ℝ} (hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖ ≤ C) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (g ∘ vflip) z‖ ≤ C := fun k L => by
  obtain ⟨C, hC⟩ := hgd k L
  refine ⟨C, fun z => ?_⟩
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  have := hC (vflip z)
  rwa [LinearIsometryEquiv.norm_map] at this

/-- Time reversal of a perturbed solution. -/
theorem perturbed_reverse {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ}
    {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ G f₀ a b F) :
    IsPerturbedRieszSol s κ (fun t => G (-t)) (f₀ ∘ vflip) (-b) (-a) (fun t => F (-t) ∘ vflip) := by
  have hm : ∀ t ∈ Icc (-b) (-a), -t ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t ht => (hF.smooth_space _ (hm t ht)).comp vflip.contDiff, ?_, ?_, fun k L => ?_,
    fun t ht x => ?_, fun t ht x => ?_, fun t ht z => ?_⟩
  · have hc : Continuous (fun p : ℝ × Phase d => ((-p.1, vflip p.2) : ℝ × Phase d)) :=
      continuous_fst.neg.prodMk (vflip.continuous.comp continuous_snd)
    exact hF.continuous.comp hc.continuousOn fun p hp => ⟨hm p.1 hp.1, mem_univ _⟩
  · show F (-0) ∘ vflip = f₀ ∘ vflip
    rw [neg_zero, hF.initial]
  · obtain ⟨C, hC⟩ := hF.decay k L
    refine ⟨C, fun t ht z j hj => ?_⟩
    rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    have := hC (-t) (hm t ht) (vflip z) j hj
    rwa [LinearIsometryEquiv.norm_map] at this
  · exact (hF.density_integrable (-t) (hm t ht) x).comp_neg
  · show Integrable (fun y => rieszPotential s y • gradient (spatialDensity (F (-t) ∘ vflip)) (x - y))
    rw [spatialDensity_comp_vflip]
    exact hF.force_integrable (-t) (hm t ht) x
  · have h := hF.equation (-t) (hm t ht) (vflip z)
    have hneg : HasDerivWithinAt (fun u : ℝ => -u) (-1) (Icc (-b) (-a)) t :=
      (hasDerivAt_neg t).hasDerivWithinAt
    have h2 := h.scomp t hneg fun u hu => hm u hu
    have e1 : fderiv ℝ (F (-t) ∘ vflip) z =
        (fderiv ℝ (F (-t)) (vflip z)).comp (((vflip (d := d)).toContinuousLinearEquiv : Phase d ≃L[ℝ] Phase d) : Phase d →L[ℝ] Phase d) := by
      have h := (vflip (d := d)).toContinuousLinearEquiv.comp_right_fderiv (f := F (-t)) (x := z)
      simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h
    have e2 : ((((vflip (d := d)).toContinuousLinearEquiv : Phase d ≃L[ℝ] Phase d) : Phase d →L[ℝ] Phase d)
        (z.2, κ • rieszFieldSmooth s (F (-t)) z.1 + G (-t) z.1)) =
        -((-z.2, κ • rieszFieldSmooth s (F (-t)) z.1 + G (-t) z.1) : Phase d) := by
      rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, vflip_apply]
      ext <;> simp
    rw [rieszFieldSmooth_comp_vflip, e1]
    convert h2 using 1
    · rfl
    · rw [ContinuousLinearMap.comp_apply, e2, map_neg, neg_neg]
      simp only [vflip_apply, neg_smul, one_smul, neg_neg]

/-- **RS4.** Two-sided uniform weighted phase bounds of every order for perturbed solutions with the fixed data `f₀`. -/
theorem stab_bounds {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {Kκ M B : ℝ} (hKκ : 0 ≤ Kκ) (hM : 0 ≤ M)
    {CXf : ℕ → ℝ} (hCXf : ∀ j, 0 ≤ CXf j) {f₀ : Phase d → ℝ}
    (hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) :
    ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ a' b' : ℝ, -B ≤ a' → a' ≤ 0 → 0 ≤ b' → b' ≤ B →
    ∀ {κ : ℝ} {X : ℝ → Pos d → Pos d} {F : ℝ → Phase d → ℝ},
      IsPerturbedRieszSol s κ X f₀ a' b' F →
      (∀ t ∈ Icc a' b', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t)) →
      (∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (X p.1) p.2) (Icc a' b' ×ˢ univ)) →
      (∀ j : ℕ, ∀ t ∈ Icc a' b', ∀ x, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ CXf j) → |κ| ≤ Kκ →
      (∀ t ∈ Icc a' b', ∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (F t)) ≤ M) →
      ∀ t ∈ Icc a' b', ∀ i, i ≤ m → ∀ y, ‖iteratedFDeriv ℝ i (F t) y‖ ≤
        A * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by
  intro m
  obtain ⟨A₁, hA₁, hf⟩ := fwd_bounds (d := d) (B := B) hs hKκ hM hCXf hgd m
  obtain ⟨A₂, hA₂, hb⟩ := fwd_bounds (d := d) (B := B) hs hKκ hM hCXf (decay_vflip hgd) m
  refine ⟨max A₁ A₂, le_max_of_le_left hA₁, fun a' b' ha'B ha'0 hb'0 hb'B {κ X F} hF hXs hXc hXb hκ hlow t ht i hi y =>
    ?_⟩
  have hwt : 0 ≤ (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by positivity
  rcases le_total 0 t with ht0 | ht0
  · -- forward: `[0, b']`
    have hsub : Icc 0 b' ⊆ Icc a' b' := Icc_subset_Icc ha'0 le_rfl
    have h := hf b' hb'0 hb'B (perturbed_restrict hF ha'0 le_rfl) (fun u hu => hXs u (hsub hu))
      (fun j => (hXc j).mono (prod_mono hsub subset_rfl)) (fun j u hu x => hXb j u (hsub hu) x) hκ
      (fun u hu => hlow u (hsub hu)) t ⟨ht0, ht.2⟩ i hi y
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hwt)
  · -- backward: reverse `[a', 0]`
    have hsub : Icc a' 0 ⊆ Icc a' b' := Icc_subset_Icc le_rfl hb'0
    have hR := perturbed_reverse (perturbed_restrict hF le_rfl hb'0)
    rw [neg_zero] at hR
    have hm : ∀ u ∈ Icc 0 (-a'), -u ∈ Icc a' b' := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hc : Continuous (fun p : ℝ × Pos d => ((-p.1, p.2) : ℝ × Pos d)) :=
      continuous_fst.neg.prodMk continuous_snd
    have h := hb (-a') (by linarith) (by linarith) hR (fun u hu => hXs _ (hm u hu))
      (fun j => (hXc j).comp hc.continuousOn fun p hp => ⟨hm p.1 hp.1, mem_univ _⟩)
      (fun j u hu x => hXb j _ (hm u hu) x) hκ
      (fun u hu j hj1 hj3 => by
        show wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (F (-u) ∘ vflip)) ≤ M
        rw [spatialDensity_comp_vflip]; exact hlow _ (hm u hu) j hj1 hj3)
      (-t) ⟨by linarith, by linarith [ht.1]⟩ i hi (vflip y)
    have e : F t = (F (-(-t)) ∘ vflip) ∘ vflip := by
      funext z; simp only [Function.comp_apply, neg_neg, vflip_vflip]
    rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    rw [LinearIsometryEquiv.norm_map] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hwt)

end KineticRiesz.Impl.LaneH.RemStab
