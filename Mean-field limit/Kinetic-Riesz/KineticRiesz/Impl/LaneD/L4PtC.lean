module

public import KineticRiesz.Impl.LaneD.L4PtC1
public import KineticRiesz.Impl.LaneD.L4PtC2
public import KineticRiesz.Impl.LaneD.L4PtB
public import KineticRiesz.Impl.LaneD.L4Flow
public import KineticRiesz.Impl.LaneD.L4Y
public import KineticRiesz.Impl.LaneD.BIneq

/-!
# lem:local, node L4 step 3c-5 (L4Pt-c, assembly): the order-`m` B-inequality for a regularised member (lane D)

Source: proof of lem:local, l.9672-9700 and l.9745-9748. Fix a member flow `Y` (inverse `Yi`) of the kinetic field
`H_r(p) = (p.2, κ F_r(p.1))` with `F_r = -g_s ⋆ ∇ρ_r`, a terminal time `0 < t ≤ T`, a spatial point `x` and a
coordinate multi-index `I` of length `m = k + 2`. With `Z_u = Y_u ∘ Yi_t`:
`|∫ D^m(f₀ ∘ Z₀)(x, v)[e_I] dv| ≤ ω (C₁ (1 + h_Z(0) + ∫_0^t emark) + |κ| C₂ ∫_0^t (1 + (t - r)^{-σ}) B_ρ(r) dr)`.
`ω` is the weight of `D^i f₀` along `Z₀(x, ·)` (velocity decay `(1 + |v|)^{-(d+1)}`). `C₁, C₂` depend only on
`(k, T, K, K₂, D, P_{b2})`, and `σ` only on `(s, d)`.
Route (PLAN §16c): `bIneq` with `Φ = D^m(f₀ ∘ Z₀)(x, ·)[E]`, `w_r = (Z_r(x, ·)).1`, `a = aRep`, `y = yRep` and
`Rest = Φ + κ Σ ∫ ⟪y, D^mF[a]⟫` (`L4PtC2.rest_bound`). If `κ = 0`, the sum is empty.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneD.L4PtC

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4Rep KineticRiesz.Impl.LaneD.L4Phi
  KineticRiesz.Impl.LaneD.L4PtC1 KineticRiesz.Impl.LaneD.L4PtC2 KineticRiesz.Impl.LaneD.L4PtB
  KineticRiesz.Impl.LaneD.L4Flow KineticRiesz.Impl.LaneD.L4Y KineticRiesz.Impl.LaneD.L4W
  KineticRiesz.Impl.LaneD.BIneq KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneD.FieldConv
  KineticRiesz.Impl.LaneD.L4PtM

variable {d : ℕ}

theorem norm_inr_le_one : ‖ContinuousLinearMap.inr ℝ (Pos d) (Pos d)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [Prod.norm_def]

theorem norm_fderiv_comp_slice_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Phase d → F}
    {h : Phase d → Phase d} (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (x v : Pos d) :
    ‖fderiv ℝ (fun v => g (h (x, v))) v‖ ≤ ‖fderiv ℝ g (h (x, v))‖ * ‖fderiv ℝ h (x, v)‖ := by
  have hd : HasFDerivAt (fun v => g (h (x, v)))
      ((fderiv ℝ g (h (x, v))).comp ((fderiv ℝ h (x, v)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))) v :=
    (hg _).hasFDerivAt.comp v ((hh _).hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v))
  rw [hd.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) norm_inr_le_one)

theorem norm_fderiv_fderiv_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Phase d → F)
    (p : Phase d) : ‖fderiv ℝ (fderiv ℝ g) p‖ = ‖iteratedFDeriv ℝ 2 g p‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

/-- The `y` hypotheses of `bIneq` for `y_r(v) = yRep (Df₀(Z₀(x, v))) (P_{(x, v)}(0, ·)) r`. -/
theorem y_hyps {f₀ : Phase d → ℝ} {Y Yi : ℝ → Phase d → Phase d}
    (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hYs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    (t r : ℝ) (x : Pos d) {ω D Pb Pb2 : ℝ} {wv : Pos d → ℝ}
    (hf1 : ∀ v, ‖fderiv ℝ f₀ (Y 0 (Yi t (x, v)))‖ ≤ ω * wv v)
    (hf2 : ∀ v, ‖iteratedFDeriv ℝ 2 f₀ (Y 0 (Yi t (x, v)))‖ ≤ ω * wv v)
    (hZ0 : ∀ z, ‖fderiv ℝ (Y 0 ∘ Yi t) z‖ ≤ D) (hZr : ∀ z, ‖fderiv ℝ (Y r ∘ Yi t) z‖ ≤ D)
    (hP : ∀ z, ‖fderiv ℝ (Y 0 ∘ Yi r) (Y r (Yi t z))‖ ≤ Pb)
    (hP2 : ∀ p, ‖iteratedFDeriv ℝ 2 (Y 0 ∘ Yi r) p‖ ≤ Pb2) :
    ContDiff ℝ 1 (fun v => yRep (fderiv ℝ f₀ (Y 0 (Yi t (x, v))))
      (fun r' => fderiv ℝ (Y 0 ∘ Yi r') (Y r' (Yi t (x, v)))) r) ∧
    (∀ v, ‖yRep (fderiv ℝ f₀ (Y 0 (Yi t (x, v))))
      (fun r' => fderiv ℝ (Y 0 ∘ Yi r') (Y r' (Yi t (x, v)))) r‖ ≤ ω * wv v * Pb) ∧
    ∀ v, ‖yRep (fderiv ℝ f₀ (Y 0 (Yi t (x, v))))
        (fun r' => fderiv ℝ (Y 0 ∘ Yi r') (Y r' (Yi t (x, v)))) r‖ +
      ‖fderiv ℝ (fun v => yRep (fderiv ℝ f₀ (Y 0 (Yi t (x, v))))
        (fun r' => fderiv ℝ (Y 0 ∘ Yi r') (Y r' (Yi t (x, v)))) r) v‖ ≤
        ω * (Pb + Pb2 * D + D * Pb) * wv v := by
  have h0t : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y 0 ∘ Yi t) := (hYs 0).1.comp (hYs t).2
  have hrt : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y r ∘ Yi t) := (hYs r).1.comp (hYs t).2
  have h0r : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y 0 ∘ Yi r) := (hYs 0).1.comp (hYs r).2
  have hdf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f₀) := hf₀.fderiv_right le_rfl
  have hdP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (Y 0 ∘ Yi r)) := h0r.fderiv_right le_rfl
  have hsl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : Pos d => ((x, v) : Phase d)) :=
    contDiff_const.prodMk contDiff_id
  have hL : ContDiff ℝ 1 (fun v : Pos d => fderiv ℝ f₀ ((Y 0 ∘ Yi t) (x, v))) :=
    (hdf.comp (h0t.comp hsl)).of_le (WithTop.coe_le_coe.2 le_top)
  have hPf : ContDiff ℝ 1 (fun v : Pos d => fderiv ℝ (Y 0 ∘ Yi r) ((Y r ∘ Yi t) (x, v))) :=
    (hdP.comp (hrt.comp hsl)).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨hc, hnd⟩ := yRep_family hL hPf
  have hn := fun v => (hnd v).1
  have hd := fun v => (hnd v).2
  have hDL : ∀ v, ‖fderiv ℝ (fun v : Pos d => fderiv ℝ f₀ ((Y 0 ∘ Yi t) (x, v))) v‖ ≤ ω * wv v * D := by
    intro v
    refine (norm_fderiv_comp_slice_le (hdf.differentiable (by simp)) (h0t.differentiable (by simp)) x v).trans ?_
    rw [norm_fderiv_fderiv_eq]
    exact mul_le_mul (hf2 v) (hZ0 _) (norm_nonneg _) ((norm_nonneg _).trans (hf1 v))
  have hDP : ∀ v, ‖fderiv ℝ (fun v : Pos d => fderiv ℝ (Y 0 ∘ Yi r) ((Y r ∘ Yi t) (x, v))) v‖ ≤ Pb2 * D := by
    intro v
    refine (norm_fderiv_comp_slice_le (hdP.differentiable (by simp)) (hrt.differentiable (by simp)) x v).trans ?_
    rw [norm_fderiv_fderiv_eq]
    exact mul_le_mul (hP2 _) (hZr _) (norm_nonneg _) ((norm_nonneg _).trans (hP2 0))
  refine ⟨hc, fun v => (hn v).trans (mul_le_mul (hf1 v) (hP _) (norm_nonneg _)
    ((norm_nonneg _).trans (hf1 v))), fun v => ?_⟩
  have hω : 0 ≤ ω * wv v := (norm_nonneg _).trans (hf1 v)
  have hPb : 0 ≤ Pb := (norm_nonneg _).trans (hP 0)
  have h1 := (hn v).trans (mul_le_mul (hf1 v) (hP _) (norm_nonneg _) hω)
  have h2 := hd v
  have h3 : ‖fderiv ℝ f₀ ((Y 0 ∘ Yi t) (x, v))‖ *
      ‖fderiv ℝ (fun v : Pos d => fderiv ℝ (Y 0 ∘ Yi r) ((Y r ∘ Yi t) (x, v))) v‖ ≤ ω * wv v * (Pb2 * D) :=
    mul_le_mul (hf1 v) (hDP v)
      (norm_nonneg (fderiv ℝ (fun v : Pos d => fderiv ℝ (Y 0 ∘ Yi r) ((Y r ∘ Yi t) (x, v))) v)) hω
  have h4 : ‖fderiv ℝ (fun v : Pos d => fderiv ℝ f₀ ((Y 0 ∘ Yi t) (x, v))) v‖ *
      ‖fderiv ℝ (Y 0 ∘ Yi r) ((Y r ∘ Yi t) (x, v))‖ ≤ ω * wv v * D * Pb :=
    mul_le_mul (hDL v) (hP _) (norm_nonneg _) (mul_nonneg hω ((norm_nonneg _).trans (hZ0 0)))
  calc _ ≤ ω * wv v * Pb + (ω * wv v * (Pb2 * D) + ω * wv v * D * Pb) :=
        add_le_add h1 (h2.trans (add_le_add h3 h4))
    _ = ω * (Pb + Pb2 * D + D * Pb) * wv v := by ring

/-- Joint continuity of the `(r, v)` integrand of `bIneq`, along continuous maps `r(q)`, `v(q)`. -/
theorem integrand_continuous {X : Type} [TopologicalSpace X] {f₀ : Phase d → ℝ}
    {Y Yi : ℝ → Phase d → Phase d} {F : ℝ → Pos d → Pos d}
    (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hY : JC Y) (hF : JC F)
    (hinv : ∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t))
    (hYs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    {t : ℝ} (hZ : JC (fun u => Y u ∘ Yi t)) {k : ℕ} (c : OrderedFinpartition (k + 1))
    (E : Fin (k + 2) → Phase d) (x : Pos d) {rv : X → ℝ} {vv : X → Pos d} (hr : Continuous rv)
    (hv : Continuous vv) :
    Continuous (fun q : X => inner ℝ (yRep (fderiv ℝ f₀ (Y 0 (Yi t (x, vv q))))
        (fun r' => fderiv ℝ (Y 0 ∘ Yi r') (Y r' (Yi t (x, vv q)))) (rv q))
      (iteratedFDeriv ℝ (k + 2) (F (rv q)) ((Y (rv q) ∘ Yi t) (x, vv q)).1
        (aRep (fun u => Y u ∘ Yi t) c (x, vv q) (rv q) E))) := by
  have hm : Continuous (fun q : X => ((rv q, ((x, vv q) : Phase d)) : ℝ × Phase d)) :=
    hr.prodMk ((continuous_const (y := x)).prodMk hv)
  have hLc : Continuous (fun z : Phase d => fderiv ℝ f₀ (Y 0 (Yi t z))) :=
    (hf₀.continuous_fderiv (by simp)).comp ((hYs 0).1.comp (hYs t).2).continuous
  have hy := (continuous_yRep_joint (Lf := fun z : Phase d => fderiv ℝ f₀ (Y 0 (Yi t z))) hLc
    (P0 := fun z r' => fderiv ℝ (Y 0 ∘ Yi r') (Y r' (Yi t z)))
    (continuous_propagator_joint hY hinv hYs 0 t)).comp hm
  have htop := (continuous_topTerm (Z := fun u => Y u ∘ Yi t) (G := F) hZ hF c E).comp hm
  exact hy.inner htop

theorem rep_aux (a κ X X' : ℝ) (h : X' = X) : a = -κ * X + (a + κ * X') := by rw [h]; ring

theorem final_arith {ω Dk Iw c₁ B z Ie : ℝ} (hω : 0 ≤ ω) (hDk : 0 ≤ Dk) (hIw : 0 ≤ Iw) (hc₁ : 0 ≤ c₁)
    (hB : 0 ≤ B) (hz : 0 ≤ z) (hIe : 0 ≤ Ie) :
    ω * Dk * (c₁ * (1 + z) + B * Ie) * Iw ≤ ω * (Dk * Iw * (c₁ + B) * (1 + z + Ie)) := by
  have key : c₁ * (1 + z) + B * Ie ≤ (c₁ + B) * (1 + z + Ie) := by
    nlinarith [mul_nonneg hc₁ hIe, mul_nonneg hB (show 0 ≤ 1 + z by linarith)]
  calc ω * Dk * (c₁ * (1 + z) + B * Ie) * Iw = (ω * Dk * Iw) * (c₁ * (1 + z) + B * Ie) := by ring
    _ ≤ (ω * Dk * Iw) * ((c₁ + B) * (1 + z + Ie)) :=
        mul_le_mul_of_nonneg_left key (mul_nonneg (mul_nonneg hω hDk) hIw)
    _ = _ := by ring

/-- **L4Pt-c.** The order-`(k + 2)` B-inequality at `(t, x, I)` for a member flow (PLAN §16c). -/
theorem l4_pt {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ k : ℕ, 1 ≤ k → ∀ T K K₂ D Pb2 : ℝ, 0 ≤ T → 0 ≤ K → 0 ≤ K₂ → 1 ≤ D →
    0 ≤ Pb2 → ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {f₀ : Phase d → ℝ} {H Y Yi : ℝ → Phase d → Phase d} {G F : ℝ → Pos d → Pos d}
      {ρ : ℝ → Pos d → ℝ} {κ t ω CF : ℝ} {bH bZ Bρ : ℝ → ℝ} (x : Pos d) (I : Fin (k + 2) → Fin d),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → JC H → JC Y →
    (∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t)) →
    (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t)) →
    (∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ (Phase d) +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (Y u) z)) →
    (∀ r p, H r p = (p.2, G r p.1)) → (∀ r, G r = κ • F r) →
    (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r)) →
    (∀ r, F r = fun y => -conv (rieszPotential s) (gradient (ρ r)) y) →
    0 < t → t ≤ T → K * t ^ 2 ≤ 1 / 2 → 0 ≤ ω →
    Continuous bH → Continuous bZ → (∀ r, 0 ≤ bH r) → (∀ r, 0 ≤ bZ r) →
    (∀ r ∈ Icc 0 t, ∀ p j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (H r) p‖ ≤ K) →
    (∀ r ∈ Icc 0 t, ∀ p, ‖iteratedFDeriv ℝ (k + 1) (H r) p‖ ≤ K + bH r) →
    (∀ r ∈ Icc 0 t, ∀ y j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (G r) y‖ ≤ K) →
    (∀ r ∈ Icc 0 t, ∀ y, ‖iteratedFDeriv ℝ (k + 1) (G r) y‖ ≤ K + bH r) →
    (∀ r ∈ Icc 0 t, ∀ y, ‖iteratedFDeriv ℝ 2 (G r) y‖ ≤ K₂) →
    (∀ r ∈ Icc 0 t, ∀ z l, 1 ≤ l → l ≤ k → ‖iteratedFDeriv ℝ l (Y r ∘ Yi t) z‖ ≤ D ^ l) →
    (∀ r ∈ Icc 0 t, ∀ z, ‖iteratedFDeriv ℝ (k + 1) (Y r ∘ Yi t) z‖ ≤ D ^ (k + 1) + bZ r) →
    (∀ r ∈ Icc 0 t, ∀ p, ‖iteratedFDeriv ℝ 2 (Y 0 ∘ Yi r) p‖ ≤ Pb2) →
    (∀ r ∈ Icc 0 t, ∀ y, ‖iteratedFDeriv ℝ (k + 2) (F r) y‖ ≤ CF) →
    (∀ i, i ≤ k + 2 → ∀ v, ‖iteratedFDeriv ℝ i f₀ (Y 0 (Yi t (x, v)))‖ ≤
      ω * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
    ContinuousOn Bρ (Icc 0 t) →
    (∀ r ∈ Ioo 0 t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρ r)) →
    (∀ r ∈ Ioo 0 t, ∀ n L : ℕ, ∃ C' : ℝ, ∀ y, ‖y‖ ^ L * ‖iteratedFDeriv ℝ n (ρ r) y‖ ≤ C') →
    (∀ r ∈ Ioo 0 t, ∀ (J : Fin (k + 2) → Fin d) y,
      |iteratedFDeriv ℝ (k + 2) (ρ r) y (fun j => eb d (J j))| ≤ Bρ r) →
    (∀ r ∈ Ioo 0 t, ∀ J : Fin (k + 2) → Fin d,
      ∫ y, |iteratedFDeriv ℝ (k + 2) (ρ r) y (fun j => eb d (J j))| ≤ Bρ r) →
    |∫ v, iteratedFDeriv ℝ (k + 2) (f₀ ∘ (Y 0 ∘ Yi t)) (x, v)
        (fun j => ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (eb d (I j)))| ≤
      ω * (C₁ * (1 + bZ 0 + ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r)) +
        |κ| * C₂ * ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * Bρ r) := by
  obtain ⟨σ, hσ0, hσ1, hB⟩ := bIneq (d := d) hs
  refine ⟨σ, hσ0, hσ1, fun k hk T K K₂ D Pb2 hT hK hK₂ hD hPb2 => ?_⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hrest⟩ := rest_bound (d := d) k hk
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hPb0 : 0 ≤ exp (K * T) := (exp_pos _).le
  have hM0 : 0 ≤ exp (K * T) * (K₂ * D ^ 2) := by positivity
  obtain ⟨C, hC0, hC⟩ := hB (k + 2) (exp (K * T) * (K₂ * D ^ 2)) T D (exp (K * T) * (K₂ * D ^ 2) * T) hD0
    (mul_nonneg hM0 hT)
  have hIw0 : 0 ≤ ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := integral_nonneg fun v => by positivity
  refine ⟨D ^ (k + 2) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) * (c₁ + c₂ * (exp (K * T) * (1 + K))),
    ((Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1)).card : ℝ) * C *
      (exp (K * T) + Pb2 * D + D * exp (K * T)), by positivity, by positivity, ?_⟩
  intro f₀ H Y Yi G F ρ κ t ω CF bH bZ Bρ x I hf₀ hH hY hinv hYs hDY hHG hGF hFs hFρ ht htT hsmall hω
    hbHc hbZc hbH0 hbZ0 hHl hHt hGl hGt hG2 hZl hZt hP2 hFb hf₀w hBc hρs hdec hBs hB1
  obtain rfl : F = fun r y => -conv (rieszPotential s) (gradient (ρ r)) y := funext hFρ
  obtain ⟨hZ, hvar, hPfam⟩ := l4_flow hH hY hinv hYs hDY t
  have ht0 : 0 ≤ t := ht.le
  have hDH1 : ∀ s ∈ Icc 0 t, ∀ p, ‖fderiv ℝ (H s) p‖ ≤ K := fun s hs p => by
    rw [← norm_iteratedFDeriv_one]; exact hHl s hs p 1 le_rfl hk
  have hDG1 : ∀ s ∈ Icc 0 t, ∀ y, ‖fderiv ℝ (G s) y‖ ≤ K := fun s hs y => by
    rw [← norm_iteratedFDeriv_one]; exact hGl s hs y 1 le_rfl hk
  have hDZ1 : ∀ s ∈ Icc 0 t, ∀ z, ‖fderiv ℝ (Y s ∘ Yi t) z‖ ≤ D := fun s hs z => by
    have := hZl s hs z 1 le_rfl hk; rwa [norm_iteratedFDeriv_one, pow_one] at this
  have hPc := fun z => (hPfam z).1
  have hPi := fun z => (hPfam z).2
  have hD2 : ∀ u ∈ Icc 0 t, ∀ z, ‖iteratedFDeriv ℝ 2 (Y u ∘ Yi t) z‖ ≤
      exp (K * T) * (K₂ * D ^ 2) * (t - u) :=
    norm_D2Z_le_exp (Z := fun u => Y u ∘ Yi t) hH hZ hHG hvar hPc hPi hK htT hDH1 hG2 hDZ1
  have hPb : ∀ z, ∀ r ∈ Icc 0 t, ‖fderiv ℝ (Y 0 ∘ Yi r) (Y r (Yi t z))‖ ≤ exp (K * T) := by
    intro z r hr
    refine (norm_propagator_le (hPc z) (hPi z) hK (u0 := 0) (r := r)
      (fun s hs => hDH1 s ⟨hs.1, hs.2.trans hr.2⟩ _) 0 ⟨le_rfl, hr.1⟩).trans ?_
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hK)
  set E : Fin (k + 2) → Phase d := fun j => ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (eb d (I j)) with hEdef
  have hE : ∀ i, ‖E i‖ ≤ 1 := fun i => le_of_eq (by
    show ‖((eb d (I i), (0 : Pos d)) : Phase d)‖ = 1
    rw [Prod.norm_def, norm_zero, (eb d).norm_eq_one]; simp)
  have hIe : 0 ≤ ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r) :=
    intervalIntegral.integral_nonneg ht0 fun r _ => zero_le_one.trans (one_le_emark (hbH0 r) (hbZ0 r))
  -- pointwise remainder
  have hRest : ∀ v, |iteratedFDeriv ℝ (k + 2) (f₀ ∘ (Y 0 ∘ Yi t)) (x, v) E +
      κ * ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
        ∫ r in (0 : ℝ)..t, inner ℝ (yRep (fderiv ℝ f₀ (Y 0 (Yi t (x, v))))
          (fun r' => fderiv ℝ (Y 0 ∘ Yi r') (Y r' (Yi t (x, v)))) r)
          (iteratedFDeriv ℝ (k + 2) (fun y => -conv (rieszPotential s) (gradient (ρ r)) y)
            ((Y r ∘ Yi t) (x, v)).1 (aRep (fun u => Y u ∘ Yi t) c (x, v) r E))| ≤
      (ω * D ^ (k + 2) * (c₁ * (1 + bZ 0) + c₂ * (exp (K * T) * (1 + K)) *
        ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r))) * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by
    intro v
    have h := hrest (Z := fun u => Y u ∘ Yi t)
      (P := fun u r => fderiv ℝ (Y u ∘ Yi r) (Y r (Yi t (x, v))))
      hFs hGF hf₀ hH hZ hHG hvar ht0 (x, v) (hPc (x, v)) (hPi (x, v)) E hE
      (mul_nonneg hω (by positivity)) hK hD hPb0 hbHc hbZc hbH0 hbZ0
      (fun i hi => hf₀w i hi v) (fun r hr j h1 h2 => hHl r hr _ j h1 h2) (fun r hr => hHt r hr _)
      (fun r hr j h1 h2 => hGl r hr _ j h1 h2) (fun r hr => hGt r hr _)
      (fun r hr l h1 h2 => hZl r hr _ l h1 h2) (fun r hr => hZt r hr _) (fun r hr => hPb (x, v) r hr)
    exact h.trans (le_of_eq (by ring))
  have hRb0 : 0 ≤ ω * D ^ (k + 2) * (c₁ * (1 + bZ 0) + c₂ * (exp (K * T) * (1 + K)) *
      ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r)) := by
    have := hbZ0 0
    exact mul_nonneg (mul_nonneg hω (by positivity)) (by positivity)
  have hΦc : Continuous (fun v : Pos d => iteratedFDeriv ℝ (k + 2) (f₀ ∘ (Y 0 ∘ Yi t)) (x, v) E) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 2) => Phase d) ℝ E).continuous.comp
      (((hf₀.comp ((hYs 0).1.comp (hYs t).2)).continuous_iteratedFDeriv (le_top_nat (k + 2))).comp
        ((continuous_const (y := x)).prodMk continuous_id))
  -- w, a, y hypotheses
  have hw := w_hyps (Z := fun u => Y u ∘ Yi t) hH hZ hHG hvar hK hsmall hDG1 hD2 x
  have ha : ∀ r ∈ Icc 0 t, ∀ c j,
      ContDiff ℝ 1 (fun v => aRep (fun u => Y u ∘ Yi t) c (x, v) r E j) ∧
      (∀ v, ‖aRep (fun u => Y u ∘ Yi t) c (x, v) r E j‖ ≤ D) ∧
      ∀ v, ‖fderiv ℝ (fun v => aRep (fun u => Y u ∘ Yi t) c (x, v) r E j) v‖ ≤
        exp (K * T) * (K₂ * D ^ 2) * T := by
    intro r hr c j
    obtain ⟨h1, h2, h3⟩ := a_hyps (Z := fun u => Y u ∘ Yi t) E hE r ((hYs r).1.comp (hYs t).2) hD0
      (mul_nonneg hM0 (by linarith [hr.2])) (hDZ1 r hr) (hD2 r hr) x c j
    exact ⟨h1, h2, fun v => (h3 v).trans (mul_le_mul_of_nonneg_left (by linarith [hr.1]) hM0)⟩
  have hy : ∀ r ∈ Icc 0 t, _ := fun r hr => y_hyps hf₀ hYs t r x
    (wv := fun v : Pos d => (1 + ‖v‖) ^ (-((d : ℝ) + 1)))
    (fun v => by rw [← norm_iteratedFDeriv_one]; exact hf₀w 1 (by omega) v)
    (fun v => hf₀w 2 (by omega) v) (hDZ1 0 ⟨le_rfl, ht0⟩) (hDZ1 r hr) (fun z => hPb z r hr) (hP2 r hr)
  have hgb : ∀ c : OrderedFinpartition (k + 1), ∀ r ∈ Icc 0 t, ∀ v : Pos d,
      |inner ℝ (yRep (fderiv ℝ f₀ (Y 0 (Yi t (x, v))))
          (fun r' => fderiv ℝ (Y 0 ∘ Yi r') (Y r' (Yi t (x, v)))) r)
        (iteratedFDeriv ℝ (k + 2) (fun y => -conv (rieszPotential s) (gradient (ρ r)) y)
          ((Y r ∘ Yi t) (x, v)).1 (aRep (fun u => Y u ∘ Yi t) c (x, v) r E))| ≤
        (ω * exp (K * T) * CF * D ^ (k + 2)) * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by
    intro c r hr v
    have hy1 := (hy r hr).2.1 v
    have hT1 : ‖iteratedFDeriv ℝ (k + 2) (fun y => -conv (rieszPotential s) (gradient (ρ r)) y)
          ((Y r ∘ Yi t) (x, v)).1 (aRep (fun u => Y u ∘ Yi t) c (x, v) r E)‖ ≤ CF * D ^ (k + 2) := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul (hFb r hr _) ?_
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans (hFb r hr 0)))
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => (ha r hr c j).2.1 v).trans ?_
      simp
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ ω * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) * exp (K * T) * (CF * D ^ (k + 2)) :=
          mul_le_mul hy1 hT1 (norm_nonneg _) ((norm_nonneg _).trans hy1)
      _ = _ := by ring
  have hρw : ∀ r ∈ Ioo 0 t, Icc 0 t r := fun r hr => ⟨hr.1.le, hr.2.le⟩
  rcases eq_or_ne κ 0 with hκ | hκ
  · -- κ = 0: empty top-order sum
    have hRb : ∀ v, |iteratedFDeriv ℝ (k + 2) (f₀ ∘ (Y 0 ∘ Yi t)) (x, v) E| ≤
        (ω * D ^ (k + 2) * (c₁ * (1 + bZ 0) + c₂ * (exp (K * T) * (1 + K)) *
          ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r))) * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := fun v => by
      simpa [hκ] using hRest v
    have h := hC (ι := OrderedFinpartition (k + 1)) ∅ t κ (ω * (exp (K * T) + Pb2 * D + D * exp (K * T)))
      _ _ ht htT (by positivity) ρ Bρ (fun r v => ((Y r ∘ Yi t) (x, v)).1)
      (fun r v => yRep (fderiv ℝ f₀ (Y 0 (Yi t (x, v))))
        (fun r' => fderiv ℝ (Y 0 ∘ Yi r') (Y r' (Yi t (x, v)))) r)
      (fun c r j v => aRep (fun u => Y u ∘ Yi t) c (x, v) r E j)
      (fun v => iteratedFDeriv ℝ (k + 2) (f₀ ∘ (Y 0 ∘ Yi t)) (x, v) E)
      (fun v => iteratedFDeriv ℝ (k + 2) (f₀ ∘ (Y 0 ∘ Yi t)) (x, v) E) rfl (fun v => by simp) (by simp)
      (integrable_of_bound hΦc hRb) (integral_abs_le_of_bound hRb) hBc
      (fun r hr => (hw r hr).1) (fun r hr => (hw r hr).2.1) (fun r hr => (hw r hr).2.2)
      (fun r hr c j => (ha r (hρw r hr) c j).1) (fun r hr c j => (ha r (hρw r hr) c j).2.1)
      (fun r hr c j => (ha r (hρw r hr) c j).2.2) (fun r hr => (hy r (hρw r hr)).1)
      (fun r hr => (hy r (hρw r hr)).2.2) hρs hdec hBs hB1
    refine h.trans ?_
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, add_zero, hκ, abs_zero]
    exact final_arith hω (by positivity) hIw0 hc₁ (by positivity) (hbZ0 0) hIe
  · -- κ ≠ 0
    have hGjc : JC G := jc_of_kin hH hHG
    have hFjc : JC (fun r y => -conv (rieszPotential s) (gradient (ρ r)) y) := by
      have hc : JC (fun r => (fun y : Pos d => κ⁻¹ • y) ∘ G r) :=
        (JC.const (X := ℝ) (contDiff_const_smul κ⁻¹)).comp hGjc
      have he : (fun r => (fun y : Pos d => κ⁻¹ • y) ∘ G r) =
          fun r y => -conv (rieszPotential s) (gradient (ρ r)) y := by
        funext r y
        simp only [Function.comp_apply, hGF r, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hκ, one_smul]
      rwa [he] at hc
    have hgc := fun c => integrand_continuous hf₀ hY hFjc hinv hYs hZ c E x continuous_fst continuous_snd
    have hgc' := fun c => integrand_continuous hf₀ hY hFjc hinv hYs hZ c E x continuous_snd continuous_fst
    have hRc : Continuous (fun v : Pos d => iteratedFDeriv ℝ (k + 2) (f₀ ∘ (Y 0 ∘ Yi t)) (x, v) E +
      κ * ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
        ∫ r in (0 : ℝ)..t, inner ℝ (yRep (fderiv ℝ f₀ (Y 0 (Yi t (x, v))))
          (fun r' => fderiv ℝ (Y 0 ∘ Yi r') (Y r' (Yi t (x, v)))) r)
          (iteratedFDeriv ℝ (k + 2) (fun y => -conv (rieszPotential s) (gradient (ρ r)) y)
            ((Y r ∘ Yi t) (x, v)).1 (aRep (fun u => Y u ∘ Yi t) c (x, v) r E))) := by
      refine hΦc.add (continuous_const.mul (continuous_finsetSum _ fun c _ => ?_))
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 t
      exact hgc' c
    have h := hC (Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1)) t κ
      (ω * (exp (K * T) + Pb2 * D + D * exp (K * T))) _ _ ht htT (by positivity) ρ Bρ
      (fun r v => ((Y r ∘ Yi t) (x, v)).1)
      (fun r v => yRep (fderiv ℝ f₀ (Y 0 (Yi t (x, v))))
        (fun r' => fderiv ℝ (Y 0 ∘ Yi r') (Y r' (Yi t (x, v)))) r)
      (fun c r j v => aRep (fun u => Y u ∘ Yi t) c (x, v) r E j) _
      (fun v => iteratedFDeriv ℝ (k + 2) (f₀ ∘ (Y 0 ∘ Yi t)) (x, v) E) rfl
      (fun v => rep_aux _ κ _ _ rfl)
      (fun c _ => integrable_prod_of_bound (hgc c) fun r hr v => hgb c r ⟨hr.1.le, hr.2⟩ v)
      (integrable_of_bound hRc hRest) (integral_abs_le_of_bound hRest) hBc
      (fun r hr => (hw r hr).1) (fun r hr => (hw r hr).2.1) (fun r hr => (hw r hr).2.2)
      (fun r hr c j => (ha r (hρw r hr) c j).1) (fun r hr c j => (ha r (hρw r hr) c j).2.1)
      (fun r hr c j => (ha r (hρw r hr) c j).2.2) (fun r hr => (hy r (hρw r hr)).1)
      (fun r hr => (hy r (hρw r hr)).2.2) hρs hdec hBs hB1
    refine h.trans ?_
    have hfa := final_arith hω (pow_nonneg hD0 (k + 2)) hIw0 hc₁
      (show 0 ≤ c₂ * (exp (K * T) * (1 + K)) by positivity) (hbZ0 0) hIe
    nlinarith [hfa]

end KineticRiesz.Impl.LaneD.L4PtC
