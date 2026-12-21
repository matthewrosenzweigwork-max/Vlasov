module

public import KineticRiesz.Impl.LaneD.L4PtC

/-!
# lem:local, node L4 (L4PtK): the order-`m` B-inequality with a separate smallness constant (lane D)

`l4_pt_k1` is `L4PtC.l4_pt` with one change. The smallness `K t² ≤ 1/2` is replaced by `K₁ t² ≤ 1/2`, where
`K₁` bounds only `‖D G_r‖` (the force derivative). `K` still bounds `D^j H` and `D^j G`. The conclusion is also
unpacked: `c₁, c₂` (from `rest_bound`) depend only on `k`, and the `K`-dependent factor `exp(K T)(1 + K)` multiplies
only `∫_0^t emark`. So for a short time `t` the homogeneous term does not grow with `K` (R1/R3 bootstrap).
Reason: `‖D H‖ ≥ 1` for `H r p = (p.2, G r p.1)`, so `K t² ≤ 1/2` forces `t ≤ 1/√2`. (R2) needs every window
`[a, b]`, with `|κ|` small. Only `L4PtC1.w_hyps` uses the smallness, and it needs only `‖D G‖`. The constants
`σ, C₁, C₂` do not depend on `K₁`.
Proof: the proof of `l4_pt` verbatim, with the `w_hyps` call fed by `K₁`.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneD.L4PtK

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4Rep KineticRiesz.Impl.LaneD.L4Phi
  KineticRiesz.Impl.LaneD.L4PtC1 KineticRiesz.Impl.LaneD.L4PtC2 KineticRiesz.Impl.LaneD.L4PtB
  KineticRiesz.Impl.LaneD.L4Flow KineticRiesz.Impl.LaneD.L4Y KineticRiesz.Impl.LaneD.L4W
  KineticRiesz.Impl.LaneD.BIneq KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneD.FieldConv
  KineticRiesz.Impl.LaneD.L4PtM KineticRiesz.Impl.LaneD.L4PtC

variable {d : ℕ}

theorem l4_pt_k1 {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ k : ℕ, 1 ≤ k → ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
    ∀ T K K₂ D Pb2 : ℝ, 0 ≤ T → 0 ≤ K → 0 ≤ K₂ → 1 ≤ D → 0 ≤ Pb2 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {f₀ : Phase d → ℝ} {H Y Yi : ℝ → Phase d → Phase d} {G F : ℝ → Pos d → Pos d}
      {ρ : ℝ → Pos d → ℝ} {κ t ω CF K₁ : ℝ} {bH bZ Bρ : ℝ → ℝ} (x : Pos d) (I : Fin (k + 2) → Fin d),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → JC H → JC Y →
    (∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t)) →
    (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t)) →
    (∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ (Phase d) +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (Y u) z)) →
    (∀ r p, H r p = (p.2, G r p.1)) → (∀ r, G r = κ • F r) →
    (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r)) →
    (∀ r, F r = fun y => -conv (rieszPotential s) (gradient (ρ r)) y) →
    0 < t → t ≤ T → 0 ≤ K₁ → K₁ * t ^ 2 ≤ 1 / 2 →
    (∀ r ∈ Icc 0 t, ∀ y, ‖fderiv ℝ (G r) y‖ ≤ K₁) → 0 ≤ ω →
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
      ω * (D ^ (k + 2) * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
          (c₁ * (1 + bZ 0) + c₂ * (exp (K * T) * (1 + K)) * ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r))) +
        |κ| * C * (ω * (exp (K * T) + Pb2 * D + D * exp (K * T))) *
          ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * Bρ r := by
  obtain ⟨σ, hσ0, hσ1, hB⟩ := bIneq (d := d) hs
  refine ⟨σ, hσ0, hσ1, fun k hk => ?_⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hrest⟩ := rest_bound (d := d) k hk
  refine ⟨c₁, c₂, hc₁, hc₂, fun T K K₂ D Pb2 hT hK hK₂ hD hPb2 => ?_⟩
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hPb0 : 0 ≤ exp (K * T) := (exp_pos _).le
  have hM0 : 0 ≤ exp (K * T) * (K₂ * D ^ 2) := by positivity
  obtain ⟨C, hC0, hC⟩ := hB (k + 2) (exp (K * T) * (K₂ * D ^ 2)) T D (exp (K * T) * (K₂ * D ^ 2) * T) hD0
    (mul_nonneg hM0 hT)
  have hIw0 : 0 ≤ ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := integral_nonneg fun v => by positivity
  refine ⟨((Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1)).card : ℝ) * C,
    by positivity, ?_⟩
  intro f₀ H Y Yi G F ρ κ t ω CF K₁ bH bZ Bρ x I hf₀ hH hY hinv hYs hDY hHG hGF hFs hFρ ht htT hK₁ hsmall
    hDGK₁ hω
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
  have hw := w_hyps (Z := fun u => Y u ∘ Yi t) hH hZ hHG hvar hK₁ hsmall hDGK₁ hD2 x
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
    refine h.trans (le_of_eq ?_)
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, add_zero, hκ, abs_zero]
    ring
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
    refine h.trans (le_of_eq ?_)
    ring

end KineticRiesz.Impl.LaneD.L4PtK
