module

public import KineticRiesz.Impl.LaneD.L4Setup
public import KineticRiesz.Impl.LaneD.L4Dens

/-!
# lem:local, node L4 (L4Member): member-level glue (lane D)

Source: proof of lem:local, l.9640-9660. For one regularised family member (`χ, κ, Φ, fe`, data `f₀`):
- `l4_field_bd`: the regularised force `κ • rieszFieldSmooth s (mollPhase χ (fe t))` is bounded uniformly in
  `(t, x)` (qualitatively, per member). The proof copies `L4Setup.l4_setup` up to its field identity
  (`mollKernel_field`) and then applies `regField_bound`. This bound feeds the weight of `L4Dens.wq_transport`.
- `flow_zero`, `inv_zero`: `Φ 0 = id` and `Yi 0 = id`.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4Member

open KineticRiesz.LaneA.LocalFlow KineticRiesz.Impl.LaneH.MollKernel KineticRiesz.Impl.LaneD.JointCont
  KineticRiesz.Impl.LaneD.L4Setup KineticRiesz.Impl.LaneD.L4Dens KineticRiesz.Impl.LaneD.L4JC
  KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.CoordExp

variable {d : ℕ}

/-- The regularised force of a member is bounded (qualitative, per member). -/
theorem l4_field_bd {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {χ : Pos d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) {f₀ : Phase d → ℝ}
    (hf₀ : Integrable f₀) (hmom : s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) (κ : ℝ)
    {Φ : ℝ → Phase d → Phase d} (hΦc : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2))
    (hΦ : ∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
      ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1)))
    {fe : ℝ → Phase d → ℝ} (hfe : ∀ t z, fe t (Φ t z) = f₀ z) :
    ∃ Bd : ℝ, 0 ≤ Bd ∧ ∀ t x, ‖κ • rieszFieldSmooth s (mollPhase χ (fe t)) x‖ ≤ Bd := by
  obtain ⟨hW, hWb⟩ := mollKernel_smooth hs hχ hχc
  set W := mollKernel s χ with hWdef
  obtain ⟨Φ₀, hΦ₀c, hΦ₀, huniq0, hH₀⟩ := regFlow hW hWb hf₀ κ
  have hΦe : Φ = Φ₀ := huniq0 Φ hΦc hΦ
  subst hΦe
  set H₀ : ℝ → Phase d → Phase d := regField W f₀ κ Φ with hH₀def
  have hH : IsSmoothBddField H₀ := hH₀
  obtain ⟨Y, Yi, hYeq, hYuniq, hinv, hYs, hYj, hYic, hDY, -, hYb⟩ := flow_smooth hH
  have hYΦ : ∀ t z, Φ t z = Y t z := fun t z =>
    hYuniq z (fun t => Φ t z) (hΦc.comp (continuous_id.prodMk continuous_const)) (fun t => hΦ t z) t
  have hYe : Y = Φ := funext fun t => funext fun z => (hYΦ t z).symm
  subst hYe
  -- the force and its bounds
  obtain ⟨C0, hC0'⟩ := hWb 0
  have hC0 : ∀ x, ‖W x‖ ≤ C0 := fun x => by simpa [norm_iteratedFDeriv_zero] using hC0' x
  set Bd : ℝ := |κ| * (C0 * ∫ z', ‖f₀ z'‖) with hBd
  have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans (regField_bound hC0 hf₀ κ Y 0 0)
  have hHc : Continuous (fun p : ℝ × Phase d => H₀ p.1 p.2) := JC.continuous ⟨hH.1, hH.2.1⟩
  obtain ⟨C1, hC1⟩ := hH.2.2 1 le_rfl
  have hC1n : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0 0)
  have hLipH : ∀ t, LipschitzWith ⟨C1, hC1n⟩ (H₀ t) := fun t =>
    lipschitzWith_of_nnnorm_fderiv_le ((hH.1 t).differentiable (by simp)) fun p => by
      refine NNReal.coe_le_coe.1 ?_
      rw [coe_nnnorm, ← norm_iteratedFDeriv_one]
      exact hC1 t p
  set F : ℝ → Pos d → Pos d := fun u x => (H₀ u (x, 0)).2 with hF
  have hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2) :=
    continuous_snd.comp (hHc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have hFLip : ∀ T : ℝ, ∃ L : NNReal, ∀ t ∈ Icc (-T) T, LipschitzWith L (F t) := fun _ =>
    ⟨⟨C1, hC1n⟩, fun t _ => LipschitzWith.of_dist_le_mul fun x y => by
      have h := (hLipH t).dist_le_mul (x, 0) (y, 0)
      have h1 : dist (F t x) (F t y) ≤ dist (H₀ t (x, 0)) (H₀ t (y, 0)) := by
        rw [Prod.dist_eq (x := H₀ t (x, 0))]; exact le_max_right _ _
      have h2 : dist ((x, 0) : Phase d) (y, 0) = dist x y := by
        rw [Prod.dist_eq]; simp
      rw [h2] at h
      exact h1.trans h⟩
  have hFB : ∀ T : ℝ, ∃ B : NNReal, ∀ t ∈ Icc (-T) T, ∀ x, ‖F t x‖ ≤ B := fun _ =>
    ⟨⟨Bd, hBd0⟩, fun t _ x => regField_bound hC0 hf₀ κ Y t x⟩
  have hmp : ∀ t, MeasurePreserving (Y t) volume volume := fun t =>
    kinFlow_measurePreserving hFc hFLip hFB (fun z => hΦc.comp (continuous_id.prodMk continuous_const))
      (fun t z => hΦ t z) t
  -- the transported density and the field identity
  have hfeq : ∀ t, fe t = f₀ ∘ Yi t := fun t => funext fun w => by
    rw [Function.comp_apply, ← hfe t (Yi t w), (hinv t).2 w]
  have hYit : ∀ t, Continuous (Yi t) := fun t => hYic.comp (continuous_const.prodMk continuous_id)
  have hmomt : ∀ t, s = 0 → Integrable (fun z => f₀ z * ‖(Y t z).1‖) := fun t hs0 => by
    have hb := norm_flow_fst_le (Bd := Bd) hHc (fun _ _ => rfl) (fun u p => regField_bound hC0 hf₀ κ Y u p.1)
      hΦc hYeq t
    refine (((hmom hs0).norm.const_mul (1 + |t|)).add (hf₀.norm.const_mul (t ^ 2 * Bd))).mono'
      (hf₀.aestronglyMeasurable.mul
        ((hΦc.comp (continuous_const.prodMk continuous_id)).fst.norm.aestronglyMeasurable))
      (ae_of_all _ fun z => ?_)
    have hz := hb z
    have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    simp only [norm_mul, norm_norm, Pi.add_apply]
    have hf := norm_nonneg (f₀ z)
    have hta : |t| * |t| = t ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
    have hk : ‖(Y t z).1‖ ≤ (1 + |t|) * ‖z‖ + t ^ 2 * Bd := by
      nlinarith [abs_nonneg t]
    calc ‖f₀ z‖ * ‖(Y t z).1‖ ≤ ‖f₀ z‖ * ((1 + |t|) * ‖z‖ + t ^ 2 * Bd) :=
          mul_le_mul_of_nonneg_left hk hf
      _ = (1 + |t|) * (‖f₀ z‖ * ‖z‖) + t ^ 2 * Bd * ‖f₀ z‖ := by ring
  have hfield : ∀ t x, κ • ∫ z', f₀ z' • W (x - (Y t z').1) =
      κ • rieszFieldSmooth s (mollPhase χ (fe t)) x := fun t x => by
    rw [hWdef, mollKernel_field hs hχ hχc hf₀ (hmp t) (hYit t).measurable (hinv t).1 (hinv t).2
      (hmomt t) x, hfeq t]
  exact ⟨Bd, hBd0, fun t x => by rw [← hfield t x]; exact regField_bound hC0 hf₀ κ Y t x⟩

theorem flow_zero {Φ : ℝ → Phase d → Phase d} {V : ℝ → Phase d → Phase d}
    (hΦ : ∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t, V u z) : Φ 0 = id :=
  funext fun z => by rw [hΦ 0 z, intervalIntegral.integral_same, add_zero, id]

theorem inv_zero {Φ Yi : ℝ → Phase d → Phase d} (h0 : Φ 0 = id)
    (hinv : ∀ t, LeftInverse (Yi t) (Φ t)) : Yi 0 = id :=
  funext fun z => by
    have := hinv 0 z
    rw [h0] at this
    exact this

/-- Velocity part of a kinetic flow with bounded force (any time sign). -/
theorem norm_flow_snd_le {Bd : ℝ} {H : ℝ → Phase d → Phase d}
    (hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2))
    (hH2 : ∀ t p, ‖(H t p).2‖ ≤ Bd) {Y : ℝ → Phase d → Phase d}
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hY : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, H u (Y u z)) (t : ℝ) (z : Phase d) :
    ‖(Y t z).2‖ ≤ ‖z.2‖ + |t| * Bd := by
  have hint : IntervalIntegrable (fun u => H u (Y u z)) volume 0 t :=
    (hHc.comp (continuous_id.prodMk (hYc.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable
      0 t
  have h := congrArg Prod.snd (hY t z)
  rw [Prod.snd_add] at h
  have hc := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.coe_snd'] at hc
  rw [h, ← hc]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => hH2 r _).trans ?_
  rw [sub_zero, mul_comm]

/-- Weight of the inverse flow at any time: `1 + ‖z‖ ≤ (1 + |t| + Bd (t² + |t|)) (1 + ‖Yi t z‖)`. -/
theorem weight_any {Bd : ℝ} {H : ℝ → Phase d → Phase d}
    (hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2)) (hH1 : ∀ t p, (H t p).1 = p.2)
    (hH2 : ∀ t p, ‖(H t p).2‖ ≤ Bd) {Y Yi : ℝ → Phase d → Phase d}
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hY : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, H u (Y u z))
    (hinv : ∀ t, RightInverse (Yi t) (Y t)) (t : ℝ) (z : Phase d) :
    1 + ‖z‖ ≤ (1 + |t| + Bd * (t ^ 2 + |t|)) * (1 + ‖Yi t z‖) := by
  have hBd : 0 ≤ Bd := (norm_nonneg _).trans (hH2 0 0)
  set w := Yi t z
  have hz : Y t w = z := hinv t z
  have h1 := norm_flow_fst_le hHc hH1 hH2 hYc hY t w
  have h2 := norm_flow_snd_le hHc hH2 hYc hY t w
  rw [hz] at h1 h2
  have hw1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have hw2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  have ht := abs_nonneg t
  have hwn := norm_nonneg w
  have hta : |t| * |t| = t ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
  have hn : ‖z‖ ≤ ‖w‖ + |t| * ‖w‖ + Bd * (t ^ 2 + |t|) := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left hw2 ht]
    · nlinarith [mul_nonneg ht hBd, mul_nonneg (sq_nonneg t) hBd, mul_nonneg ht hwn]
  nlinarith [mul_nonneg (mul_nonneg hBd (add_nonneg (sq_nonneg t) ht)) hwn, mul_nonneg ht hwn]

/-- Member data on a window `[0, T]`: smoothness and rapid decay of every `fe r`, and for every weight `N`
and order `m` the continuity in time and the pointwise bound of the B-quantity `wq N m ρ_t` (L4Dens). -/
theorem l4_member_T {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {χ : Pos d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) {f₀ : Phase d → ℝ}
    (hf₀s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C)
    (hf₀ : Integrable f₀) (hmom : s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) (κ : ℝ)
    {Φ : ℝ → Phase d → Phase d} (hΦc : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2))
    (hΦ : ∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
      ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1)))
    {fe : ℝ → Phase d → ℝ} (hfe : ∀ t z, fe t (Φ t z) = f₀ z) {T : ℝ} (hT : 0 ≤ T) :
    (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe r) ∧
      ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe r) z‖ ≤ C) ∧
    (∀ k L : ℕ, ∃ C : ℝ, ∀ r ∈ Icc 0 T, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe r) z‖ ≤ C) ∧
    ∀ N m : ℕ, ContinuousOn (fun t => wq (N : ℝ) m (spatialDensity (fe t))) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∀ (I : Fin m → Fin d) x,
        |iteratedFDeriv ℝ m (spatialDensity (fe t)) x (fun j => eb d (I j))| ≤
          wq (N : ℝ) m (spatialDensity (fe t)) * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  obtain ⟨Yi, hH, hΦH, hinv, hsm, -, hYic, -, hbd, hfeq, -⟩ :=
    l4_setup hs hχ hχc hf₀ hmom κ hΦc hΦ hfe
  obtain ⟨Bd, hBd0, hBd⟩ := l4_field_bd hs hχ hχc hf₀ hmom κ hΦc hΦ hfe
  set H : ℝ → Phase d → Phase d :=
    fun t (p : Phase d) => (p.2, κ • rieszFieldSmooth s (mollPhase χ (fe t)) p.1) with hHdef
  have hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2) := JC.continuous ⟨hH.1, hH.2.1⟩
  have hY : ∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t, H u (Φ u z) := hΦH
  have hwt : ∀ t z, 1 + ‖z‖ ≤ (1 + |t| + Bd * (t ^ 2 + |t|)) * (1 + ‖Yi t z‖) :=
    weight_any hHc (fun _ _ => rfl) (fun t p => hBd t p.1) hΦc hY (fun t => (hinv t).2)
  have hfe' : ∀ t, fe t = f₀ ∘ Yi t := hfeq
  have hW : ∀ t, 0 < 1 + |t| + Bd * (t ^ 2 + |t|) := fun t => by positivity
  have hdr : ∀ r, ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe r) z‖ ≤ C := by
    intro r k L
    have hb : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 0, ∀ z,
        ‖iteratedFDeriv ℝ j ((fun _ : ℝ => Yi r) t) z‖ ≤ C := fun j hj => by
      obtain ⟨C, hC⟩ := hbd |r| j hj
      exact ⟨C, fun _ _ z => (hC r ⟨neg_abs_le r, le_abs_self r⟩ z).2⟩
    obtain ⟨C, hC⟩ := transport_decay (Yi := fun _ : ℝ => Yi r) (T := 0) hf₀s hdec (hW r)
      (fun _ => (hsm r).2) hb (fun _ _ z => hwt r z) k L
    exact ⟨C, fun z => by rw [hfe' r]; exact hC 0 ⟨le_rfl, le_rfl⟩ z⟩
  set WT : ℝ := 1 + T + Bd * (T ^ 2 + T) with hWT
  have hWT0 : 0 < WT := by positivity
  have hwtT : ∀ t ∈ Icc 0 T, ∀ z, 1 + ‖z‖ ≤ WT * (1 + ‖Yi t z‖) := by
    intro t ht z
    refine (hwt t z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [abs_of_nonneg ht.1]
    have := ht.2
    have h2 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.1 this 2
    nlinarith
  have hYib : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ z, ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C :=
    fun j hj => by
      obtain ⟨C, hC⟩ := hbd T j hj
      exact ⟨C, fun t ht z => (hC t ⟨by linarith [ht.1], ht.2⟩ z).2⟩
  refine ⟨fun r => ⟨by rw [hfe' r]; exact hf₀s.comp (hsm r).2, hdr r⟩, fun k L => ?_, fun N m => ?_⟩
  · obtain ⟨C, hC⟩ := transport_decay hf₀s hdec hWT0 (fun t => (hsm t).2) hYib hwtT k L
    exact ⟨C, fun r hr z => by rw [hfe' r]; exact hC r hr z⟩
  · have h := wq_transport hf₀s hdec (H := H) (G := fun t x => κ • rieszFieldSmooth s (mollPhase χ (fe t)) x)
      hT hWT0 hY hΦc hHc hYic hinv (fun t => (hsm t).2) hYib hwtT (fun _ _ => rfl)
      (fun r _ x => hBd r x) N m
    simp only [hfe'] at h ⊢
    exact h

end KineticRiesz.Impl.LaneD.L4Member
