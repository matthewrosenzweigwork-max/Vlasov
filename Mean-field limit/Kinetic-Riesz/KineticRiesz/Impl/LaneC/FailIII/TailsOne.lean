module

public import KineticRiesz.LaneG.FailureWithinPair
public import KineticRiesz.LaneG.FailureWithinTriple
public import KineticRiesz.Impl.LaneD.TriLimits

/-!
# th:failure (iii), node Fiii4 (part 4d, D1-D3): velocity tails of dispersing triples (`d = 1`)

Source l.6290-6299 (eq:tails, "its analogue for triples"), l.6368-6379. For a unit-coupling triple
orbit `u` with internal distances `≥ c (1 + |τ|)` (the `IsFailData1Disp` body, the second d = 1 guard
of Fiii4-pos v2), the force is `≤ 3 (c (1+|τ|))^{-(s+1)}`, so by D's `cauchy_tail` the velocities
converge at `-∞` to `tripleU s (u 0)` with tail `3 c^{-(s+1)} (1+t)^{-s}/s` (D2). Time reversal
(D's `isGroupOrbit_rev`) gives the `+∞` side through `tripleU s (velRevL (u 0))` (D3). The orbit at
coupling `ε` with initial datum `(ε^{1/s} x, v)` is the unit orbit in the time scale `ℓ = ε^{1/s}`
(D1, `isGroupOrbit_unit`), so its endpoint velocities at `∓t` are within `3 c^{-(s+1)} (1 + t/ℓ)^{-s}/s`
of `tripleU s X a` and `-tripleU s (velRevL X) a`, and its member positions are `≤ ℓ |x| + t V`.

Author C (sub-chain (iii)), reviewer B. Unconditional. Consumer: Fiii4 part 4d (EndpointOne).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD.FailTriple

theorem norm_rieszForce_eq {d : ℕ} (s : ℝ) {x : Pos d} (hx : x ≠ 0) :
    ‖rieszForce s x‖ = ‖x‖ ^ (-(s + 1)) := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  unfold rieszForce
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.rpow_nonneg hx'.le _),
    show -(s + 1) = -(s + 2) + 1 by ring, Real.rpow_add_one hx'.ne', Real.rpow_neg hx'.le]

/-- The force on a triple with all internal distances `≥ μ`. -/
theorem norm_triAcc_le_gap {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ) {Z : Config 1 3}
    (hg : ∀ a b : Fin 3, a ≠ b → μ ≤ ‖(Z a).1 - (Z b).1‖) :
    ‖triAcc s Z‖ ≤ 3 * μ ^ (-(s + 1)) := by
  have hμs : 0 ≤ μ ^ (-(s + 1)) := Real.rpow_nonneg hμ.le _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  show ‖(pairField 1 (rieszForce s) Z a).2‖ ≤ _
  simp only [pairField, one_smul]
  have hterm : ∀ b ∈ Finset.univ.filter (· ≠ a),
      ‖rieszForce s ((Z a).1 - (Z b).1)‖ ≤ μ ^ (-(s + 1)) := by
    intro b hb
    have hba : b ≠ a := (Finset.mem_filter.1 hb).2
    have hgab := hg a b (Ne.symm hba)
    have hpos : 0 < ‖(Z a).1 - (Z b).1‖ := hμ.trans_le hgab
    rw [norm_rieszForce_eq s (norm_pos_iff.1 hpos)]
    exact Real.rpow_le_rpow_of_nonpos hμ hgab (by linarith)
  calc ‖∑ b ∈ Finset.univ.filter (· ≠ a), rieszForce s ((Z a).1 - (Z b).1)‖
      ≤ ∑ b ∈ Finset.univ.filter (· ≠ a), ‖rieszForce s ((Z a).1 - (Z b).1)‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ Finset.univ.filter (· ≠ a), μ ^ (-(s + 1)) := Finset.sum_le_sum hterm
    _ ≤ ∑ _b : Fin 3, μ ^ (-(s + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hμs)
    _ = 3 * μ ^ (-(s + 1)) := by simp

/-- D2: backward velocity tail of a dispersing unit triple orbit. -/
theorem tail_back {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {u : ℝ → Config 1 3}
    (hu : IsGroupOrbit s 1 u)
    (hgap : ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b → c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖) :
    ∀ t : ℝ, 0 ≤ t → ∀ a : Fin 3,
      ‖(u (-t) a).2 - tripleU s (u 0) a‖ ≤ 3 * c ^ (-(s + 1)) * (1 + t) ^ (-s) / s := by
  have hq : ∀ t, HasDerivAt (fun t => triVel (u (-t))) ((-1 : ℝ) • triAcc s (u (-t))) t := by
    intro t
    have := (hasDerivAt_triVel hu (-t)).scomp t (hasDerivAt_neg t)
    exact this
  have hf : ∀ t, 0 ≤ t →
      ‖(-1 : ℝ) • triAcc s (u (-t))‖ ≤ 3 * c ^ (-(s + 1)) * (1 + t) ^ (-(s + 1)) := by
    intro t ht
    rw [norm_smul, norm_neg, norm_one, one_mul]
    have hμ : 0 < c * (1 + t) := mul_pos hc (by linarith)
    have := norm_triAcc_le_gap hs hμ (fun a b hab => by
      have h := hgap (-t) a b hab
      rwa [abs_neg, abs_of_nonneg ht] at h)
    rwa [mul_rpow_one_add hc ht, ← mul_assoc] at this
  obtain ⟨qi, hqi, hb⟩ := cauchy_tail hs hq hf
  have hlim : ∀ a, Tendsto (fun τ => (u τ a).2) atBot (𝓝 (qi a)) := by
    intro a
    have h1 : Tendsto (fun τ => triVel (u τ)) atBot (𝓝 qi) := by
      have := hqi.comp tendsto_neg_atBot_atTop
      refine this.congr fun τ => ?_
      simp [Function.comp]
    exact ((continuous_apply a).tendsto qi).comp h1
  have hU : ∀ a, tripleU s (u 0) a = qi a := by
    intro a
    unfold tripleU
    rw [groupOrbitOf_eq_of_isGroupOrbit hu]
    exact (hlim a).limUnder_eq
  intro t ht a
  rw [hU a]
  exact (norm_le_pi_norm (triVel (u (-t)) - qi) a).trans (hb t ht)

/-- D3: forward velocity tail through the reversed orbit. -/
theorem tail_fwd {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {u : ℝ → Config 1 3}
    (hu : IsGroupOrbit s 1 u)
    (hgap : ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b → c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖) :
    ∀ t : ℝ, 0 ≤ t → ∀ a : Fin 3,
      ‖-(u t a).2 - tripleU s (velRevL (u 0)) a‖ ≤ 3 * c ^ (-(s + 1)) * (1 + t) ^ (-s) / s := by
  have hr := isGroupOrbit_rev hu
  have hgr : ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
      c * (1 + |τ|) ≤ ‖(velRevL (u (-τ)) a).1 - (velRevL (u (-τ)) b).1‖ := by
    intro τ a b hab
    have := hgap (-τ) a b hab
    rwa [abs_neg] at this
  intro t ht a
  have h := tail_back hs hc hr hgr t ht a
  simp only [neg_neg, neg_zero] at h
  exact h

/-- The orbit at coupling `ε` read in the unit time scale `ℓ = ε^{1/s}`. -/
theorem unit_of_scaled {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {X : Config 1 3} {w : ℝ → Config 1 3}
    (hw : IsGroupOrbit s ε w) (hw0 : w 0 = fun a => (ε ^ (1 / s) • (X a).1, (X a).2)) :
    IsGroupOrbit s 1 (fun τ => scaleMap (ε ^ (1 / s))⁻¹ 1 (w (ε ^ (1 / s) * τ))) ∧
      (fun τ => scaleMap (ε ^ (1 / s))⁻¹ 1 (w (ε ^ (1 / s) * τ))) 0 = X := by
  set ℓ := ε ^ (1 / s) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hε _
  refine ⟨Impl.LaneG.Perturb.isGroupOrbit_unit hs hε hw, ?_⟩
  show scaleMap ℓ⁻¹ 1 (w (ℓ * 0)) = X
  rw [mul_zero, hw0]
  funext a
  simp only [scaleMap, smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul]

/-- D1-D3: endpoint velocities and member positions of the scaled orbit. -/
theorem tails_scaled {s ε c V : ℝ} (hs : 0 < s) (hε : 0 < ε) (hc : 0 < c) {X : Config 1 3}
    (hgapX : ∀ u : ℝ → Config 1 3, IsGroupOrbit s 1 u → u 0 = X →
      ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b → c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖)
    (hV : ∀ a, ‖tripleU s X a‖ + 3 * c ^ (-(s + 1)) / s ≤ V ∧
      ‖tripleU s (velRevL X) a‖ + 3 * c ^ (-(s + 1)) / s ≤ V)
    {w : ℝ → Config 1 3} (hw : IsGroupOrbit s ε w)
    (hw0 : w 0 = fun a => (ε ^ (1 / s) • (X a).1, (X a).2)) {t : ℝ} (ht : 0 ≤ t) (a : Fin 3) :
    ‖(w (-t) a).2 - tripleU s X a‖ ≤
        3 * c ^ (-(s + 1)) * (1 + t / ε ^ (1 / s)) ^ (-s) / s ∧
      ‖-(w t a).2 - tripleU s (velRevL X) a‖ ≤
        3 * c ^ (-(s + 1)) * (1 + t / ε ^ (1 / s)) ^ (-s) / s ∧
      ‖(w (-t) a).1‖ ≤ ε ^ (1 / s) * ‖(X a).1‖ + t * V ∧
      ‖(w t a).1‖ ≤ ε ^ (1 / s) * ‖(X a).1‖ + t * V := by
  set ℓ := ε ^ (1 / s) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hε _
  obtain ⟨u, hudef⟩ : ∃ u : ℝ → Config 1 3, u = fun τ => scaleMap ℓ⁻¹ 1 (w (ℓ * τ)) := ⟨_, rfl⟩
  have hu : IsGroupOrbit s 1 u := hudef ▸ (unit_of_scaled hs hε hw hw0).1
  have hu0 : u 0 = X := hudef ▸ (unit_of_scaled hs hε hw hw0).2
  have hgap := hgapX u hu hu0
  set K := 3 * c ^ (-(s + 1)) with hKdef
  have hK : 0 ≤ K := by positivity
  have hvel : ∀ τ b, (u τ b).2 = (w (ℓ * τ) b).2 := fun τ b => by simp [hudef, scaleMap]
  have hpos : ∀ τ b, (w (ℓ * τ) b).1 = ℓ • (u τ b).1 := fun τ b => by
    simp [hudef, scaleMap, smul_smul, mul_inv_cancel₀ hℓ.ne']
  have htl : 0 ≤ t / ℓ := div_nonneg ht hℓ.le
  have hb := tail_back hs hc hu hgap
  have hf := tail_fwd hs hc hu hgap
  rw [hu0] at hb hf
  have e1 : ℓ * -(t / ℓ) = -t := by field_simp
  have e2 : ℓ * (t / ℓ) = t := by field_simp
  -- velocity bound of the unit orbit
  have hpow1 : ∀ r : ℝ, 0 ≤ r → (1 + r) ^ (-s) ≤ 1 := fun r hr =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hvb : ∀ τ b, ‖(u τ b).2‖ ≤ V := by
    intro τ b
    rcases le_total τ 0 with hτ | hτ
    · have h := hb (-τ) (by linarith) b
      rw [neg_neg] at h
      have h' : K * (1 + -τ) ^ (-s) / s ≤ K / s :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right hK (hpow1 _ (by linarith))) hs.le
      calc ‖(u τ b).2‖ = ‖((u τ b).2 - tripleU s X b) + tripleU s X b‖ := by rw [sub_add_cancel]
        _ ≤ ‖(u τ b).2 - tripleU s X b‖ + ‖tripleU s X b‖ := norm_add_le _ _
        _ ≤ V := by linarith [(hV b).1]
    · have h := hf τ hτ b
      have h' : K * (1 + τ) ^ (-s) / s ≤ K / s :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right hK (hpow1 _ hτ)) hs.le
      calc ‖(u τ b).2‖ = ‖-(-(u τ b).2 - tripleU s (velRevL X) b) - tripleU s (velRevL X) b‖ := by
            rw [neg_sub, sub_sub_cancel_left, norm_neg, norm_neg]
        _ ≤ ‖-(-(u τ b).2 - tripleU s (velRevL X) b)‖ + ‖tripleU s (velRevL X) b‖ :=
            norm_sub_le _ _
        _ ≤ V := by rw [norm_neg]; linarith [(hV b).2]
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hvb 0 a)
  -- member positions (mean value theorem on the unit orbit)
  have hmv : ∀ τ, ‖triPos (u τ) - triPos (u 0)‖ ≤ V * ‖τ - 0‖ := by
    intro τ
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ => triPos (u τ))
      (f' := fun τ => triVel (u τ)) (s := univ)
      (fun x _ => (hasDerivAt_triPos hu x).hasDerivWithinAt) (fun x _ => ?_) convex_univ
      (mem_univ _) (mem_univ _)
    exact (pi_norm_le_iff_of_nonneg hV0).2 fun b => hvb x b
  have hposb : ∀ τ, ‖(w (ℓ * τ) a).1‖ ≤ ℓ * ‖(X a).1‖ + ℓ * |τ| * V := by
    intro τ
    have h1 : ‖(u τ a).1 - (X a).1‖ ≤ V * |τ| := by
      have := (norm_le_pi_norm (triPos (u τ) - triPos (u 0)) a).trans (hmv τ)
      rw [sub_zero, Real.norm_eq_abs, hu0] at this
      exact this
    have h2 : ‖(u τ a).1‖ ≤ ‖(X a).1‖ + V * |τ| := by
      calc ‖(u τ a).1‖ = ‖((u τ a).1 - (X a).1) + (X a).1‖ := by rw [sub_add_cancel]
        _ ≤ ‖(u τ a).1 - (X a).1‖ + ‖(X a).1‖ := norm_add_le _ _
        _ ≤ ‖(X a).1‖ + V * |τ| := by linarith
    rw [hpos, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ]
    calc ℓ * ‖(u τ a).1‖ ≤ ℓ * (‖(X a).1‖ + V * |τ|) := mul_le_mul_of_nonneg_left h2 hℓ.le
      _ = ℓ * ‖(X a).1‖ + ℓ * |τ| * V := by ring
  have habs1 : ℓ * |-(t / ℓ)| = t := by rw [abs_neg, abs_of_nonneg htl]; field_simp
  have habs2 : ℓ * |t / ℓ| = t := by rw [abs_of_nonneg htl]; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hb (t / ℓ) htl a
    rwa [hvel, e1] at h
  · have h := hf (t / ℓ) htl a
    rwa [hvel, e2] at h
  · have h := hposb (-(t / ℓ))
    rwa [e1, habs1] at h
  · have h := hposb (t / ℓ)
    rwa [e2, habs2] at h

end KineticRiesz.Impl.LaneC.FailIII
