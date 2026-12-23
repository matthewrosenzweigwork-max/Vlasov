module

public import KineticRiesz.Impl.LaneH.RemStab.ExitTwo
public import KineticRiesz.Impl.LaneH.RemStab.ExtFieldJC
public import KineticRiesz.Impl.LaneH.RemStab.Clause3
public import KineticRiesz.Impl.LaneD.L4Field

/-! # Lane H checked helper: rem:stability node RS5 (with RS7), fork step F7 (assembly of clause 2; clauses 2 ∧ 3)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-50 P50-1..3, PRD-H-R14a/R14b, R14a-1, R14b-1..7).
Source: rem:stability l.9858-9882 (clause 2: convergence in every `C^k` on the sub-intervals `[aj, bj]`).
* `unif_bound_of_eventually`, `cutoff_smul_bdd_fam`: external-field bounds `CXf` uniform in `j` (finitely many `j` from
  `hGbd`, the rest from `hG` at `ε = 1`; Leibniz for the cut-off `χ • G j t`).
* `conv_core`: clause 2. Low bounds on `[aj j, bj j]` (F6f `exit_two`, with `M = 1 +` the reference low norms, R14a-1), hence
  uniform weighted bounds of every order (RS4 `stab_bounds`), weighted phase convergence (F5d `conv_window`, `‖χ • G j‖ → 0`),
  and convergence of every derivative (`Interp.interp_eventually`). No premise beyond the binders of the clause (R14b-6).
* `rem_stability_cutoff_conv` (clause 2) and `rem_stability_cutoff_conv23` (clauses 2 ∧ 3, with RS8): their types are byte
  slices of the `hstab` premise of G4b v3 (R14b-1, P50-3). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ}

/-- A bound that holds for each `j` and eventually with the constant `c` holds uniformly in `j`. -/
theorem unif_bound_of_eventually {P : ℕ → ℝ → Prop} (hmono : ∀ j C C', C ≤ C' → P j C → P j C')
    (hall : ∀ j, ∃ C, P j C) {c : ℝ} (hev : ∀ᶠ j in atTop, P j c) : ∃ C, ∀ j, P j C := by
  choose C hC using hall
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨max c (∑ j ∈ Finset.range N, |C j|), fun j => ?_⟩
  rcases lt_or_ge j N with hj | hj
  · refine hmono j _ _ ?_ (hC j)
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |C j|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 hj)).trans (le_max_right _ _))
  · exact hmono j _ _ (le_max_left _ _) (hN j hj)

/-- Uniform bounds of every derivative of `χ • G p` over an arbitrary family `G p` bounded with all derivatives on `U`. -/
theorem cutoff_smul_bdd_fam {U : Set (Pos d)} (hU : IsOpen U) {χ : Pos d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    {ι : Type*} {G : ι → Pos d → Pos d} (hGx : ∀ p, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G p) U)
    (hGbd : ∀ k : ℕ, ∃ C : ℝ, ∀ p, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G p) x‖ ≤ C) (n : ℕ) :
    ∃ C : ℝ, ∀ p, ∀ x, ‖iteratedFDeriv ℝ n (fun x => χ x • G p x) x‖ ≤ C := by
  have hm : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  choose Cg hCg using hGbd
  have hA : ∀ i : ℕ, ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ A := fun i =>
    (hχ.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv i)
  choose A hAx using hA
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |A i| * |Cg (n - i)|, fun p x => ?_⟩
  by_cases hx : x ∈ U
  · have hu : UniqueDiffOn ℝ U := hU.uniqueDiffOn
    have h := norm_iteratedFDerivWithin_smul_le (hχ.contDiffOn (s := U)) (hGx p) hu hx hm
    rw [iteratedFDerivWithin_of_isOpen n hU hx] at h
    refine h.trans (Finset.sum_le_sum fun i hi => ?_)
    rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (n - i) hU hx]
    gcongr
    · exact (hAx i x).trans (le_abs_self _)
    · exact (hCg (n - i) p x hx).trans (le_abs_self _)
  · have hx' : x ∉ tsupport χ := fun h => hx (hχU h)
    have hev : (fun x => χ x • G p x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
      simp only [Pi.zero_apply] at hy
      simp [hy]
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact Finset.sum_nonneg fun i _ => by positivity

/-- F7 core: clause 2 of `rem_stability_cutoff` (v5) from the binders it uses. -/
theorem conv_core {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {κ a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {f₀ : Phase d → ℝ} (hcpt : HasCompactSupport f₀) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f)
    {U : Set (Pos d)} (hU : IsOpen U) {χ : Pos d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχU : tsupport χ ⊆ U) (hχc : HasCompactSupport χ) {G : ℕ → ℝ → Pos d → Pos d}
    (hGx : ∀ j t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G j t) U)
    (hGt : ∀ j, ∀ x ∈ U, Continuous (fun t => G j t x))
    (hGbd : ∀ j k : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G j t) x‖ ≤ C)
    (hG : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ k (G j t) x‖ < ε)
    (aj bj : ℕ → ℝ) (hab : ∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b) (F : ℕ → ℝ → Phase d → ℝ)
    (hF : ∀ᶠ j in atTop, IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j)) :
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ z, ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (F j t) z - iteratedFDeriv ℝ i (f t) z‖ < ε := by
  have hsubab : ∀ j, Icc (aj j) (bj j) ⊆ Icc a b := fun j => Icc_subset_Icc (hab j).1 (hab j).2.2.2
  -- external-field bounds uniform in `j`
  have hGu : ∀ k : ℕ, ∃ C : ℝ, ∀ j, ∀ t ∈ Icc a b, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G j t) x‖ ≤ C := fun k =>
    unif_bound_of_eventually (P := fun j C => ∀ t ∈ Icc a b, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G j t) x‖ ≤ C)
      (fun j C C' hCC' h t ht x hx => (h t ht x hx).trans hCC') (fun j => hGbd j k)
      ((hG k 1 one_pos).mono fun j h t ht x hx => (h t ht x hx).le)
  have hCX : ∀ n : ℕ, ∃ C : ℝ, ∀ p : {q : ℕ × ℝ // q.2 ∈ Icc a b}, ∀ x,
      ‖iteratedFDeriv ℝ n (fun x => χ x • G p.1.1 p.1.2 x) x‖ ≤ C := fun n =>
    cutoff_smul_bdd_fam hU hχ hχc hχU (G := fun p : {q : ℕ × ℝ // q.2 ∈ Icc a b} => G p.1.1 p.1.2)
      (fun p => hGx _ _) (fun k => (hGu k).imp fun C hC p x hx => hC p.1.1 p.1.2 p.2 x hx) n
  choose CX hCXb using hCX
  have hCXf : ∀ n, 0 ≤ max (CX n) 0 := fun n => le_max_right _ _
  have hXb : ∀ j, ∀ k : ℕ, ∀ t ∈ Icc (aj j) (bj j), ∀ x,
      ‖iteratedFDeriv ℝ k (fun x => χ x • G j t x) x‖ ≤ max (CX k) 0 :=
    fun j k t ht x => (hCXb k ⟨(j, t), hsubab j ht⟩ x).trans (le_max_left _ _)
  have hXs : ∀ j, ∀ t ∈ Icc (aj j) (bj j), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => χ x • G j t x) :=
    fun j t _ => cutoff_smul_contDiff hU hχ hχU (hGx j t)
  have hXc : ∀ j, ∀ k : ℕ, ContinuousOn
      (fun p : ℝ × Pos d => iteratedFDeriv ℝ k (fun x => χ x • G j p.1 x) p.2) (Icc (aj j) (bj j) ×ˢ univ) :=
    fun j k => (cutoff_smul_jc hU hχ hχc hχU (hGx j) (hGt j) (hGbd j) k).mono (prod_mono (hsubab j) subset_rfl)
  obtain ⟨Cχ, hCχ⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  have hX0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ x, ‖χ x • G j t x‖ ≤ ε :=
    fun ε hε => by
    have hCχ0 : 0 ≤ |Cχ| := abs_nonneg _
    filter_upwards [hG 0 (ε / (|Cχ| + 1)) (by positivity)] with j hj t ht x
    by_cases hx : x ∈ U
    · have h1 := hj t (hsubab j ht) x hx
      rw [norm_iteratedFDeriv_zero] at h1
      have h2 : ‖χ x‖ ≤ |Cχ| := (hCχ x).trans (le_abs_self _)
      rw [norm_smul]
      calc ‖χ x‖ * ‖G j t x‖ ≤ |Cχ| * (ε / (|Cχ| + 1)) := mul_le_mul h2 h1.le (norm_nonneg _) hCχ0
        _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
    · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hχU h)
      rw [hχx, zero_smul, norm_zero]
      exact hε.le
  -- the reference solution
  have hf1 : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  have h0ab : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  have hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C := fun k L => by
    obtain ⟨C', hC'⟩ := hf1.decay k L
    exact ⟨C', fun z => by have := hC' 0 h0ab z k le_rfl; rwa [hf1.initial] at this⟩
  have hfs : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) := fun t ht => contDiff_slice ht hf1.smooth
  have hfdec : ∀ t ∈ Icc a b, ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f t) z‖ ≤ C :=
    fun t ht k L => by obtain ⟨C', hC'⟩ := hf1.decay k L; exact ⟨C', fun z => hC' t ht z k le_rfl⟩
  obtain ⟨Af, hAf⟩ := weight_all (d := d) hf1.decay
  have hKω0 : 0 ≤ ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := integral_nonneg fun v => by positivity
  have hterm0 : ∀ m : ℕ, 0 ≤ (d : ℝ) ^ m * (max (Af m) 0 * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) :=
    fun m => mul_nonneg (pow_nonneg (Nat.cast_nonneg d) m) (mul_nonneg (le_max_right _ _) hKω0)
  set Mf : ℝ := ∑ m ∈ Finset.range 4,
    (d : ℝ) ^ m * (max (Af m) 0 * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) with hMfdef
  have hMf0 : 0 ≤ Mf := Finset.sum_nonneg fun m _ => hterm0 m
  have hM0 : (0 : ℝ) ≤ Mf + 1 := by linarith
  have hM : ∀ t ∈ Icc a b, ∀ m, 1 ≤ m → m ≤ 3 →
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (f t)) + 1 ≤ Mf + 1 := by
    intro t ht m _ hm3
    have h1 := KineticRiesz.Impl.LaneD.L4Field.wq_le_of_phase (hfs t ht) (hfdec t ht) (m := m)
      (le_max_right (Af m) 0)
      (fun z => (hAf t ht m z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    have h2 : (d : ℝ) ^ m * (max (Af m) 0 * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) ≤ Mf :=
      Finset.single_le_sum (f := fun m : ℕ =>
        (d : ℝ) ^ m * (max (Af m) 0 * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))))
        (fun m _ => hterm0 m) (Finset.mem_range.2 (by omega))
    linarith
  -- F6f: low bounds on the whole windows (R14a-1)
  have hlow := exit_two hs ha hb hf hcpt hCXf hM0 hM aj bj hab (fun j t x => χ x • G j t x) F hF hXs hXc hXb hX0
  -- RS4: uniform weighted bounds of every order
  have haT : -(|a| + |b|) ≤ a := by linarith [neg_abs_le a, abs_nonneg b]
  have hbT : b ≤ |a| + |b| := by linarith [le_abs_self b, abs_nonneg a]
  have hsb := fun i : ℕ => stab_bounds (d := d) (B := |a| + |b|) hs (abs_nonneg κ) hM0 hCXf hgd i
  choose A hA0 hA using hsb
  set S : ℕ → Set ℝ := fun j => {t | IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j) ∧
    (∀ t ∈ Icc (aj j) (bj j), ∀ m, 1 ≤ m → m ≤ 3 → wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j t)) ≤ Mf + 1) ∧
    t ∈ Icc (aj j) (bj j)} with hSdef
  have hWA : ∀ j, IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j) →
      (∀ t ∈ Icc (aj j) (bj j), ∀ m, 1 ≤ m → m ≤ 3 → wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j t)) ≤ Mf + 1) →
      ∀ t ∈ Icc (aj j) (bj j), ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (F j t) y‖ ≤
        A i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := fun j hFj hlj t ht i y =>
    hA i (aj j) (bj j) (haT.trans (hab j).1) (hab j).2.1 (hab j).2.2.1 ((hab j).2.2.2.trans hbT) hFj (hXs j) (hXc j)
      (hXb j) le_rfl hlj t ht i le_rfl y
  -- F5d: weighted phase convergence on the windows
  have hph : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ t ∈ S j, ∀ z, |F j t z - f t z| ≤ δ := fun δ hδ => by
    obtain ⟨δ0, hδ0, hconv⟩ := conv_window hs hf A (fun n => max (CX n) 0) δ hδ
    filter_upwards [hX0 δ0 hδ0] with j hj t htS z
    have h := hconv (hab j).1 (hab j).2.1 (hab j).2.2.1 (hab j).2.2.2 htS.1 (hXs j) (hXc j) (hXb j)
      (hWA j htS.1 htS.2.1) hj t htS.2.2 z
    refine h.trans (mul_le_of_le_one_right hδ.le (inv_le_one_of_one_le₀ (one_le_pow₀ ?_)))
    linarith [norm_nonneg z]
  -- every derivative (Interp)
  have hFsm : ∀ j, ∀ t ∈ S j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F j t) := fun j t htS =>
    htS.1.smooth_space t htS.2.2
  have hw1 : ∀ y : Phase d, (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) ≤ 1 := fun y =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (neg_nonpos.2 (by positivity))
  have hint := interp_eventually (g := fun j t z => F j t z - f t z) (S := S)
    (fun j t htS => (hFsm j t htS).sub (hfs t (hsubab j htS.2.2)))
    (fun i => ⟨A i + max (Af i) 0, Eventually.of_forall fun j t htS z => by
      have hk : (i : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
      show ‖iteratedFDeriv ℝ i (F j t - f t) z‖ ≤ _
      rw [iteratedFDeriv_sub_apply ((hFsm j t htS).contDiffAt.of_le hk)
        ((hfs t (hsubab j htS.2.2)).contDiffAt.of_le hk)]
      have hw0 : 0 ≤ (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by positivity
      have e1 := hWA j htS.1 htS.2.1 t htS.2.2 i z
      have e2 := (hAf t (hsubab j htS.2.2) i z).trans (mul_le_mul_of_nonneg_right (le_max_left (Af i) 0) hw0)
      have e3 : A i * (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) ≤ A i :=
        mul_le_of_le_one_right (hA0 i) (hw1 z)
      have e4 : max (Af i) 0 * (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) ≤ max (Af i) 0 :=
        mul_le_of_le_one_right (le_max_right _ _) (hw1 z)
      exact (norm_sub_le _ _).trans (by linarith)⟩)
    (fun ε hε => by
      filter_upwards [hph (ε / 2) (by positivity)] with j hj t htS z
      rw [Real.norm_eq_abs]
      linarith [hj t htS z])
  intro k ε hε
  have hall : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (k + 1), ∀ t ∈ S j, ∀ z,
      ‖iteratedFDeriv ℝ i (fun z => F j t z - f t z) z‖ < ε :=
    (eventually_all_finset _).2 fun i _ => hint i ε hε
  filter_upwards [hall, hF, hlow] with j hj hFj hlj t ht z i hi
  have htS : t ∈ S j := ⟨hFj, hlj, ht⟩
  have hk : (i : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have h := hj i (Finset.mem_range.2 (by omega)) t htS z
  rwa [show (fun z => F j t z - f t z) = F j t - f t from rfl,
    iteratedFDeriv_sub_apply ((hFsm j t htS).contDiffAt.of_le hk) ((hfs t (hsubab j ht)).contDiffAt.of_le hk)] at h

-- The binder names of the byte-identical `hstab` text are not all referenced (precedent: sealed `lem_powers`).
set_option linter.unusedVariables false in
/-- **RS5/RS7 (rem:stability clause 2, narrowed name, PRD-50 P50-3).** The type is the clause-2 slice of the `hstab` premise of
G4b v3, byte-identical (R14b-1; generated by `tools/mk_conv.py`). -/
theorem rem_stability_cutoff_conv :
    ∀ (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (κ : ℝ)
      (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
      (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hcpt : HasCompactSupport f₀)
      (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (f : ℝ → Phase d → ℝ) (hf : IsSmoothRieszSol s κ f₀ a b f)
      (Φ : ℝ → Phase d → Phase d) (hΦ : IsSmoothCharFlow s κ f a b Φ)
      (U : Set (Pos d)) (hU : IsOpen U)
      (hKU : closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x} ⊆ U)
      (χ : Pos d → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχU : tsupport χ ⊆ U)
      (hχc : HasCompactSupport χ)
      (hχ1 : ∃ V : Set (Pos d), IsOpen V ∧
        closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x} ⊆ V ∧ ∀ x ∈ V, χ x = 1)
      (G : ℕ → ℝ → Pos d → Pos d)
      (hGx : ∀ j t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G j t) U)
      (hGt : ∀ j, ∀ x ∈ U, Continuous (fun t => G j t x))
      (hGbd : ∀ j k : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G j t) x‖ ≤ C)
      (hG : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ U,
        ‖iteratedFDeriv ℝ k (G j t) x‖ < ε),
      (∀ (aj bj : ℕ → ℝ), (∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b) →
        ∀ F : ℕ → ℝ → Phase d → ℝ,
        (∀ᶠ j in atTop, IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j)) →
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ z, ∀ i ≤ k,
          ‖iteratedFDeriv ℝ i (F j t) z - iteratedFDeriv ℝ i (f t) z‖ < ε) := by
  intro s hs κ f₀ _ _ hcpt a b ha hb f hf _ _ U hU _ χ hχ hχU hχc _ G hGx hGt hGbd hG
  exact fun aj bj hab F hF => conv_core hs ha hb hcpt hf hU hχ hχU hχc hGx hGt hGbd hG aj bj hab F hF

set_option linter.unusedVariables false in
/-- **rem:stability clauses 2 ∧ 3 (narrowed, PRD-50).** The type is the `hstab` premise of G4b v3, byte-identical
(generated by `tools/mk_conv.py`); clause 3 from RS8 `rem_stability_clause3_of_clause2`. -/
theorem rem_stability_cutoff_conv23 :
    ∀ (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (κ : ℝ)
      (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
      (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hcpt : HasCompactSupport f₀)
      (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (f : ℝ → Phase d → ℝ) (hf : IsSmoothRieszSol s κ f₀ a b f)
      (Φ : ℝ → Phase d → Phase d) (hΦ : IsSmoothCharFlow s κ f a b Φ)
      (U : Set (Pos d)) (hU : IsOpen U)
      (hKU : closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x} ⊆ U)
      (χ : Pos d → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχU : tsupport χ ⊆ U)
      (hχc : HasCompactSupport χ)
      (hχ1 : ∃ V : Set (Pos d), IsOpen V ∧
        closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x} ⊆ V ∧ ∀ x ∈ V, χ x = 1)
      (G : ℕ → ℝ → Pos d → Pos d)
      (hGx : ∀ j t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G j t) U)
      (hGt : ∀ j, ∀ x ∈ U, Continuous (fun t => G j t x))
      (hGbd : ∀ j k : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G j t) x‖ ≤ C)
      (hG : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ U,
        ‖iteratedFDeriv ℝ k (G j t) x‖ < ε),
      (∀ (aj bj : ℕ → ℝ), (∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b) →
        ∀ F : ℕ → ℝ → Phase d → ℝ,
        (∀ᶠ j in atTop, IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j)) →
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ z, ∀ i ≤ k,
          ‖iteratedFDeriv ℝ i (F j t) z - iteratedFDeriv ℝ i (f t) z‖ < ε) ∧
      ∀ (aj bj : ℕ → ℝ), (∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b) →
        ∀ (F : ℕ → ℝ → Phase d → ℝ) (Ψ : ℕ → ℝ → Phase d → Phase d),
        (∀ᶠ j in atTop, IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j)) →
        (∀ᶠ j in atTop, IsSmoothCharFlowExt s κ (fun t x => χ x • G j t x) (F j) (aj j) (bj j) (Ψ j)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ z ∈ tsupport f₀,
          ‖Ψ j t z - Φ t z‖ < ε := by
  intro s hs κ f₀ hf₀ hsm hcpt a b ha hb f hf Φ hΦ U hU hKU χ hχ hχU hχc hχ1 G hGx hGt hGbd hG
  have h2 := rem_stability_cutoff_conv s hs κ f₀ hf₀ hsm hcpt a b ha hb f hf Φ hΦ U hU hKU χ hχ hχU hχc hχ1 G hGx hGt
    hGbd hG
  exact ⟨h2, fun aj bj hab F Ψ hF hΨ => rem_stability_clause3_of_clause2 s hs κ f₀ hcpt a b ha hb f hf Φ hΦ U hU χ hχ hχU
    hχc G hGx hGt hGbd hG aj bj hab F Ψ hF hΨ (h2 aj bj hab F hF)⟩

end KineticRiesz.Impl.LaneH.RemStab
