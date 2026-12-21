module
public import KineticRiesz.Impl.LaneE.C4Boot5
public import KineticRiesz.Impl.LaneE.C4Boot6
public import KineticRiesz.Impl.LaneE.C4Boot7
public import KineticRiesz.Impl.LaneE.C4Boot8
public import KineticRiesz.Impl.LaneE.C4Facts
public import KineticRiesz.Impl.LaneD.L4Boot

/-! Closed-interval bootstrap for the transverse cut, manuscript lines 5359–5375. -/

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set
open scoped NNReal

theorem cut_bootstrap {D W : ℝ → ℝ} {b T A c : ℝ} (hb : 0 ≤ b) (hbT : b ≤ T)
    (hD : Continuous D) (hW : Continuous W) (hD0 : ∀ t ∈ Icc (0 : ℝ) b, 0 ≤ D t)
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hsmall : c * Real.exp (A * T) ≤ 1 / 2)
    (hinit : D 0 + W 0 ≤ c)
    (hstep : ∀ u ∈ Icc (0 : ℝ) b, (∀ r ∈ Icc (0 : ℝ) u, W r ≤ 1) →
      D u + W u ≤ c + A * ∫ r in (0 : ℝ)..u, (D r + W r)) :
    ∀ t ∈ Icc (0 : ℝ) b, D t + W t ≤ c * Real.exp (A * T) := by
  have improve : ∀ t ∈ Icc (0 : ℝ) b, (∀ r ∈ Icc (0 : ℝ) t, W r ≤ 1) →
      D t + W t ≤ c * Real.exp (A * T) := by
    intro t ht h
    have hj := gap_gronwall (φ := fun r => D r + W r) (t₁ := t) hA hc (hD.add hW).continuousOn
      (fun u hu => hstep u ⟨hu.1, hu.2.trans ht.2⟩ fun r hr => h r ⟨hr.1, hr.2.trans hu.2⟩)
      t ⟨ht.1, le_rfl⟩
    exact hj.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ht.2.trans hbT) hA)) hc)
  have hzero : W 0 < 1 := by
    have h0 := hD0 0 ⟨le_rfl, hb⟩
    have he := Real.one_le_exp_iff.mpr (mul_nonneg hA (hb.trans hbT))
    linarith [le_mul_of_one_le_right hc he]
  have hw := LaneD.L4Boot.bootstrap_cont (T := b) hW.continuousOn hzero
    (fun t ht h => by linarith [improve t ht h, hD0 t ht])
  exact fun t ht => improve t ht fun r hr => hw r ⟨hr.1, hr.2.trans ht.2⟩

variable {d : ℕ}

theorem gap_controls {s b R : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) (hb : 0 ≤ b)
    {F G : Phase d → ℝ} {f g : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 F 0 b f) (hg : IsSmoothRieszSol s 1 G 0 b g)
    (hfR : ∀ t ∈ Icc (0 : ℝ) b, ∀ z, f t z ≠ 0 → ‖z‖ ≤ R)
    (hgR : ∀ t ∈ Icc (0 : ℝ) b, ∀ z, g t z ≠ 0 → ‖z‖ ≤ R) :
    ∃ D W : ℝ → ℝ, Continuous D ∧ Continuous W ∧ ∀ r ∈ Icc (0 : ℝ) b,
      let H := fun x => rieszFieldSmooth s (g r) x - rieszFieldSmooth s (f r) x
      (0 ≤ D r ∧ 0 ≤ W r) ∧
      (∀ x, ‖H x‖ ≤ D r) ∧ (∀ x y, ‖H x - H y‖ ≤ W r * ‖x - y‖) ∧
      (∀ B, (∀ x, ‖H x‖ ≤ B) → D r ≤ B) ∧
      (∀ B, (∀ x, ‖fderiv ℝ H x‖ ≤ B) → W r ≤ B) ∧ (∀ x, ‖fderiv ℝ H x‖ ≤ W r) := by
  let H := fun r x => rieszFieldSmooth s (g r) x - rieszFieldSmooth s (f r) x
  let J := fun r => fderiv ℝ (H r)
  have hs := X5b.lemRange_of hs0 hsd
  obtain ⟨Cf, -, hf'⟩ := sol_field_c11 hs hf
  obtain ⟨Cg, -, hg'⟩ := sol_field_c11 hs hg
  have hJ : ∀ r ∈ Icc (0 : ℝ) b, ∀ x, J r x =
      fderiv ℝ (rieszFieldSmooth s (g r)) x - fderiv ℝ (rieszFieldSmooth s (f r)) x :=
    fun r hr x => ((hg' r hr).1 x).hasFDerivAt.sub ((hf' r hr).1 x).hasFDerivAt |>.fderiv
  have hbd : ∀ r ∈ Icc (0 : ℝ) b, ∀ x, ‖H r x‖ ≤ Cg + Cf ∧ ‖J r x‖ ≤ Cg + Cf := by
    intro r hr x
    rw [hJ r hr]
    exact ⟨(norm_sub_le _ _).trans (add_le_add ((hg' r hr).2.1 x) ((hf' r hr).2.1 x)),
      (norm_sub_le _ _).trans (add_le_add ((hg' r hr).2.2.1 x) ((hf' r hr).2.2.1 x))⟩
  have hu : ∀ ε > 0, ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) b, ∀ t' ∈ Icc (0 : ℝ) b,
      dist t t' < η → ∀ x, ‖H t x - H t' x‖ ≤ ε ∧ ‖J t x - J t' x‖ ≤ ε := by
    intro ε hε
    obtain ⟨η, hη, hfη⟩ := sol_field_time_unif hs0 hsd hf hfR (half_pos hε)
    obtain ⟨ρ, hρ, hgρ⟩ := sol_field_time_unif hs0 hsd hg hgR (half_pos hε)
    refine ⟨min η ρ, lt_min hη hρ, fun t ht t' ht' h x => ?_⟩
    have ha := hfη t ht t' ht' (lt_min_iff.mp h).1 x
    have hb' := hgρ t ht t' ht' (lt_min_iff.mp h).2 x
    have aux {V : Type} [NormedAddCommGroup V] {a b c d : V}
        (h₁ : ‖a - c‖ ≤ ε/2) (h₂ : ‖b - d‖ ≤ ε/2) : ‖a - b - (c - d)‖ ≤ ε := by
      rw [show a - b - (c - d) = (a - c) - (b - d) by abel]
      exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))
    rw [hJ t ht, hJ t' ht']
    exact ⟨aux hb'.1 ha.1, aux hb'.2 ha.2⟩
  refine ⟨fun t => supN (H (projIcc 0 b hb t)), fun t => supN (J (projIcc 0 b hb t)),
    continuous_supN_proj hb (H := H) (fun t ht => ⟨_, fun x => (hbd t ht x).1⟩) ?_,
    continuous_supN_proj hb (H := J) (fun t ht => ⟨_, fun x => (hbd t ht x).2⟩) ?_, ?_⟩
  · intro ε hε
    obtain ⟨η, hη, h⟩ := hu ε hε
    exact ⟨η, hη, fun t ht t' ht' h' x => (h t ht t' ht' h' x).1⟩
  · intro ε hε
    obtain ⟨η, hη, h⟩ := hu ε hε
    exact ⟨η, hη, fun t ht t' ht' h' x => (h t ht t' ht' h' x).2⟩
  · intro r hr
    simp only [projIcc_of_mem hb hr]
    have hW := le_supN (F := J r) (fun x => (hbd r hr x).2)
    refine ⟨⟨supN_nonneg _, supN_nonneg _⟩, le_supN (F := H r) (fun x => (hbd r hr x).1),
      ?_, fun _ h => supN_le h, fun _ h => supN_le h, hW⟩
    exact fun x y => Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := H r)
      (fun z _ => ((hg' r hr).1 z).sub ((hf' r hr).1 z)) (fun z _ => hW z)
      convex_univ (mem_univ _) (mem_univ _)

end KineticRiesz.Impl.LaneE.C4
