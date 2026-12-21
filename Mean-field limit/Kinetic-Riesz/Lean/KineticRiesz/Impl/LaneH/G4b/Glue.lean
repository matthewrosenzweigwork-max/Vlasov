module

public import KineticRiesz.Impl.LaneH.G4b.ExitBasic

/-! # Lane H checked helper: lem:gavg node G4b-5(a) (gluing a backward and a forward smooth solution)

Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: G4b-5 (global existence on `[-h,h]` for the total solution,
l.7736-7766, via lem_local (1) and (5)) and the assembly of `idealMajorant_of_local_stab`.
* `glueSol fm fp`: `fm` for `t < 0`, `fp` for `t ≥ 0`.
* `glue_ext`: if `fm` solves on `[a,0]`, `fp` on `[0,b]`, and a local solution `fl` on `[-τ,τ]` (`τ > 0`) agrees with
  them near `0`, the glued function solves on `[a,b]`. Joint smoothness at `t = 0` comes from `fl`; no matching of
  time derivatives is needed. The pieces are glued locally (`contDiffOn_of_locally_contDiffOn`, `hasDerivWithinAt_inter`).
* `glue`: the same for lem:local's class `IsSmoothRieszSol`.
* `glue_of_unique`: the agreement near `0` comes from a uniqueness statement of the exact shape of lem_local (1)'s second
  conjunct and the local solution of its first conjunct. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set Filter Topology KineticRiesz

variable {d : ℕ}

/-- Backward piece for `t < 0`, forward piece for `t ≥ 0`. -/
@[expose] noncomputable def glueSol (fm fp : ℝ → Phase d → ℝ) : ℝ → Phase d → ℝ :=
  fun t => if t < 0 then fm t else fp t

theorem glueSol_of_neg {fm fp : ℝ → Phase d → ℝ} {t : ℝ} (ht : t < 0) : glueSol fm fp t = fm t := by
  simp [glueSol, ht]

theorem glueSol_of_nonneg {fm fp : ℝ → Phase d → ℝ} {t : ℝ} (ht : 0 ≤ t) : glueSol fm fp t = fp t := by
  simp [glueSol, not_lt.2 ht]

theorem glueSol_cases {fm fp : ℝ → Phase d → ℝ} {a b t : ℝ} (ht : t ∈ Icc a b) :
    (glueSol fm fp t = fm t ∧ t ∈ Icc a 0) ∨ (glueSol fm fp t = fp t ∧ t ∈ Icc 0 b) := by
  rcases lt_or_ge t 0 with h | h
  · exact Or.inl ⟨glueSol_of_neg h, ht.1, h.le⟩
  · exact Or.inr ⟨glueSol_of_nonneg h, h, ht.2⟩

theorem piece_contDiffOn {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b a' b' : ℝ}
    {f g : ℝ → Phase d → ℝ} {O : Set ℝ}
    (hg : IsSmoothRieszSolExt s κ G f₀ a' b' g) (hsub : Icc a b ∩ O ⊆ Icc a' b')
    (heq : ∀ u ∈ Icc a b ∩ O, f u = g u) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f)
      (Icc a b ×ˢ (univ : Set (Phase d)) ∩ O ×ˢ univ) := by
  have h1 : Icc a b ×ˢ (univ : Set (Phase d)) ∩ O ×ˢ univ ⊆ Icc a' b' ×ˢ univ := by
    rintro ⟨t, z⟩ ⟨⟨ht, -⟩, htO, -⟩
    exact ⟨hsub ⟨ht, htO⟩, mem_univ _⟩
  refine (hg.smooth.mono h1).congr ?_
  rintro ⟨t, z⟩ ⟨⟨ht, -⟩, htO, -⟩
  simp only [Function.uncurry_apply_pair]
  rw [heq t ⟨ht, htO⟩]

theorem piece_equation {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b a' b' t : ℝ}
    {f g : ℝ → Phase d → ℝ} {O : Set ℝ}
    (hg : IsSmoothRieszSolExt s κ G f₀ a' b' g) (hsub : Icc a b ∩ O ⊆ Icc a' b')
    (heq : ∀ u ∈ Icc a b ∩ O, f u = g u) (hO : O ∈ 𝓝 t) (ht : t ∈ Icc a b) (z : Phase d) :
    HasDerivWithinAt (fun u => f u z)
      (-(fderiv ℝ (f t) z (z.2, κ • rieszFieldSmooth s (f t) z.1 + G t z.1))) (Icc a b) t := by
  have htO : t ∈ Icc a b ∩ O := ⟨ht, mem_of_mem_nhds hO⟩
  have h1 := (hg.equation t (hsub htO) z).mono hsub
  rw [← heq t htO] at h1
  have h2 : HasDerivWithinAt (fun u => f u z)
      (-(fderiv ℝ (f t) z (z.2, κ • rieszFieldSmooth s (f t) z.1 + G t z.1))) (Icc a b ∩ O) t :=
    h1.congr_of_mem (fun u hu => congrFun (heq u hu) z) htO
  exact (hasDerivWithinAt_inter hO).1 h2

theorem glue_cover {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b τ : ℝ}
    {fm fp fl : ℝ → Phase d → ℝ}
    (hm : IsSmoothRieszSolExt s κ G f₀ a 0 fm) (hp : IsSmoothRieszSolExt s κ G f₀ 0 b fp)
    (hl : IsSmoothRieszSolExt s κ G f₀ (-τ) τ fl)
    (hlm : ∀ t ∈ Icc (max (-τ) a) 0, fl t = fm t) (hlp : ∀ t ∈ Icc 0 (min τ b), fl t = fp t)
    (hτ : 0 < τ) (t : ℝ) :
    ∃ O : Set ℝ, IsOpen O ∧ t ∈ O ∧ ∃ (a' b' : ℝ) (g : ℝ → Phase d → ℝ),
      IsSmoothRieszSolExt s κ G f₀ a' b' g ∧ Icc a b ∩ O ⊆ Icc a' b' ∧
      ∀ u ∈ Icc a b ∩ O, glueSol fm fp u = g u := by
  rcases lt_trichotomy t 0 with h | h | h
  · refine ⟨Iio 0, isOpen_Iio, h, a, 0, fm, hm, fun u hu => ⟨hu.1.1, le_of_lt hu.2⟩,
      fun u hu => glueSol_of_neg hu.2⟩
  · refine ⟨Ioo (-τ) τ, isOpen_Ioo, ?_, -τ, τ, fl, hl, fun u hu => ⟨hu.2.1.le, hu.2.2.le⟩, ?_⟩
    · rw [h]; exact ⟨neg_lt_zero.2 hτ, hτ⟩
    · intro u hu
      rcases lt_or_ge u 0 with hu0 | hu0
      · rw [glueSol_of_neg hu0]
        exact (hlm u ⟨max_le hu.2.1.le hu.1.1, hu0.le⟩).symm
      · rw [glueSol_of_nonneg hu0]
        exact (hlp u ⟨hu0, le_min hu.2.2.le hu.1.2⟩).symm
  · refine ⟨Ioi 0, isOpen_Ioi, h, 0, b, fp, hp, fun u hu => ⟨le_of_lt hu.2, hu.1.2⟩,
      fun u hu => glueSol_of_nonneg (le_of_lt hu.2)⟩

/-- G4b-5(a): gluing, for the class with a fixed external field `G`. -/
theorem glue_ext {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b τ : ℝ}
    {fm fp fl : ℝ → Phase d → ℝ}
    (hm : IsSmoothRieszSolExt s κ G f₀ a 0 fm) (hp : IsSmoothRieszSolExt s κ G f₀ 0 b fp)
    (hτ : 0 < τ) (hl : IsSmoothRieszSolExt s κ G f₀ (-τ) τ fl)
    (hlm : ∀ t ∈ Icc (max (-τ) a) 0, fl t = fm t) (hlp : ∀ t ∈ Icc 0 (min τ b), fl t = fp t) :
    IsSmoothRieszSolExt s κ G f₀ a b (glueSol fm fp) := by
  have hcov := glue_cover hm hp hl hlm hlp hτ
  refine
    { smooth := ?_
      initial := ?_
      decay := ?_
      density_integrable := ?_
      force_integrable := ?_
      equation := ?_ }
  · refine contDiffOn_of_locally_contDiffOn ?_
    rintro ⟨t, z⟩ -
    obtain ⟨O, hO, htO, a', b', g, hg, hsub, heq⟩ := hcov t
    exact ⟨O ×ˢ univ, hO.prod isOpen_univ, ⟨htO, mem_univ _⟩, piece_contDiffOn hg hsub heq⟩
  · rw [glueSol_of_nonneg le_rfl]
    exact hp.initial
  · intro k L
    obtain ⟨Cm, hCm⟩ := hm.decay k L
    obtain ⟨Cp, hCp⟩ := hp.decay k L
    refine ⟨max Cm Cp, fun t ht z j hj => ?_⟩
    rcases glueSol_cases (fm := fm) (fp := fp) ht with ⟨he, ht'⟩ | ⟨he, ht'⟩
    · rw [he]; exact (hCm t ht' z j hj).trans (le_max_left _ _)
    · rw [he]; exact (hCp t ht' z j hj).trans (le_max_right _ _)
  · intro t ht x
    rcases glueSol_cases (fm := fm) (fp := fp) ht with ⟨he, ht'⟩ | ⟨he, ht'⟩
    · rw [he]; exact hm.density_integrable t ht' x
    · rw [he]; exact hp.density_integrable t ht' x
  · intro t ht x
    rcases glueSol_cases (fm := fm) (fp := fp) ht with ⟨he, ht'⟩ | ⟨he, ht'⟩
    · rw [he]; exact hm.force_integrable t ht' x
    · rw [he]; exact hp.force_integrable t ht' x
  · intro t ht z
    obtain ⟨O, hO, htO, a', b', g, hg, hsub, heq⟩ := hcov t
    exact piece_equation hg hsub heq (hO.mem_nhds htO) ht z

/-- G4b-5(a): gluing in lem:local's class. -/
theorem glue {s κ : ℝ} {f₀ : Phase d → ℝ} {a b τ : ℝ} {fm fp fl : ℝ → Phase d → ℝ}
    (hm : IsSmoothRieszSol s κ f₀ a 0 fm) (hp : IsSmoothRieszSol s κ f₀ 0 b fp)
    (hτ : 0 < τ) (hl : IsSmoothRieszSol s κ f₀ (-τ) τ fl)
    (hlm : ∀ t ∈ Icc (max (-τ) a) 0, fl t = fm t) (hlp : ∀ t ∈ Icc 0 (min τ b), fl t = fp t) :
    IsSmoothRieszSol s κ f₀ a b (glueSol fm fp) :=
  glue_ext hm hp hτ hl hlm hlp

/-- G4b-5(a): gluing, with the agreement near `0` taken from the shapes of lem_local (1): a local solution on
`[-τ,τ]` and uniqueness on every `[a,b] ∋ 0`. -/
theorem glue_of_unique {s κ : ℝ} {f₀ : Phase d → ℝ} {a b : ℝ} {fm fp : ℝ → Phase d → ℝ}
    (hloc : ∃ τ : ℝ, 0 < τ ∧ ∃ f, IsSmoothRieszSol s κ f₀ (-τ) τ f)
    (huniq : ∀ (a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f →
      IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f t = f' t)
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (hm : IsSmoothRieszSol s κ f₀ a 0 fm) (hp : IsSmoothRieszSol s κ f₀ 0 b fp) :
    IsSmoothRieszSol s κ f₀ a b (glueSol fm fp) := by
  obtain ⟨τ, hτ, fl, hl⟩ := hloc
  refine glue hm hp hτ hl ?_ ?_
  · intro t ht
    exact huniq (max (-τ) a) 0 (max_le (neg_nonpos.2 hτ.le) ha) le_rfl fl fm
      (IsSmoothRieszSol.restrict hl (le_max_left _ _) hτ.le)
      (IsSmoothRieszSol.restrict hm (le_max_right _ _) le_rfl) t ht
  · intro t ht
    exact huniq 0 (min τ b) le_rfl (le_min hτ.le hb) fl fp
      (IsSmoothRieszSol.restrict hl (neg_nonpos.2 hτ.le) (min_le_left _ _))
      (IsSmoothRieszSol.restrict hp le_rfl (min_le_right _ _)) t ht

end KineticRiesz.Impl.LaneH.G4b
