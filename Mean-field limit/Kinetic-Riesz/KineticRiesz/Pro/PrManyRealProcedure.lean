module
public import KineticRiesz.Pro.PrManyFinalAssembly

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set Filter Topology InformationTheory
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open scoped ENNReal NNReal

variable {d q : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {c s θ : ℝ}
  {nG : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

def AdmissibleInput (μ : Phase d → ℝ) (n : ℕ) (η b : ℝ)
    (R : Measure (Config d n)) : Prop :=
  IsProbabilityMeasure R ∧ IsSymmetric R ∧ klDiv R (prodLaw μ n) ≤ ENNReal.ofReal b ∧
    ∀ hn : 1 ≤ n, R.map (fun Z => Z ⟨0,hn⟩) ≤ ENNReal.ofReal (1+η) • densMeas μ

/-- The exact single procedure for all N and input joint densities. Returning the
retained part is an internal choice; the head's Proc is simply its Q projection. -/
def actualProc (v : (N : ℕ) → Option (ProcedureRow hq μ θ N (sd N)))
    (hbump : BumpWith q hq c h μ) (s : ℝ) (η b : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (N : ℕ) (R : Measure (Config d (nG N))) :
    ProcedureOutput hq μ θ N (sd N) R := by
  classical
  by_cases hA : AdmissibleInput μ (nG N) (η (nG N)) (b (nG N)) R
  · cases hr : v N with
    | none => exact productOutput hbump R
    | some V =>
      by_cases hm : 0 < (V.good R s (η (nG N))) univ
      · have := hA.1
        exact (choose_row_output V hbump hA.2.1 (hη _) hA.2.2.2 hm).choose
      · exact productOutput hbump R
  · exact productOutput hbump R

theorem actualProc_retained (v : (N : ℕ) → Option (ProcedureRow hq μ θ N (sd N)))
    (hb : BumpWith q hq c h μ) (s : ℝ) (η b : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (N : ℕ) {R : Measure (Config d (nG N))}
    (hA : AdmissibleInput μ (nG N) (η (nG N)) (b (nG N)) R)
    {V : ProcedureRow hq μ θ N (sd N)} (hv : v N = some V)
    (hD : 0 < (V.good R s (η (nG N))) univ) :
    (actualProc v hb s η b hη N R).P = V.good R s (η (nG N)) := by
  classical
  have gen : ∀ {α : Type _} {X : Sort _} {a b : α} (h : a = b) (f : (t : α) → a = t → X),
      f a rfl = f b h := by
    intro α X a b h f; subst h; rfl
  have er : ∀ {α : Type _} {Y : Sort _} {a b : α} {C : α → Prop} (f : C a → Y) (p : a = b)
      (q : C b), (Eq.rec (motive := fun x _ => C x → Y) f p : C b → Y) q = f (p ▸ q) := by
    intro α Y a b C f p q; subst p; rfl
  unfold actualProc
  rw [dif_pos hA]
  refine (congrArg (fun o => ProcedureOutput.P o) (gen hv _)).trans ?_
  dsimp only
  rw [er,dif_pos hD]
  have := hA.1
  exact (choose_row_output V hb hA.2.1 (hη _) hA.2.2.2 hD).choose_spec

theorem actual_proc_mass (v : (N : ℕ) → Option (ProcedureRow hq μ θ N (sd N)))
    (hb : BumpWith q hq c h μ) (s : ℝ) (η b : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (hηlim : Tendsto (fun N => η (nG N)) atTop (𝓝 0))
    (R : (N : ℕ) → Measure (Config d (nG N)))
    (hA : ∀ N, AdmissibleInput μ (nG N) (η (nG N)) (b (nG N)) (R N))
    (hv : ∀ᶠ N in atTop, (v N).isSome)
    (hthin : Tendsto (fun N => thinReps μ (trimScale (nG N)) (R N) univ) atTop (𝓝 1))
    (hbad : Tendsto (fun N => match v N with
      | none => 0
      | some V => ((R N).prod (configMeas V.f)) (V.bad s)) atTop (𝓝 0)) :
    let O := fun N => actualProc v hb s η b hη N (R N)
    Tendsto (fun N => (O N).P univ) atTop (𝓝 1) ∧
      ∀ᶠ N in atTop, ∃ V, v N = some V ∧ (O N).P = V.good (R N) s (η (nG N)) := by
  dsimp only
  have hR (N) := (hA N).1
  let D (N : ℕ) := match v N with
    | none => 0
    | some V => V.good (R N) s (η (nG N))
  have hD (N) : D N univ ≤ 1 := by
    unfold D
    cases hvN : v N with
    | none => simp
    | some V =>
      dsimp only
      have hu : 0 < trimScale (nG N) := by
        have hpos : 0 < nG N := (V.e ⟨0,V.positiveN⟩).1.pos
        unfold trimScale
        exact pow_pos (inv_pos.2 (by exact_mod_cast hpos)) 2
      have hle : V.good (R N) s (η (nG N)) ≤ V.raw (R N) :=
        retainedData_le V.e (R N) V.noise hb hu (by have := hη (nG N); positivity)
      have : IsProbabilityMeasure (V.raw (R N)) := raw_experiment_prob V.e (R := R N) V.noise
      exact (hle univ).trans_eq measure_univ
  have he : ∀ᶠ N in atTop, ∃ V, v N = some V ∧ D N = V.good (R N) s (η (nG N)) := by
    filter_upwards [hv] with N hN
    cases hf : v N with
    | none => simp [hf] at hN
    | some V => exact ⟨V,rfl,by simp [D,hf]⟩
  have hl := retained_mass_limit v R (fun N => η (nG N)) (fun _ => hη _) hηlim D hD he hb hthin hbad
  have he' : ∀ᶠ N in atTop, ∃ V, v N = some V ∧
      (actualProc v hb s η b hη N (R N)).P = V.good (R N) s (η (nG N)) ∧
      D N = V.good (R N) s (η (nG N)) := by
    filter_upwards [he,hl.eventually (lt_mem_nhds (by norm_num : (0:ℝ≥0∞) < 1))] with N h hN
    obtain ⟨V,hV,hD⟩ := h
    exact ⟨V,hV,actualProc_retained v hb s η b hη N (hA N) hV (hD ▸ hN),hD⟩
  exact ⟨hl.congr' (he'.mono (fun N ⟨V,_,h,hD⟩ => by dsimp only; rw [h,hD])), he'.mono
    (fun _ ⟨V,hV,h,_⟩ => ⟨V,hV,h⟩)⟩

end KineticRiesz.Pro.PrMany
