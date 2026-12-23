module
public import KineticRiesz.Ext.KRLaw.Data
public import KineticRiesz.Ext.KRRec.Ball
public import KineticRiesz.Impl.LaneG.FailEntLower
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open ProbabilityTheory
abbrev Unshifted (d : ℕ) := (Pos d × Pos d) × (ℝ × Pos d × Pos d × ℝ)

@[expose] def bases (D : FailData d) (j n : ℕ) :=
  Measure.pi fun _ : Fin n => (cpLaw D j).prod (pairParamLaw D.π D.ϑ D.g)

@[expose] def interlace (u : Fin n → Unshifted d) (v : Fin n → ℝ) :
    Fin n → Param d := fun i => ((u i).1,(u i).2,v i)

lemma param_split {D : FailData d} (j n : ℕ) (hd : 2 ≤ d) (hD : IsFailData d s D)
    (A : Set (Fin n → Param d)) (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin n => params D j) A =
    ∫⁻ v, bases D j n ((fun u => interlace u v) ⁻¹' A) ∂(Measure.pi fun _ => shiftLaw) := by
  have := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hD j
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hD
  obtain ⟨-, hπ0, hπ1, -, -, -, hϑ0, hϑ1, -, ε, hcap⟩ := hpair hd
  obtain ⟨-, -, -, -, hg0, -, hg1, -⟩ := hcap
  have := isProbabilityMeasure_pairParamLaw D.π D.ϑ D.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  let μ := cpLaw D j
  let ν := pairParamLaw D.π D.ϑ D.g
  let η := Measure.pi fun _ : Fin n => shiftLaw
  have mp : MeasurePreserving (fun z : (Fin n → Unshifted d) × (Fin n → ℝ) => interlace z.1 z.2)
      ((bases D j n).prod η) (Measure.pi fun _ => params D j) :=
    (measurePreserving_pi (fun _ : Fin n => (μ.prod ν).prod shiftLaw)
      (fun _ => μ.prod (ν.prod shiftLaw)) fun _ => measurePreserving_prodAssoc μ ν shiftLaw).comp
      (measurePreserving_arrowProdEquivProdArrow (Unshifted d) ℝ (Fin n)
        (fun _ => μ.prod ν) (fun _ => shiftLaw)).symm
  have : IsProbabilityMeasure (bases D j n) := by unfold bases; infer_instance
  rw [← mp.measure_preimage hA.nullMeasurableSet, Measure.prod_apply_symm (mp.measurable hA)]
  rfl

@[expose] def basePart (p : Param d) : Unshifted d := (p.1,p.2.1)

@[expose] def offset (h : ℝ) (w : Fin n → Param d) : Fin n → ℝ := fun i => h*(w i).2.2

@[expose] def iid (D : FailData d) (j n : ℕ) := Measure.pi fun _ : Fin n => params D j


theorem section_le {D : FailData d} {j K : ℕ} (hd : 2 ≤ d) (hD : IsFailData d s D)
    (sys : System s lam ℓ h c S n K)
    {Z : (Fin n → Unshifted d) → Config d (2*n)} {B : ℝ} (hB : 0 ≤ B)
    (hz : ∀ U, MeasurableSet U → bases D j n (Z ⁻¹' U) ≤ ENNReal.ofReal B * volume U)
    {A : Set (Fin n → Param d)} (hA : MeasurableSet A)
    (f : (Fin n → Param d) → Config d (2*n)) (hf : Measurable f)
    (hX : ∀ w ∈ A, ∃ X : ℝ → Config d (2*n),
      Track s lam ℓ h c S (offset h w) X ∧ frozen (offset h w) X = Z (basePart ∘ w) ∧
        f w = X (-h)) (x : Config d (2*n)) {r : ℝ} (hr : 0 < r) :
    iid D j n (f ⁻¹' ball x r ∩ A) ≤
      ENNReal.ofReal (cost d (2*n) K ℓ * B) * volume (ball x r) := by
  unfold iid
  rw [param_split j n hd hD _ ((hf measurableSet_ball).inter hA)]
  refine le_trans (b := ∫⁻ _v : Fin n → ℝ,
    ENNReal.ofReal (cost d (2*n) K ℓ * B) * volume (ball x r) ∂(Measure.pi fun _ => shiftLaw))
    (lintegral_mono fun v => ?_) (by simp)
  let a := (fun u => interlace u v) ⁻¹' A
  let τ : Fin n → ℝ := fun i => h * v i
  choose! X h1 h2 h3 using hX
  apply le_trans _ (ball_le (by omega : 0 < d) sys hB hz (A:=a) (τ:=τ)
    (fun u => X (interlace u v)) (fun u hu => ⟨h1 _ hu,h2 _ hu⟩) x hr)
  apply measure_mono
  intro u hu
  refine ⟨hu.2, ?_⟩
  rw [← h3 _ hu.2]
  exact hu.1

end KineticRiesz.Pro.Round.Recovery
