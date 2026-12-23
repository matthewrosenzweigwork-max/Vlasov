module

public import KineticRiesz.Pro.EstAvgPair

/-! LE-18f in a form independent of which of the two phases is fixed. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Est
open KineticRiesz.Impl.LaneF

open KineticRiesz.LaneF KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneZ.LemEst

variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s c H Tst t b : ℝ} {f₀ h : Phase d → ℝ}
    {ζ : Pos d → ℝ} {χ φ : ℝ → ℝ} {side : Fin n → Fin q → ℕ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {i j : Fin n}
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]

variable {C M B D K : ℝ}

def MomentAt (ν : Measure Ω) (hq : 2 * q ≤ d)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i j : Fin n)
    (t b M K : ℝ) (a a' : Ω → Phase d) (w : Ω → ℝ) : Prop :=
  ∀ Λ : ℝ, 0 ≤ Λ → ∀ u ∈ Ioc (0 : ℝ) (Real.sqrt b), ∀ v ∈ Ioc (0 : ℝ) (Real.sqrt b),
    ∫⁻ ω, ENNReal.ofReal (Λ * w ω * profile hq Ψ i j M b t u (a ω) (a' ω)) *
      ENNReal.ofReal (Λ * w ω * profile hq Ψ i j M b t v (a ω) (a' ω)) ∂ν ≤
        ENNReal.ofReal (K * Λ ^ 2 * b ^ (((d - q : ℕ) : ℝ))) *
          ENNReal.ofReal (kerMin (((d - q : ℕ) : ℝ)) ((v - u) / b))

theorem pair_estimate (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (ht : t ∈ Icc (0 : ℝ) Tst)
    (hwin : t + Real.sqrt b ≤ Tst) (hb : 0 < b) (hb1 : b ≤ 1) (hp : 1 < ((d - q : ℕ) : ℝ))
    (hbump : BumpWith q hq c h f₀) (hχ : Continuous χ) (hφ : Continuous φ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hpt : PointBounds s hq f₀ h χ H φ N side Ψ b i j t C M)
    (hint : TimeInt s hq f₀ h χ H φ N side Ψ b i j t)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hD : 2 * B * kerFactor ((d - q : ℕ) : ℝ) K ≤ D)
    {a a' : Ω → Phase d} {w : Ω → ℝ} (ha : Measurable a) (ha' : Measurable a') (hw : Measurable w)
    (hpos : ∀ᵐ ω ∂ν, 0 < compDens f₀ Ψ i t (a ω) ∧ 0 < compDens f₀ Ψ j t (a' ω))
    (hdom : ∀ ω, 0 < compDens f₀ Ψ i t (a ω) → 0 < compDens f₀ Ψ j t (a' ω) →
      DomAt s hq f₀ h χ H φ N side Ψ b i j t M B (w ω) (a ω) (a' ω))
    (hm : MomentAt ν hq Ψ i j t b M K a a' w) :
    eLpNorm (fun ω => avgV s hq f₀ h χ H φ N side Ψ b i j t (a ω) (a' ω)) 2 ν +
      eLpNorm (fun ω => gradL s hq f₀ h χ H φ N side Ψ b i j t (a ω) (a' ω)) 2 ν ≤
        ENNReal.ofReal (D * b ^ (1 / 4 - orbitExcess d q s)) ∧
    eLpNorm (fun ω => avgU s hq f₀ h χ H φ N side Ψ b i j t (a ω) (a' ω)) 2 ν ≤
      ENNReal.ofReal (D * b ^ (1 / 2 + (1 / 4 - orbitExcess d q s))) := by
  let Λ := B * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))
  have hΛ : 0 ≤ Λ := by unfold Λ; positivity
  have hX := measurable_Xcl hΨ ht i j b M Λ ha ha' hw
  obtain ⟨hh,hf₀⟩ := continuous_measurable_of_bump hbump
  have hf := aesm_transKernel hΨ i j ht hwin H b hf₀ hh hχ hφ ν
    (fun ω => (a ω, a' ω)) (ha.prodMk ha')
  have hg := hpos.mono (fun ω ho => grad_formula hΨ ht hb hb1 hbump hC hM hH hpt hint ho.1 ho.2)
  refine triplet_estimate (e := orbitExcess d q s) hb hp hK hB hD _ hX ?_
    (fun u ω => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (a ω) (a' ω))
    (fun u ω => velDer s hq f₀ h χ H φ N side Ψ b i j t u (a ω) (a' ω))
    (fun ω => gradL s hq f₀ h χ H φ N side Ψ b i j t (a ω) (a' ω))
    hf (aesm_gradL hΨ ht hwin hb hf₀ hh hχ hφ ha ha' (hg.mono (fun _ h => h.1)))
    (hg.mono (fun _ h => h.2)) ?_
  · intro u hu v hv
    rw [Xcl_eq hwin hu, Xcl_eq hwin hv]
    exact hm Λ hΛ u hu v hv
  · filter_upwards [hpos] with ω ho
    intro u hu
    rw [Xcl_eq hwin hu]
    have hd := hdom ω ho.1 ho.2 u hu
    exact ⟨ENNReal.ofReal_le_ofReal hd.1, ENNReal.ofReal_le_ofReal hd.2⟩

end KineticRiesz.Pro.Est

