module

public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.CharFlow

/-!
# appB#contraction-class: uniqueness in the weighted characteristic class

Assembly of `weightedCharSol_eqOn` from `KernelGradBound` (kernel/weight estimates, force
Lipschitz/bound discharge) and `CharFlow` (transport node, `hmeas` discharge, uniqueness core).
Requires both modules to be importable (staged).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA

open MeasureTheory Set
open scoped ENNReal NNReal

/-- appB#contraction-class (A.B.contr.class; l.8681-8695, "the same inequality gives
uniqueness"): two members of the weighted class on `[0,T]` with the same `f₀` agree on `[0,T]`.
This is the uniqueness half of `vlasovSolOn_existsUnique` (R-6b form: equality on `Icc 0 T`). -/
theorem weightedCharSol_eqOn {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hsd : s < (d : ℝ) - 1) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ}
    {f f' : ℝ → Phase d → ℝ} {Φ Φ' : ℝ → Phase d → Phase d}
    (h : IsWeightedCharSol K w f₀ T f Φ) (h' : IsWeightedCharSol K w f₀ T f' Φ') :
    ∀ t ∈ Icc (0 : ℝ) T, f t = f' t ∧ Φ t = Φ' t := by
  obtain ⟨L, B, hL, hB⟩ := weightedCharSol_force_lip_bdd hd hK2 hKb hsd hw h
  obtain ⟨L', B', hL', hB'⟩ := weightedCharSol_force_lip_bdd hd hK2 hKb hsd hw h'
  obtain ⟨Cc, hCc⟩ := conv_bound_of_lt_ae hd hK2 hKb hsd hw
  obtain ⟨Cw, hCw⟩ := weight_local_comparison hw
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  exact weightedCharSol_eqOn_of hKm hw.1 hCw
    (fun t g M hg x hgm => ((hCc t g M hg x).2 hgm).2) h h' hL hB hL' hB'

end KineticRiesz.LaneA
