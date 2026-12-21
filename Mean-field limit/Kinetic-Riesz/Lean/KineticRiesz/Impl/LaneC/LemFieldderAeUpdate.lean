module

public import KineticRiesz.Impl.LaneA.ForceC1
public import KineticRiesz.Frozen.Shared.Config
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# lem:fieldder, conjunct 1: Rademacher in one endpoint velocity, a.e. in the configuration

Consumer: lem:fieldder conjunct 1 (`∀ᵐ Z ∂P_t, ∀ k, v ↦ P_i(Z with v_k = v)` differentiable at
`v_k`) in the case `k = i` of the third range, where the map is only locally Lipschitz.

Generic statement: suppose `F Z` is locally Lipschitz, jointly continuous in `(Z, v)`, and does not
depend on `v_i`. Then for a product law `μ₁^{⊗N}` with `μ₁ ≪ Lebesgue`, `F Z` is differentiable
at `v_i` for a.e. `Z`. The proof is Fubini over `Z = (z_i, rest)` followed by Rademacher in `v_i`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz

variable {d : ℕ}

theorem ae_differentiableAt_update {N : ℕ} (μ₁ : Measure (Phase d)) [SigmaFinite μ₁]
    (hμ : μ₁ ≪ volume) (i : Fin N) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Config d N → Pos d → E}
    (hc : Continuous (Function.uncurry F))
    (hdep : ∀ Z v, F (Function.update Z i ((Z i).1, v)) = F Z)
    (hL : ∀ Z, LocallyLipschitz (F Z)) :
    ∀ᵐ Z ∂(Measure.pi fun _ : Fin N => μ₁), DifferentiableAt ℝ (F Z) (Z i).2 := by
  borelize E
  have hS : MeasurableSet {p : Config d N × Pos d | DifferentiableAt ℝ (F p.1) p.2} :=
    measurableSet_of_differentiableAt_with_param ℝ hc
  set Tset : Set (Config d N) := {Z | DifferentiableAt ℝ (F Z) (Z i).2} with hTdef
  have hT : MeasurableSet Tset :=
    hS.preimage (measurable_id.prodMk (measurable_pi_apply i).snd)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.pos; omega⟩
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase d) i with he
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) i
  set U : Set (Phase d × (Fin n → Phase d)) := {q | e.symm q ∈ Tset} with hUdef
  have hU : MeasurableSet U := e.symm.measurable hT
  suffices h : ∀ᵐ q ∂(μ₁.prod (Measure.pi fun _ : Fin n => μ₁)), q ∈ U by
    have h2 := hmp.quasiMeasurePreserving.ae h
    filter_upwards [h2] with Z hZ
    have : e.symm (e Z) ∈ Tset := hZ
    rwa [MeasurableEquiv.symm_apply_apply] at this
  rw [Measure.ae_prod_mem_iff_ae_ae_mem hU]
  rw [Measure.ae_ae_comm (p := fun z rest => (z, rest) ∈ U) hU]
  refine Eventually.of_forall fun rest => hμ.ae_le ?_
  have hU' : MeasurableSet {z : Pos d × Pos d | (z, rest) ∈ U} :=
    hU.preimage (measurable_id.prodMk measurable_const)
  have hvol : (volume : Measure (Phase d)) = (volume : Measure (Pos d)).prod volume :=
    Measure.volume_eq_prod _ _
  rw [hvol]
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hU').2 ?_
  refine Eventually.of_forall fun x => ?_
  set Z₀ : Config d (n + 1) := e.symm ((x, 0), rest) with hZ₀
  have hes : ∀ q : Phase d × (Fin n → Phase d), e.symm q = Fin.insertNth i q.1 q.2 :=
    fun q => rfl
  have hZ₀i : Z₀ i = (x, 0) := by
    rw [hZ₀, hes]; exact Fin.insertNth_apply_same _ _ _
  have hg : ∀ v : Pos d, e.symm ((x, v), rest) = Function.update Z₀ i ((Z₀ i).1, v) := by
    intro v
    rw [hZ₀i, hZ₀, hes, hes, Fin.update_insertNth]
  filter_upwards [KineticRiesz.Impl.LaneA.ForceC1.ae_differentiableAt_of_locallyLipschitz
    (volume : Measure (Pos d)) (hL Z₀)] with v hv
  show e.symm ((x, v), rest) ∈ Tset
  simp only [hTdef, mem_ofPred_eq, hg v, hdep]
  have hvi : (Function.update Z₀ i ((Z₀ i).1, v) i).2 = v := by simp
  rw [hvi]
  exact hv

end KineticRiesz.Impl.LaneC.LemFieldderAux
