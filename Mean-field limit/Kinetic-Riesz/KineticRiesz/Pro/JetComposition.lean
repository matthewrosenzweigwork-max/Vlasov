module
public import KineticRiesz.Pro.JetRegular
public import KineticRiesz.Impl.LaneD.LocalLimitSmooth

/-! Chain rule in the time classes, without growth requirements. -/
set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH.Packet
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ContDiff
variable {d : ℕ}

open KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq
open KineticRiesz.Impl.LaneD.LocalLimit KineticRiesz.Impl.LaneD.JointCont
variable {s κ T U : ℝ} {g : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d}

theorem td_composition {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y] (n : ℕ) :
    ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      {F : ℝ → Y → Z} {G : ℝ → X → Y}, TD 0 T ∅ n F → TD 0 T ∅ n G →
        TD 0 T ∅ n (fun t x => F t (G t x)) := by
  induction n with
  | zero =>
    intro Z _ _ _ F G hF hG
    exact ⟨JC.comp (g := F) (f := G) hF.1 hG.1, fun m hm => absurd hm (notMem_empty m)⟩
  | succ n ih =>
    intro Z _ _ _ F G hF hG
    have hF₀ := hF.of_succ
    have hG₀ := hG.of_succ
    obtain ⟨hJF,-,A,hA,hTA⟩ := hF
    obtain ⟨hJG,-,B,hB,hTB⟩ := hG
    refine ⟨JC.comp (g := F) (f := G) hJF hJG, fun m hm => absurd hm (notMem_empty m),
      fun t x => A t (G t x) + fderiv ℝ (F t) (G t x) (B t x), ?_, ?_⟩
    · intro t ht x
      have hD := hasFDerivWithinAt_of_Dt hA hTA.isJC.continuous
        (fun t => (hJF.1 t).differentiable (by simp)) ht (G t x)
      have hγ : HasDerivWithinAt (fun u => (u, G u x)) (1, B t x) (Icc 0 T) t :=
        (hasDerivWithinAt_id t _).prodMk (hB t ht x)
      have h := hD.comp_hasDerivWithinAt t hγ
        (fun u hu => (show (u,G u x) ∈ Icc 0 T ×ˢ (univ : Set Y) from ⟨hu,mem_univ _⟩))
      simpa only [add_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
        one_smul,Function.comp_def] using h
    · exact TD.add (ih hTA hG₀)
        (TD.bilinear (ContinuousLinearMap.id ℝ (Y →L[ℝ] Z))
          (fun m hm => absurd hm (notMem_empty m)) (ih hF₀.fderiv hG₀) hTB)

#print axioms td_composition
end KineticRiesz.Impl.LaneH.Packet
