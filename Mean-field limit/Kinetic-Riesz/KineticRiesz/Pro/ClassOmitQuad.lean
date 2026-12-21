module
public import KineticRiesz.Pro.ClassAcceleration
public import KineticRiesz.Pro.ClassQExpand
public import KineticRiesz.Pro.ClassSurvivalLaw
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}

open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA
variable {φ φf χ : ℝ → ℝ} {bst t H : ℝ}
variable {β η lam A A' A'' R θ : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

theorem omit_quad_ev (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hp : 2 ≤ d-q)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      IsGridFamily q β η lam nG m sd)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) (L : ℝ) :
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ →
    ∀ spec exc : Finset (Fin (nG N)), (∀ i, i ∉ exc → ∀ j, sd N i j = m N) →
    ∀ H : ℝ, ∀ t ∈ Icc (0:ℝ) T,
    ∀ x ∈ comparisonRegion hq f₀ h Ψ spec exc H A A' A'' t,
    let Dv := fun i => accR s hq N (sd N) exc (fun j => (x j).1) i -
      refAcc s hq f₀ ζ N (sd N) Ψ i t (x i).1
    let b := fun i => bias s f₀ N (sd N) Ψ t i (x i).1
    let K := fun i j => centeredKernel f₀ N (sd N) Ψ (angAvgForce s q hq) j t (x i) (x j)
    ∀ i, ‖quadErr Dv b K i‖ ≤ (nG N:ℝ)^(-L) := by
  obtain ⟨K,δ,V,M,N₀,hK,hδ,hkr,hB⟩ := LemEstCloseEv.compFlow_KRM_ev hd hs0 hs hb hTst
    (hT.trans hTT.le) hζ (d-q) (orbitExcess d q s) β η lam A A' A'' R θ nG sd
    (fun h => ⟨(hgrid h).1,m,(hgrid h).2⟩) hgrid0
  have hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop := by
    rcases Nat.eq_zero_or_pos q with h|h
    · rw [show nG = id from funext (hgrid0 h)]
      exact tendsto_natCast_atTop_atTop
    · obtain ⟨hp,hg⟩ := hgrid h
      exact ThClassFbGrowth.tendsto_nG hg hp.1 hp.2.2.2.1
  have hsum := LemEstCloseEv.gridWeight_sum_ev (side := sd)
    (fun h => ⟨m,(hgrid h).2⟩) hgrid0
  have he : ∀ᶠ N in atTop, ∀ x ∈ K, ∀ x' ∈ K, (∀ l, δ ≤ planeRadius q hq l x) →
      (∀ l, δ ≤ planeRadius q hq l x') → (nG N : ℝ) ^ (-A) < gridDist q hq x x' →
      ∀ j, (∀ l, sd N j l = m N) →
      ‖(Fintype.card (GridIdx (sd N j)) : ℝ)⁻¹ • ∑ α : GridIdx (sd N j),
        rieszForce s (x - planeRotation q hq (gridAngle α) x') - angAvgForce s q hq x x'‖ ≤
        (nG N : ℝ) ^ (-L) := by
    rcases Nat.eq_zero_or_pos q with h|h
    · subst q
      refine Eventually.of_forall fun N x _ y _ _ _ _ j _ => ?_
      have hm : Fintype.card (GridIdx (sd N j)) = 1 := by simp [GridIdx,Fintype.card_pi]
      have hr (α : Fin 0 → ℝ) : planeRotation 0 hq α y = y := by
        rw [Subsingleton.elim α 0,ThClassWithinGrid.rot_zero]
      have ht : volume.real (Set.pi univ (fun _ : Fin 0 => Icc (0:ℝ) (2*Real.pi))) = 1 := by
        simpa only [pow_zero] using ThClassCube.volume_real_tbox 0
      simp only [angAvgForce,hr,setIntegral_const,ht,pow_zero,inv_one,one_smul,
        Finset.sum_const,Finset.card_univ,hm,Nat.cast_one,one_smul,sub_self,norm_zero]
      positivity
    · obtain ⟨⟨hβ,_,_,hl,_,_,_,_,_,_,_,_,_,_,_,hA,_⟩,hG⟩ := hgrid h
      exact cube_error hq hs0 hs hp h hβ hl hA hG hK hδ L
  filter_upwards [he,
    hn.eventually (eventually_gt_atTop 0), hsum,eventually_ge_atTop N₀] with N hN hn' hw hN₀
  have hn0 : 0 < nG N := by exact_mod_cast (show 0 < (nG N : ℝ) from hn')
  intro Ψ hΨ spec exc hcube H t ht x hx Dv b J i
  have ht' : t ∈ Icc (0:ℝ) Tst := ⟨ht.1,ht.2.trans hTT.le⟩
  obtain ⟨_,_,hreg⟩ := hΨ.regular
  have hf j := hB N hN₀ Ψ hΨ j t ht'
  have hxK j := ((hf j).1 (x j) (hx.2.1 j).ne').1
  have hm (j y) : |compDens f₀ Ψ j t y| ≤ M := by
    rw [abs_of_nonneg (show 0 ≤ compDens f₀ Ψ j t y from LaneA.bumpWith_nonneg hb _)]
    exact (hf j).2 _
  have hi j := LemEstInv.compDens_rot_invariant (by omega : 1 ≤ d) hs0
    (by linarith : s + 1 < d) hb hζ hΨ j t ht'
  have havg (j) := angular_mean (d := d) (by omega) hq hs0 (by linarith)
    (hreg j t ht').1.continuous.measurable (hi j) (hm j) (V := V)
    (fun y hy => ((hf j).1 y hy).2) (x i).1
  unfold quadErr Dv b J bias refAcc centeredKernel compField
  simp_rw [havg,(hkr _ (hxK i)).1,one_smul,sub_neg_eq_add]
  let Jr := fun j : Fin (nG N) =>
    if i ∉ exc ∧ j ∉ exc then
      (Fintype.card (GridIdx (sd N j)) : ℝ)⁻¹ • ∑ α : GridIdx (sd N j),
        rieszForce s ((x i).1 - planeRotation q hq (gridAngle α) (x j).1)
    else angAvgForce s q hq (x i).1 (x j).1
  refine difference_bound hn0 i _ _ (gridWeight N (sd N)) Jr
    (fun j => angAvgForce s q hq (x i).1 (x j).1)
    (fun j => ∫ y, rieszForce s ((x i).1 - y.1) ∂densMeas (compDens f₀ Ψ j t))
    (ThClassFb.gridWeight_nonneg _ _) hw rfl (by positivity) ?_
  intro j hij
  unfold Jr
  split
  · rename_i h
    exact hN _ (hxK i) _ (hxK j) (hkr _ (hxK i)).2 (hkr _ (hxK j)).2
      (hx.2.2.1 i j hij) j (hcube j h.2)
  · rw [sub_self,norm_zero]; positivity

#print axioms omit_quad_ev
end KineticRiesz.Pro.Class
