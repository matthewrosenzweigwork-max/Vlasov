module

public import KineticRiesz.Impl.LaneN.Packet.Section0b
public import KineticRiesz.Impl.LaneP.ConvDeriv
public import KineticRiesz.Impl.LaneD.FieldConv
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.spatialDensity
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.L2Space

/-! # lem:packet S-B5b `field_component_identity` (lane N; H Amendment 8, item (2))
Statement and plan: Workers/N/notes/S-B5b_field_component_identity_statement.txt.
The (c; c_1..c_j) component of `D^j E`, `E = rieszFieldSmooth s f = -(g_s * grad rho)`, equals
`-d_{i_1}..d_{i_k}(g_s * d^beta rho)` where the j+1 directions (c, c_1..c_j) are split as beta ++ i (`hsplit`).
No hypothesis beyond the smoothness and decay of `f` (`hf`, `hdec`) and the range `hs` of the staged field. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneN.Packet.FieldComponentIdentity

open MeasureTheory KineticRiesz.Impl.LaneD.SpatialDecay
open KineticRiesz.Impl.LaneD.FieldConv
open KineticRiesz.Impl.LaneD.FieldConv renaming conv → cnv
open KineticRiesz.LaneA (nearOne)

/-! ## Decay of derivatives -/

theorem fci_decay_clm {d : ℕ} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {N : ℝ} {G : Pos d → F} (L : F →L[ℝ] F')
    (hG : DecayAll N G) : DecayAll N (fun x => L (G x)) := by
  refine ⟨L.contDiff.comp hG.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hG.2 k
  refine ⟨‖L‖ * C, fun x => ?_⟩
  have h1 : iteratedFDeriv ℝ k (fun x => L (G x)) x
      = L.compContinuousMultilinearMap (iteratedFDeriv ℝ k G x) :=
    ContinuousLinearMap.iteratedFDeriv_comp_left L hG.1.contDiffAt
      (by exact_mod_cast le_top)
  rw [h1]
  calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ k G x)‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ k G x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ‖L‖ * (C * (1 + ‖x‖) ^ (-N)) := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
    _ = ‖L‖ * C * (1 + ‖x‖) ^ (-N) := by ring

theorem fci_decay_pd {d : ℕ} {N : ℝ} {G : Pos d → ℝ} (hG : DecayAll N G) (a : Fin d) :
    DecayAll N (pd a G) :=
  fci_decay_clm (ContinuousLinearMap.apply ℝ ℝ (eV a)) hG.fderiv

theorem fci_decay_pdList {d : ℕ} {N : ℝ} {G : Pos d → ℝ} (hG : DecayAll N G) :
    ∀ L : List (Fin d), DecayAll N (pdList L G)
  | [] => hG
  | a :: L => fci_decay_pd (fci_decay_pdList hG L) a

/-! ## Smoothness and symmetry of partial derivatives -/

theorem fci_contDiff_pd {d : ℕ} {G : Pos d → ℝ}
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (a : Fin d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pd a G) := by
  show ContDiff ℝ _ (fun x => fderiv ℝ G x (eV a))
  exact (hG.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

theorem fci_contDiff_pdList {d : ℕ} {G : Pos d → ℝ}
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) :
    ∀ L : List (Fin d), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pdList L G)
  | [] => hG
  | a :: L => fci_contDiff_pd (fci_contDiff_pdList hG L) a

theorem fci_pd_comm {d : ℕ} {G : Pos d → ℝ}
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (a b : Fin d) :
    pd a (pd b G) = pd b (pd a G) := by
  funext x
  have hsymm : IsSymmSndFDerivAt ℝ G x := hG.contDiffAt.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ G) x :=
    ((hG.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
  have key : ∀ a b : Fin d, pd a (pd b G) x = fderiv ℝ (fderiv ℝ G) x (eV a) (eV b) := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ G y (eV b)) x (eV a) = _
    rw [fderiv_clm_apply hD (differentiableAt_const (eV b))]
    simp
  rw [key a b, key b a]
  exact hsymm (eV a) (eV b)

theorem fci_pdList_perm {d : ℕ} {G : Pos d → ℝ}
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) {L L' : List (Fin d)} (h : L.Perm L') :
    pdList L G = pdList L' G := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (pd x) ih
  | swap x y l => exact fci_pd_comm (fci_contDiff_pdList hG l) y x
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem fci_pdList_append {d : ℕ} (G : Pos d → ℝ) :
    ∀ L1 L2 : List (Fin d), pdList L1 (pdList L2 G) = pdList (L1 ++ L2) G
  | [], _ => rfl
  | a :: L1, L2 => congrArg (pd a) (fci_pdList_append G L1 L2)

/-! ## Convolution with the kernel -/

theorem fci_clm_conv {d : ℕ} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {g : Pos d → ℝ}
    {M : Pos d → F} (L : F →L[ℝ] F') (x : Pos d)
    (hint : Integrable (fun y => g y • M (x - y))) :
    L (cnv g M x) = cnv g (fun z => L (M z)) x := by
  unfold KineticRiesz.Impl.LaneD.FieldConv.conv
  rw [← ContinuousLinearMap.integral_comp_comm L hint]
  simp only [map_smul]

theorem fci_pd_conv {d : ℕ} {g : Pos d → ℝ} {κ C₀ N : ℝ} (hd : 1 ≤ d) (hgm : Measurable g)
    (hκ : κ + 1 < d) (hC₀ : 0 ≤ C₀)
    (hg : ∀ y, |g y| ≤ C₀ * (nearOne κ y + (1 + ‖y‖))) (hN : (d : ℝ) + 1 < N)
    {G : Pos d → ℝ} (hG : DecayAll N G) (a : Fin d) :
    pd a (cnv g G) = cnv g (pd a G) := by
  funext x
  have hfd := congrFun (fderiv_conv hd hgm hκ hC₀ hg hN hG) x
  obtain ⟨C₁, hC₁⟩ := hG.fderiv.bound
  have hint : Integrable (fun y => g y • fderiv ℝ G (x - y)) :=
    integrable_conv_integrand hd hgm hκ hC₀ hg hN hG.fderiv.continuous hC₁ x
  have h := fci_clm_conv (ContinuousLinearMap.apply ℝ ℝ (eV a)) (M := fderiv ℝ G) x hint
  show fderiv ℝ (cnv g G) x (eV a) = cnv g (pd a G) x
  rw [hfd]
  exact h

theorem fci_pdList_conv {d : ℕ} {g : Pos d → ℝ} {κ C₀ N : ℝ} (hd : 1 ≤ d) (hgm : Measurable g)
    (hκ : κ + 1 < d) (hC₀ : 0 ≤ C₀)
    (hg : ∀ y, |g y| ≤ C₀ * (nearOne κ y + (1 + ‖y‖))) (hN : (d : ℝ) + 1 < N)
    {G : Pos d → ℝ} (hG : DecayAll N G) :
    ∀ L : List (Fin d), pdList L (cnv g G) = cnv g (pdList L G)
  | [] => rfl
  | a :: L => by
      show pd a (pdList L (cnv g G)) = cnv g (pd a (pdList L G))
      rw [fci_pdList_conv hd hgm hκ hC₀ hg hN hG L]
      exact fci_pd_conv hd hgm hκ hC₀ hg hN (fci_decay_pdList hG L) a

/-! ## Inner products with a fixed vector -/

theorem fci_inner_iteratedFDeriv {d : ℕ} {E' : Pos d → Pos d} (v : Pos d)
    (hE : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) E') (j : ℕ) (x : Pos d) (w : Fin j → Pos d) :
    iteratedFDeriv ℝ j (fun y => inner ℝ v (E' y)) x w = inner ℝ v (iteratedFDeriv ℝ j E' x w) := by
  have h := ContinuousLinearMap.iteratedFDeriv_comp_left (innerSL ℝ v)
    (hE.contDiffAt (x := x)) (i := j) (by exact_mod_cast le_top)
  have h2 : (fun y => inner ℝ v (E' y)) = innerSL ℝ v ∘ E' := by
    funext y
    rw [Function.comp_apply, innerSL_apply_apply]
  rw [h2, h]
  show innerSL ℝ v (iteratedFDeriv ℝ j E' x w) = _
  rw [innerSL_apply_apply]

/-! ## The main identity -/

theorem field_component_identity {d : ℕ} {s : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f : Phase d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z : Phase d, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C)
    (j : ℕ) (x : Pos d) (c : Fin d) (cs : Fin j → Fin d) {m k : ℕ}
    (β : Fin m → Fin d) (i : Fin k → Fin d)
    (hsplit : (List.ofFn β ++ List.ofFn i).Perm (c :: List.ofFn cs)) :
    inner ℝ (eV c) (iteratedFDeriv ℝ j (rieszFieldSmooth s f) x (fun p => eV (cs p))) =
      -(pdList (List.ofFn i)
          (fun y : Pos d => ∫ t, rieszPotential s t * pdList (List.ofFn β) (spatialDensity f) (y - t))
          x) := by
  obtain ⟨κ, C₀, hκ, hC₀, hg⟩ := abs_rieszPotential_le_kernel hs
  have hd : 1 ≤ d := by
    rcases hs with ⟨h1, h2⟩ | ⟨_, h2⟩
    · have h3 : (0 : ℝ) < (d : ℝ) := by linarith
      have h4 : 0 < d := by exact_mod_cast h3
      omega
    · omega
  have hgm : Measurable (rieszPotential (d := d) s) := measurable_rieszPotential s
  have hN : (d : ℝ) + 1 < ((d + 2 : ℕ) : ℝ) := by push_cast; linarith
  -- decay and smoothness of the density and its gradient
  have hU := decayAll_spatialDensity (ι := Unit) (φ := fun _ => f) (fun _ => hf)
    (fun k L => by
      obtain ⟨C, hC⟩ := hdec k L
      exact ⟨C, fun _ z => hC z⟩) (d + 2)
  have hV := decayAll_gradient_spatialDensity (ι := Unit) (φ := fun _ => f) (fun _ => hf)
    (fun k L => by
      obtain ⟨C, hC⟩ := hdec k L
      exact ⟨C, fun _ z => hC z⟩) (d + 2)
  have hρ : DecayAll ((d + 2 : ℕ) : ℝ) (spatialDensity f) := hU.single ()
  have hGrad : DecayAll ((d + 2 : ℕ) : ℝ) (gradient (spatialDensity f)) := hV.single ()
  have hρs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity f) := hρ.1
  -- the field is smooth
  have hEq : rieszFieldSmooth s f = fun y => -(cnv (rieszPotential s) (gradient (spatialDensity f)) y) :=
    funext (rieszFieldSmooth_eq_neg_conv s f)
  have hE : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rieszFieldSmooth s f) := by
    rw [hEq]
    exact (contDiff_conv hd hgm hκ hC₀ hg hN hGrad).neg
  -- the component of the field is minus a convolution with the derivative of the density
  obtain ⟨C1, hC1⟩ := hGrad.bound
  have hinner : ∀ y, inner ℝ (eV c) (rieszFieldSmooth s f y)
      = -(cnv (rieszPotential s) (pd c (spatialDensity f)) y) := by
    intro y
    have hint : Integrable (fun t => rieszPotential s t • gradient (spatialDensity f) (y - t)) :=
      integrable_conv_integrand hd hgm hκ hC₀ hg hN hGrad.continuous hC1 y
    have h1 := fci_clm_conv (innerSL ℝ (eV c)) (M := gradient (spatialDensity f)) y hint
    have hgrad : (fun z => innerSL ℝ (eV c) (gradient (spatialDensity f) z))
        = pd c (spatialDensity f) := by
      funext z
      rw [innerSL_apply_apply, real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [hgrad] at h1
    rw [rieszFieldSmooth_eq_neg_conv, inner_neg_right, ← innerSL_apply_apply, h1]
  -- the left-hand side: derivative of the scalar component
  have hGc : DecayAll ((d + 2 : ℕ) : ℝ) (pd c (spatialDensity f)) := fci_decay_pd hρ c
  have hGj : ContDiff ℝ j (pd c (spatialDensity f)) :=
    (fci_contDiff_pd hρs c).of_le (by exact_mod_cast le_top)
  have hcontM : Continuous (iteratedFDeriv ℝ j (pd c (spatialDensity f))) :=
    hGc.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C2, hC2⟩ := hGc.2 j
  have hintM := integrable_conv_integrand hd hgm hκ hC₀ hg hN hcontM hC2 x
  have hLHS : inner ℝ (eV c) (iteratedFDeriv ℝ j (rieszFieldSmooth s f) x (fun p => eV (cs p)))
      = -(cnv (rieszPotential s) (pdList (List.ofFn cs) (pd c (spatialDensity f))) x) := by
    rw [← fci_inner_iteratedFDeriv (eV c) hE j x (fun p => eV (cs p))]
    have hfun : (fun y => inner ℝ (eV c) (rieszFieldSmooth s f y))
        = -(cnv (rieszPotential s) (pd c (spatialDensity f))) := funext hinner
    rw [hfun, iteratedFDeriv_neg_apply, iteratedFDeriv_conv hd hgm hκ hC₀ hg hN j hGc,
      neg_apply]
    congr 1
    have h2 := fci_clm_conv
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Pos d) ℝ (fun p => eV (cs p)))
      (M := iteratedFDeriv ℝ j (pd c (spatialDensity f))) x hintM
    have h3 : (cnv (rieszPotential s) (iteratedFDeriv ℝ j (pd c (spatialDensity f))) x)
        (fun p => eV (cs p))
        = cnv (rieszPotential s)
            (fun z => iteratedFDeriv ℝ j (pd c (spatialDensity f)) z (fun p => eV (cs p))) x := h2
    have hpd : (fun z => iteratedFDeriv ℝ j (pd c (spatialDensity f)) z (fun p => eV (cs p)))
        = pdList (List.ofFn cs) (pd c (spatialDensity f)) :=
      funext fun z =>
        (KineticRiesz.Impl.LaneP.ConvDeriv.pdList_ofFn_eq j cs _ hGj z).symm
    rw [h3, hpd]
  -- the right-hand side: move the derivatives onto the density
  have hRHS : pdList (List.ofFn i)
      (fun y : Pos d => ∫ t, rieszPotential s t * pdList (List.ofFn β) (spatialDensity f) (y - t)) x
      = cnv (rieszPotential s) (pdList (List.ofFn i ++ List.ofFn β) (spatialDensity f)) x := by
    have hH : (fun y : Pos d => ∫ t, rieszPotential s t * pdList (List.ofFn β) (spatialDensity f) (y - t))
        = cnv (rieszPotential s) (pdList (List.ofFn β) (spatialDensity f)) := by
      funext y
      show _ = ∫ t, rieszPotential s t • pdList (List.ofFn β) (spatialDensity f) (y - t)
      simp only [smul_eq_mul]
    rw [hH, fci_pdList_conv hd hgm hκ hC₀ hg hN (fci_decay_pdList hρ (List.ofFn β)) (List.ofFn i),
      fci_pdList_append]
  rw [hLHS, hRHS]
  congr 1
  have hperm : (List.ofFn cs ++ [c]).Perm (List.ofFn i ++ List.ofFn β) :=
    (List.perm_append_singleton c (List.ofFn cs)).trans (hsplit.symm.trans List.perm_append_comm)
  rw [show pdList (List.ofFn cs) (pd c (spatialDensity f))
      = pdList (List.ofFn cs ++ [c]) (spatialDensity f) from
      fci_pdList_append (spatialDensity f) (List.ofFn cs) [c],
    fci_pdList_perm hρs hperm]

end KineticRiesz.Impl.LaneN.Packet.FieldComponentIdentity

end
