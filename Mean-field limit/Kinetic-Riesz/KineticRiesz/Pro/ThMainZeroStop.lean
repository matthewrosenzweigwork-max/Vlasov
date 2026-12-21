module

public import KineticRiesz.Pro.ClassSurvivalClose
public import KineticRiesz.Impl.LaneF.ExistsDyadicPartition

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass

variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
  {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

variable {β η lam A A' A'' R θ : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}


open KineticRiesz.Impl.LaneA

/- These four adaptations of ClassDiff, ClassSurvivalDerivative, ClassSurvivalEstimate
and ClassSurvivalClose treat the singleton grid. Since only the separation exponents
are used, the two numerical slots of PowersCond for the self term and growth rate
are zero. The force exponent and the orbit excess in all analytic estimates are
unchanged. -/
theorem rep_diff_ev_singleton (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hq0 : q = 0) (hN : ∀ N, nG N = N) (hp : PowersCond (d-q) q 0 0 β η lam A A' A'' R θ)
    (hg : IsGridFamily q β η lam nG m sd) (hb : BumpWith q hq c₀ h f₀)
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ T) (hTT : T ≤ Tst)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) :
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ →
    ∀ exc : Finset (Fin (nG N)), ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Config d (nG N),
      (∀ i, 0 < compDens f₀ Ψ i t (x i)) →
      (∀ i j, i ≠ j → (nG N:ℝ)^(-A) < gridDist q hq (x i).1 (x j).1) →
      ∀ i, ‖accR s hq N (sd N) exc (fun j => (x j).1) i -
        refAcc s hq f₀ ζ N (sd N) Ψ i t (x i).1‖ ≤ (nG N:ℝ)^(A*(s+1)+1) := by
  obtain ⟨K,δ,V,M,N₀,_,_,hK,hcomp⟩ := LemEstCloseEv.compFlow_KRM_ev hd hs hsd hb hTst
    (hT.trans hTT) hζ (d-q) (orbitExcess d q s) β η lam A A' A'' R θ nG sd
    (fun hpos => False.elim (hpos.ne' hq0)) (fun _ => hN)
  have hs' : s+1 < (d:ℝ) := by linarith
  have hsum := LemEstCloseEv.gridWeight_sum_ev (side := sd) (fun _ => ⟨m,hg⟩) (fun _ => hN)
  obtain ⟨hβ,-,-,hl,-,ha,ha',ha'',-⟩ := hp
  have hA := ha''.le.trans (ha'.trans ha.le)
  have hn := ThClassFbGrowth.tendsto_nG hg hβ hl
  filter_upwards [hsum, eventually_ge_atTop N₀, hn.eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_ge_atTop (max 1 (angleMass q) + |M * fieldConst d s V|))]
    with N hw hN hn₁ hn₂ Ψ hΨ exc t ht x hx hsep i
  have ht' : t ∈ Icc (0:ℝ) Tst := ⟨ht.1,ht.2.trans hTT⟩
  have hf (j) := hcomp N hN Ψ hΨ j t ht'
  exact rep_diff_point (by omega) hs hs' hb hΨ ht'
    (fun j z hz => ((hf j).1 z hz).2) (fun j => (hf j).2) hw exc x
    (fun j => (hK _ ((hf j).1 _ (hx j).ne').1).1) hsep hn₁ hA hn₂ i


#print axioms rep_diff_ev_singleton

theorem surv_deriv_eventually_singleton (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1) (hq0 : q = 0) (hN : ∀ N, nG N = N)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (hP : PowersCond (d - q) q 0 0 β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) (B₀ : ℝ) :
    let a := ((d-q : ℕ) : ℝ)/2 + orbitExcess d q s
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ →
      ∀ (spec exc : Finset (Fin (nG N))) (S : Finset ℕ),
      (∀ k ∈ S, (nG N:ℝ)^(-B₀) ≤ bst/2^k) →
      ContinuousOn (Function.uncurry (repCorrection s hq f₀ h χ H φ N (sd N) Ψ bst S)) (Icc 0 T ×ˢ univ) ∧
      SurvivalDerivative s hq f₀ h ζ N (sd N) Ψ spec exc T H A A' A'' (A*(s+1)+1)
        (correctionExp a s A B₀) (repCorrection s hq f₀ h χ H φ N (sd N) Ψ bst S)
        (residualMagnitude s hq f₀ h χ H φ N (sd N) Ψ bst ζ exc S) := by
  obtain ⟨H₀,b₀,hb₀,hdv⟩ := q_deriv_eventually
    d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG sd
      (fun hpos => False.elim (hpos.ne' hq0)) (fun _ => hN) f₀ c₀ h hb T
      ((ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst) Tst hTT hTst ζ hζ (hT.trans hTT.le) χ hχ hχ0 hχ1 B₀
  obtain ⟨_,_,_,_,_,_,_,_,hdat⟩ := survival_data
    d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG sd
      (fun hpos => False.elim (hpos.ne' hq0)) (fun _ => hN) f₀ c₀ h hb T
      ((ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst) Tst hTT hTst ζ hζ hT
  have hgap : 0 < Tst-T := sub_pos.mpr hTT
  have hA : 0 < A := by
    obtain ⟨_,_,_,_,_,h₁,h₂,h₃,_⟩ := hP
    exact (h₃.trans_le h₂).trans h₁
  intro a
  refine ⟨max H₀ 1,min b₀ (min (1/2) ((Tst-T)^2)), by positivity, ?_⟩
  intro H hH bst hbst hbb φ φfar hφ
  obtain ⟨hH',hH1⟩ := max_le_iff.mp hH
  obtain ⟨hbb',hbb''⟩ := le_min_iff.mp hbb
  obtain ⟨hb1,hb2⟩ := le_min_iff.mp hbb''
  have hwin : T + Real.sqrt bst ≤ Tst := by
    linarith [Real.sqrt_le_iff.mpr ⟨hgap.le,hb2⟩]
  have hn := KineticRiesz.Impl.LaneA.ThClassFbGrowth.tendsto_nG hG hP.1 hP.2.2.2.1
  have hd' : 1 ≤ d := by omega
  have hs' : s+1 < (d:ℝ) := by linarith
  filter_upwards [hdv H hH' bst hbst hbb' φ φfar hφ, hdat, hn.eventually (eventually_gt_atTop 1)]
    with N hN hN' hn'
  intro Ψ hΨ spec exc S hS
  refine ⟨continuous_repCorrection hd' hs0 hs' hb hζ hΨ (hN' Ψ hΨ) hχ.continuous hχ0
    (by linarith) hbst hφ hT hwin S,?_⟩
  intro t ht X hx hode hdiff
  let acc := accR s hq N (sd N) exc (fun i => (X t i).1)
  have he : correctionExp a s A B₀ - 2 = 3+B₀*(a+1)+(A*(s+1)+1) := by unfold correctionExp; ring
  obtain ⟨v,hv,hv'⟩ := (hN Ψ hΨ).2 S hS t ht X acc hode hx.2.1 (A*(s+1)+1)
    (by positivity) hdiff
  refine ⟨⟨v,hv,by rw [he]; exact hv'⟩,?_⟩
  have hscale (k : ℕ) : 0 < bst/2^k ∧ bst/2^k ≤ 1/2 ∧ T + Real.sqrt (bst/2^k) ≤ Tst := by
    have hk : bst/2^k ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
    exact ⟨by positivity,hk.trans hb1,(add_le_add le_rfl (Real.sqrt_le_sqrt hk)).trans hwin⟩
  have hcut (i) : χ (H * Real.log (nG N) * h (Ψ i t 0 (X t i))) = 1 := by
    have hh : 0 < H * Real.log (nG N) := mul_pos (by linarith) (Real.log_pos hn')
    exact hχ1 _ (by rw [mul_comm]; exact ((div_lt_iff₀ hh).mp (hx.1 i)).le)
  have hD := log_q_deriv hd' hs0 hs' hb hζ hΨ (hN Ψ hΨ).1 hχ.continuous hχ0 (by linarith)
    (hφ.1.of_le (by norm_num)) hφ.2.1 S (fun k => bst/2^k) (fun k _ => hscale k)
    (Ioo_subset_Icc_self ht) (Y := X) (a := acc) hode hx.2.1 hTT.le hcut
  exact ⟨_,hD.hasDerivAt (Icc_mem_nhds ht.1 ht.2),le_rfl⟩


#print axioms surv_deriv_eventually_singleton

theorem survival_of_estimate_singleton (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1) (hq0 : q = 0) (hN : ∀ N, nG N = N)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (hP : PowersCond (d - q) q 0 0 β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    {H₀ B ξ : ℝ} (hB : 0 ≤ B) (hpow : A*(s+1)+1+1 ≤ B-2) (hξ : 0 < ξ)
    (hrow : ∀ H : ℝ, H₀ ≤ H → 0 < H → ∀ K : ℝ, 0 < K →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ l : ℝ, ∀ᶠ N in atTop,
        (∃ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ) ∧
        ∀ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ →
        ∀ spec exc : Finset (Fin (nG N)), spec ⊆ exc →
        (∀ i, i ∉ exc → ∀ j, sd N i j = m N) →
        1 ≤ l*Real.log (nG N)/2 → l*Real.log (nG N) ≤ Real.log (nG N)^2 →
          SurvivorEstimate s hq f₀ h ζ N (sd N) Ψ spec exc T H A A' A'' B c C l K ξ) :
    ∃ Kx : Set (Pos d), ∃ δ : ℝ, IsCompact Kx ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
        SurvivalBound s hq lam A A' A'' Kx δ T Tst f₀ ζ nG m sd l γ := by
  obtain ⟨Kx,δ,Rb,M,hKx,hδ,hR,hM,hdata⟩ := survival_data
      d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG sd
      (fun hpos => False.elim (hpos.ne' hq0)) (fun _ => hN) f₀ c₀ h hb T
      ((ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst) Tst hTT hTst ζ hζ hT
  obtain ⟨ξf,hξf,ha,hfam⟩ := famRate hp hP
  obtain ⟨Csp,hsp⟩ := hG.2
  let Cp := 1+2*|Csp|
  have hCp : 0 ≤ Cp := by unfold Cp; positivity
  have hg := tendsto_grid hG hP.1 hP.2.2.2.1
  have hgap := rep_diff_ev_singleton hd hs0 hs hq0 hN hP hG hb hTst hT hTT.le hζ
  refine ⟨Kx,δ,hKx,hδ,?_⟩
  intro ρ hρ
  let l := min ρ (min ξ ξf) / 4
  have hl : 0 < l := by unfold l; positivity
  have hl' : 3*l < min ρ (min ξ ξf) := by unfold l at *; linarith
  obtain ⟨hlρ,hlf⟩ := lt_min_iff.mp hl'
  obtain ⟨H,K,hHH,hH,hK,hbud⟩ := survival_budget (H₀ := H₀) hT hl
    (lt_min_iff.mp hlf).1 (lt_min_iff.mp hlf).2 hB _ ha
  obtain ⟨c,C,hc,hC,hest⟩ := hrow H hHH hH K hK
  let D := max C (c₀ * (volume (Metric.closedBall (0 : Phase d) Rb)).toReal)
  have hD : 0 < D := lt_max_of_lt_left hC
  obtain ⟨γ,hγ,hγξ,hγf,hHr,hKr,hev⟩ := hbud c D hc
  let C' := T * (D+D+D+c*D) + (T+2)*(2*D) +
    (Fintype.card (Fin 3) : ℝ) * (Cp * sbConst d q M Rb Rb * (1 + (T*(2*Rb) + 1) * 2 ^ (d-q)))
  refine ⟨l,γ,hl,hlρ,hγ,Csp, ENNReal.ofReal C',ENNReal.ofReal_ne_top,?_⟩

  filter_upwards [hdata,hsp,hgap,hg.eventually hev,hest l] with N hdata' hsp' hgap' hev' hest'
  obtain ⟨hn,hHn,hlg,hlg',hrad,hr⟩ := hev'
  obtain ⟨_,_,spec,exc,hse,hcard,hcard',hcube,hsp'',hex⟩ := hsp'
  obtain ⟨Ψ,hΨ⟩ := hest'.1
  obtain ⟨Q,W,hQ,hder,hlaw⟩ := hest'.2 Ψ hΨ spec exc hse hcube hlg hlg'
  obtain ⟨Y,S,acc,hS,hSm,hY,hprob,hmap⟩ := survival_row_law (by omega) hs0
    (by linarith) hζ hb hΨ Q W hn hT hTT.le hc hD.le hγ.le hγξ hr
    hl.le hB hH hHn hlg hHr hKr (le_max_right _ _) hR hM hCp
    spec exc hse hcube hsp'' hex (fun j => (ha j).le) hrad
    (famCard hcard hcard') (hfam l γ hγf) hδ (hdata' Ψ hΨ) hQ hpow
    (hgap' Ψ hΨ exc) hder (fun t ht => (hlaw t ht).mono (le_max_left _ _) (by positivity))
  refine ⟨Ψ,Y,S,acc,hΨ,hS,hSm,hY,hprob.trans ?_,hmap⟩
  change ENNReal.ofReal (C' * (nG N:ℝ)^(-γ)) ≤ _
  have hn' : 0 < (nG N:ℝ) := by linarith
  rw [mul_comm, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_pos hn', ENNReal.ofReal_natCast]


#print axioms survival_of_estimate_singleton

theorem survival_of_uniform_error_singleton (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1) (hq0 : q = 0) (hN : ∀ N, nG N = N)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (hP : PowersCond (d - q) q 0 0 β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) {B₀ : ℝ}
    (hB₀ : 0 < B₀) (hB₀a : B₀*(((d-q:ℕ):ℝ)/2 + orbitExcess d q s - 1/2) < 1)
    (herr : UniformComparisonError s hq f₀ h ζ nG m sd T Tst A A' A'' B₀ χ) :
    ∃ Kx : Set (Pos d), ∃ δ : ℝ, IsCompact Kx ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
        SurvivalBound s hq lam A A' A'' Kx δ T Tst f₀ ζ nG m sd l γ := by
  obtain ⟨ξ₀,H₁,b₁,hξ₀,hb₁,h₁⟩ := herr
  obtain ⟨H₂,b₂,hb₂,h₂⟩ := tc8 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG sd
      (fun hpos => False.elim (hpos.ne' hq0)) (fun _ => hN) f₀ c₀ h hb T
      ((ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst) Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨H₃,b₃,hb₃,h₃⟩ := surv_deriv_eventually_singleton hd hs0 hs hq0 hN hp horb hextra hP hG
    hb hT hTT hTst hζ χ hχ hχ0 hχ1 B₀
  let a := ((d-q:ℕ):ℝ)/2 + orbitExcess d q s
  let ξ := min ξ₀ ((1/(2*a))*((1/4 - orbitExcess d q s)/2))
  let B := correctionExp a s A B₀
  have ha : 0 < a := by
    have hp' : (2:ℝ) ≤ (d-q:ℕ) := by exact_mod_cast hp
    unfold a orbitExcess
    linarith [le_max_right (s+1-((d:ℝ)+q)/2) (0:ℝ)]
  have hA : 0 < A := by
    obtain ⟨_,_,_,_,_,h₄,h₅,h₆,_⟩ := hP
    exact (h₆.trans_le h₅).trans h₄
  have hB : 0 ≤ B := by unfold B correctionExp; positivity
  have hpow : A*(s+1)+1+1 ≤ B-2 := by
    unfold B correctionExp
    linarith [mul_pos hB₀ (show 0 < a+1 by positivity)]
  have hξ : 0 < ξ := lt_min hξ₀
    (mul_pos (by positivity) (half_pos (sub_pos.mpr horb)))
  let bst := min b₁ (min b₂ b₃)
  have hbst : 0 < bst := by unfold bst; positivity
  obtain ⟨φ,φfar,hφ⟩ := exists_dyadicPartition bst hbst

  refine survival_of_estimate_singleton hd hs0 hs hq0 hN hp horb hextra hP hG hb hT hTT hTst hζ
    (H₀ := max H₁ (max H₂ H₃)) hB hpow hξ ?_
  intro H hH' hH K hK
  obtain ⟨hH₁,hH'⟩ := max_le_iff.mp hH'
  obtain ⟨hH₂,hH₃⟩ := max_le_iff.mp hH'
  have hb₂' : bst ≤ b₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hb₃' : bst ≤ b₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₀,hr₀,h₈⟩ := h₂ H hH₂ bst hbst hb₂' φ φfar hφ B₀ K hB₀ hB₀a hK
  obtain ⟨D,L,ε,hD,hε,herr⟩ := h₁ H hH₁ hH bst hbst (min_le_left _ _) φ φfar hφ r₀ hr₀
  obtain ⟨c,C,hc,hC,hev⟩ := h₈ D L ε ξ hD hε (min_le_right _ _)
  have hdv := h₃ H hH₃ bst hbst hb₃' φ φfar hφ
  have hn := KineticRiesz.Impl.LaneA.ThClassFbGrowth.tendsto_nG hG hP.1 hP.2.2.2.1
  refine ⟨c,C,hc,hC,fun l => ?_⟩
  filter_upwards [hev,hdv,herr,hn.eventually (eventually_ge_atTop 1)] with N h8 hder herr' hn'
  refine ⟨h8.1,?_⟩
  intro Ψ hΨ spec exc hse hcub hlg hlg'
  obtain ⟨S,hS,he⟩ := herr' Ψ hΨ spec exc hse hcub
  obtain ⟨hQ,hQ'⟩ := hder Ψ hΨ spec exc S (fun k hk => (hS k hk).1)
  refine ⟨_,_,hQ,hQ',?_⟩
  intro t ht
  exact h8.2 Ψ hΨ t ht S hS _ _ ((he t ht).relax (min_le_left _ _) hD.le hn') _ hlg hlg'


#print axioms survival_of_uniform_error_singleton

end KineticRiesz.Pro.Class
