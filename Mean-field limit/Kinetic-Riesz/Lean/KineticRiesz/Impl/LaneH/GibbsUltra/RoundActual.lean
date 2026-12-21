module

public import KineticRiesz.Ext.KRRec.Near
public import KineticRiesz.Ext.KRLaw.Spread
public import KineticRiesz.Impl.LaneH.GibbsUltra.RoundAxial

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory ProbabilityTheory Set Filter Metric Topology
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Pro.Round KineticRiesz.Pro.Round.Recovery
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb
open KineticRiesz.Impl.LaneG.Round KineticRiesz.Impl.LaneC.FailIII
open scoped ENNReal

variable {d n j : ℕ}

def branchIso (d : ℕ) (o : Bool) : Pos d ≃ₗᵢ[ℝ] Pos d :=
  if o then srcS d else LinearIsometryEquiv.refl ℝ (Pos d)

theorem actual_core_pair_axial (hd : 2 ≤ d) {δ : FailData d} {q : Param d} (hq : q ∈ core δ j)
    {h B pmin : ℝ} (hh : 0 < h) (hp : 0 < pmin) (hB : B ≤ 3*pmin*h/16)
    (hpmin : ∀ t, δ.π t ≠ 0 → pmin ≤ t)
    (hcap : ∀ x : Pos d, δ.g x ≠ 0 → 1/2 ≤ x (lastIndex (by omega : 0 < d)))
    (o : Bool) {X₀ X₁ : Pos d}
    (h0 : ‖X₀ - broken h q 0 (side o*h)‖ ≤ B)
    (h1 : ‖X₁ - broken h q 1 (side o*h)‖ ≤ B) :
    3*pmin*h/8 ≤ |branchIso d o X₀ (lastIndex (by omega : 0 < d)) -
      branchIso d o X₁ (lastIndex (by omega : 0 < d))| := by
  let J := branchIso d o
  let τ := side o*h - h*q.2.2
  let w := if o then q.2.1.2.2.1 else q.2.1.2.1
  have hpq : q.2.1 ∈ pairCut δ j := hq.2.1
  have hpos : 0 < 1/((j:ℝ)+2) := by positivity
  have hPn : δ.π q.2.1.1 ≠ 0 := (hpos.trans_le hpq.2.1).ne'
  have hGn : δ.g q.2.1.2.1 ≠ 0 := (hpos.trans_le hpq.2.2.2.1).ne'
  have hGp : δ.g (srcS d q.2.1.2.2.1) ≠ 0 := (hpos.trans_le hpq.2.2.2.2.2.1).ne'
  have hw : 1/2 ≤ J w (lastIndex (by omega : 0 < d)) := by
    cases o
    · exact hcap _ hGn
    · exact hcap _ hGp
  have hq' := shift_of_core hq
  have hτ : 3*h/4 ≤ |τ| := by
    have ht := abs_sub_abs_le_abs_sub (side o*h) (h*q.2.2)
    rw [side_abs hh,abs_mul,abs_of_pos hh] at ht
    change 3*h/4 ≤ |side o*h - h*q.2.2|
    linarith [mul_le_mul_of_nonneg_left hq' hh.le]
  have h0' : ‖J X₀ - (J q.1.1 + τ • (J q.1.2 + q.2.1.1 • J w))‖ ≤ B := by
    have he : J (broken h q 0 (side o*h)) =
        J q.1.1 + τ • (J q.1.2 + q.2.1.1 • J w) := by
      rw [broken_eq hh q o 0 hq',velocity]
      simp only [ite_true,one_smul,map_add,map_smul]
      rfl
    rw [← he,← map_sub,J.norm_map]
    exact h0
  have h1' : ‖J X₁ - (J q.1.1 + τ • (J q.1.2 - q.2.1.1 • J w))‖ ≤ B := by
    have he : J (broken h q 1 (side o*h)) =
        J q.1.1 + τ • (J q.1.2 - q.2.1.1 • J w) := by
      rw [broken_eq hh q o 1 hq',velocity]
      simp only [show (1 : Fin 2) ≠ 0 by decide,ite_false,neg_smul,one_smul,map_add,map_smul,map_neg,
        sub_eq_add_neg]
      rfl
    rw [← he,← map_sub,J.norm_map]
    exact h1
  exact retained_axial_separation (by omega) hh hp (hpmin _ hPn) hτ hB hw h0' h1'

variable {s lam a b c η u V W₀ R r K U : ℝ}
variable {D : FailData d} {E : ℕ → ℕ → ℝ}
variable {Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}

/-- Axial pair protection on the exact Pro conditioned raw witnesses,
before symmetrization, restoration, and the final global rescaling. -/
theorem setup_axial_on_raw (T : Setup D s lam a b c η u E V W₀ R r K U Y) :
    ∃ pmin : ℝ, 0 < pmin ∧
      ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        let h := stepH a (2*n)
        ∀ᵐ q ∂((iid D j n)[|event D j a b c u (E j) V W₀ n]),
          ∀ o : Bool, ∀ i : Fin n,
            let Z := exactFlowAt (odeField s lam) (-h) h (side o*h) (Y j n q)
            3*pmin*h/8 ≤
              |branchIso d o (Z (finProdFinEquiv (0,i))).1 (lastIndex (by have := T.H.hd; omega : 0 < d)) -
                branchIso d o (Z (finProdFinEquiv (1,i))).1 (lastIndex (by have := T.H.hd; omega : 0 < d))| := by
  obtain ⟨pmin,hp,hpmin,hcap⟩ := failData_axial_carrier T.H.hd T.hD
  have hac : a < c := T.H.had.trans (T.H.hb.trans T.H.hbc)
  have hsmall : ∀ᶠ n : ℕ in atTop, sepB c (2*n) ≤ 3*pmin*stepH a (2*n)/16 := by
    have hl : Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ) ^ (-(c-a))) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hac)).comp tendsto_natCast_atTop_atTop).comp double_inf
    filter_upwards [eventually_gt_atTop (0:ℕ),hl.eventually (eventually_le_nhds (show 0 < 3*pmin/16 by positivity))]
      with n hn h
    have hn' : (0 : ℝ) < ((2*n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hn
    have hh : 0 < stepH a (2*n) := by unfold stepH; positivity
    have he : ((2*n:ℕ):ℝ) ^ (-(c-a)) = sepB c (2*n) / stepH a (2*n) := by
      unfold sepB stepH
      rw [← Real.rpow_sub hn']
      congr 1
      ring
    rw [he] at h
    have h' := (div_le_iff₀ hh).mp h
    linarith
  refine ⟨pmin,hp,?_⟩
  filter_upwards [T.hm,T.hx] with j hm hx
  filter_upwards [hm,hx,T.ht,eventual_cost T.H lam R r U K,hsmall] with n hm' hx' ht hres hb
  dsimp only
  let A := event D j a b c u (E j) V W₀ n
  have hA : MeasurableSet A := event_meas T.H.hd T.hD j n
  unfold ProbabilityTheory.cond
  apply Measure.ae_smul_measure
  apply (ae_restrict_iff' hA).2
  filter_upwards [hx'] with q hx hq
  obtain ⟨_,W,x,hq₀,hz,he⟩ := hx hq
  intro o i
  let h := stepH a (2*n)
  have hto : side o*h ∈ Icc (-h) h := abs_le.mp ((side_abs ht.hh o).le)
  have hsx : IsCFSolutionIcc (odeField s lam) (-h) h (Y j n q) x := he.symm ▸ hz.hsol
  rw [exactFlowAt_eq_of_icc T.H.hs.le ht.hh.le hsx hto]
  have hc : q i ∈ core D j := (hq.1 i).1
  exact actual_core_pair_axial T.H.hd hc ht.hh hp hb hpmin hcap o
    ((Traj.abs_pos ht hq₀ hz 0 i hto).trans hres) ((Traj.abs_pos ht hq₀ hz 1 i hto).trans hres)

end KineticRiesz.Impl.LaneH.GibbsUltra
