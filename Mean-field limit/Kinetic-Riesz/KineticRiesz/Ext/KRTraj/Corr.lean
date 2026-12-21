module
public import KineticRiesz.Ext.KRTraj.Var
public import KineticRiesz.Ext.KRTraj.Reflect
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {d n : ℕ} {s lam h B R η c K ℓ A L : ℝ} {τ : Fin n → ℝ} {g : ℝ → Config d (2*n)}
local notation "J" => Fin (2*n)
local notation "P" => Pos d
local notation "Z" => Config d (2*n)
local notation "χ" => lam / (2*n : ℕ)

variable (H : Params d n s lam h B R η c K ℓ A L)
    (G : Free s lam h B R c ℓ τ g)
    {t u : ℝ} {X Y : Config d (2*n)}

open KineticRiesz.Impl.LaneG.Failure

variable {U V : ℝ} {q q' : Param d} {w w' : ℝ → Config d 2}

variable {Q Q' : Fin n → Param d} {W W' : Fin n → ℝ → Config d 2}
  {x x' : ℝ → Config d (2*n)} {D C M : ℝ}
variable (F : Admissible s lam h B R c ℓ U V Q W)
    (F' : Admissible s lam h B R c ℓ U V Q' W')
    (I : Motion s lam h B R c K ℓ A (shift h Q) (reference h Q W) x)
    (I' : Motion s lam h B R c K ℓ A (shift h Q') (reference h Q' W') x')

variable (Jd : Delta h ℓ D Q Q' W W')

include H F in
theorem good_zero (i : Fin n) : Good h Q i 0 := by
  have := abs_le.mp (valid_shift H F i)
  unfold Good elapsed
  constructor <;> linarith [H.hh]

include H F in
theorem good_mid (i : Fin n) (hu : Good h Q i u) {ζ : ℝ} (hz : |ζ| = 1) (hz' : ζ*|u| = u)
    (ht : t ∈ Icc 0 |u|) : Good h Q i (ζ*t) := by
  have h0 := good_zero H F i
  simp only [Good, elapsed,mem_Icc] at hu h0 ⊢
  have h : ζ = 1 ∨ ζ = -1 := by
    rcases le_total 0 ζ with hp|hp
    · exact Or.inl ((abs_of_nonneg hp).symm.trans hz)
    · rw [abs_of_nonpos hp] at hz
      exact Or.inr (by linarith)
  rcases h with e|e <;> subst ζ <;>
    constructor <;> linarith [ht.1,ht.2]

include H F I in
theorem delta_zero (i : Fin n) (a : Fin 2) :
    dx h Q W x i a 0 = 0 ∧ dv h Q W x i a 0 = 0 := by
  constructor
  · apply norm_le_zero_iff.mp
    simpa using dx_le I i a (good_zero H F i)
  · apply norm_le_zero_iff.mp
    simpa using dv_le I i a (good_zero H F i)

variable (hC : 0 ≤ C) (hM : Mixed d s c (2*U) C)
    (hl' : ℓ^s = ((2*n : ℕ) : ℝ)⁻¹) (hM0 : 0 ≤ M)
    (hclose : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (x' t j).1‖ ≤ M)


include H F Jd hC hM0 in
theorem budget_nn : 0 ≤ budget s lam c C A K D L M U V h := by
  have := H.hlam
  have := H.hA
  have := H.hL
  have := H.hc
  have := H.hh
  have := F.hU
  have := F.hV
  have := Jd.hD
  unfold budget forceCost amp stab spd
  positivity

include H F F' I I' Jd hC hM hl' hM0 hclose in
theorem correction (i : Fin n) (a : Fin 2) (hu : Good h Q i u) (hu' : Good h Q' i u) :
    ‖dx h Q W x i a u - dx h Q' W' x' i a u‖ ≤
        amp (budget s lam c C A K D L M U V h) K * u^2 ∧
    ‖dv h Q W x i a u - dv h Q' W' x' i a u‖ ≤
        amp (budget s lam c C A K D L M U V h) K * |u| := by
  let e : ℝ → Fin 2 → P := fun t b => dx h Q W x i b t - dx h Q' W' x' i b t
  let v : ℝ → Fin 2 → P := fun t b => dv h Q W x i b t - dv h Q' W' x' i b t
  let g : ℝ → Fin 2 → P := fun t b => da s lam h Q W x i b t - da s lam h Q' W' x' i b t
  obtain ⟨ζ,hz,hz'⟩ : ∃ ζ : ℝ, |ζ| = 1 ∧ ζ*|u| = u := by
    rcases le_total 0 u with hp|hp
    · exact ⟨1, abs_one, by simp [abs_of_nonneg hp]⟩
    · exact ⟨-1,by simp,by simp [abs_of_nonpos hp]⟩
  have he : e 0 = 0 := by
    ext1 b
    simp [e,(delta_zero H F I i b).1,(delta_zero H F' I' i b).1]
  have hv : v 0 = 0 := by
    ext1 b
    simp [v,(delta_zero H F I i b).2,(delta_zero H F' I' i b).2]

  have hb := budget_nn H F Jd hC hM0
  have hd (t : ℝ) (ht : t ∈ Icc 0 |u|) :
      HasDerivAt e (v (ζ*t)) (ζ*t) ∧ HasDerivAt v (g (ζ*t)) (ζ*t) := by
    have h1 (b) := dex_der F I i b (good_mid H F i hu hz hz' ht)
    have h2 (b) := dex_der F' I' i b (good_mid H F' i hu' hz hz' ht)
    exact ⟨hasDerivAt_pi.mpr fun b => (h1 b).1.sub (h2 b).1,
      hasDerivAt_pi.mpr fun b => (h1 b).2.sub (h2 b).2⟩
  have hg (t : ℝ) (ht : t ∈ Icc 0 |u|) :
      ‖g (ζ*t)‖ ≤ budget s lam c C A K D L M U V h +
         Mint s lam 2 (2*n) (2*c*(ℓ+|ζ*t|)) * ‖e (ζ*t)‖ := by
    have hc := H.hc
    have hl := H.hl
    have hp := Mint_nonneg H.hlam.le 2 (2*n) (by positivity : 0 ≤ 2*c*(ℓ+|ζ*t|)) H.hs.le
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b =>
      da_lip H F F' I I' Jd hC hM hl' hM0 hclose i b (good_mid H F i hu hz hz' ht)
        (good_mid H F' i hu' hz hz' ht) (norm_nonneg (e (ζ*t))) (fun k => norm_le_pi_norm (e (ζ*t)) k)
  have hr := oriented H hz hb he hv hd hg (abs_nonneg u)
  rw [hz',sq_abs] at hr
  exact ⟨(norm_le_pi_norm (e u) a).trans hr.1,(norm_le_pi_norm (v u) a).trans hr.2⟩

#print axioms correction

