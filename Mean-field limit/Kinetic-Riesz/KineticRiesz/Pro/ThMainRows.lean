module

public import KineticRiesz.Pro.ThMainSelect
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

/-- A row follows one smooth bump solution through a single fixed time. -/
def row (s : ℝ) (q : ℕ) (u : Phase d → ℝ) (T : ℝ)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s u T Φ)
    (P : (N : ℕ) → Config d N → ℝ) : Prop :=
  (∀ N, (∀ Z, 0 ≤ P N Z) ∧ IsProbabilityMeasure (configMeas (P N)) ∧
    IsSymmetric (configMeas (P N)) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (P N) ∧
    HasCompactSupport (P N)) ∧
  InitCond u (fun N => configMeas (P N)) ∧
  Tendsto (fun N => error s (vlasovEnergy s u) (configMeas (P N))) atTop (𝓝 0) ∧
  Tendsto (fun N => risk s (charPathOf hΦ.flow_continuous) (configMeas (P N))) atTop (𝓝 0) ∧
  Tracking (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (P N)) (fun t => Φ t) ∧
  (q = 0 → (∀ N, P N = prodDensity u) ∧
    TVFixed (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (P N))
      (fun t => pushDensity u Φ t))

def rows (s : ℝ) (q : ℕ) (hq : 2*q ≤ d) : Prop :=
  ∀ u : Phase d → ℝ, BumpForm q hq u → ∀ T : ℝ, 0 < T →
    ENNReal.ofReal T < rieszTMax s u →
    ∃ (Φ : ℝ → Phase d → Phase d) (hΦ : IsRieszCharSol s u T Φ), ∃ P, row s q u T hΦ P

def KLerr (u : Phase d → ℝ) (P : Measure (Config d N)) (k : ℕ) :=
  ⨆ (hk : k ≤ N), klDiv (margLE k hk P) (prodLaw u k)


theorem KLerr_limit {Q : (n : ℕ) → Measure (Config d n)} (h : InitCond f Q) (hk : 1 ≤ k) :
    Tendsto (fun n => KLerr f (Q n) k) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 (h.2 k hk) ε hε)
  filter_upwards [eventually_ge_atTop (k+M)] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ n)
  exact iSup_le fun _ => hM m (by omega)

def deviations (s : ℝ) (q : ℕ) (u : Phase d → ℝ) (T : ℝ)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s u T Φ)
    (P : (N : ℕ) → Config d N → ℝ) (k n : ℕ) : ℝ≥0∞ :=
  let A := configMeas (P n)
  error s (vlasovEnergy s u) A +
    (ENNReal.ofReal (risk s (charPathOf hΦ.flow_continuous) A) +
    (track s T Φ A +
    (KLerr u A (k+1) + if q = 0 then tvErr s T A (fun t => pushDensity u Φ t) (k+1) else 0)))

theorem deviations_limit {u : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {hΦ : IsRieszCharSol s u T Φ} {P : (N : ℕ) → Config d N → ℝ}
    (h : row s q u T hΦ P) (k : ℕ) :
    Tendsto (deviations s q u T hΦ P k) atTop (𝓝 0) := by
  obtain ⟨_,hi,he,hr,ht,hq⟩ := h
  have hv : Tendsto (fun n => if q = 0 then tvErr s T (configMeas (P n))
      (fun t => pushDensity u Φ t) (k+1) else 0) atTop (𝓝 0) := by
    by_cases h : q = 0
    · simp only [h, ↓reduceIte]
      exact fixed_iff.1 (hq h).2 _ (by omega)
    · simp [h]
  have hh := he.add ((ENNReal.tendsto_ofReal hr).add
    (ht.add ((KLerr_limit hi (k := k+1) (by omega)).add hv)))
  simpa only [ENNReal.ofReal_zero, add_zero] using! hh


theorem limit_parts {α : Type*} {F : Filter α} {f g : α → ℝ≥0∞}
    (h : Tendsto (fun i => f i + g i) F (𝓝 0)) :
    Tendsto f F (𝓝 0) ∧ Tendsto g F (𝓝 0) :=
  ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun _ => le_self_add),
   tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun _ => le_add_self)⟩

theorem decompose {u : ℕ → Phase d → ℝ} {S : ℕ → ℝ}
    {φ : ℕ → ℝ → Phase d → Phase d} {hφ : ∀ j, IsRieszCharSol s (u j) (S j) (φ j)}
    {Q : (j N : ℕ) → Config d N → ℝ} {m : ℕ → ℕ}
    (hd : ∀ k, Tendsto (fun n => deviations s q (u (m n)) (S (m n)) (hφ (m n)) (Q (m n)) k n)
      atTop (𝓝 0)) :
    let P := fun n => configMeas (Q (m n) n)
    Tendsto (fun n => error s (vlasovEnergy s (u (m n))) (P n)) atTop (𝓝 0) ∧
    Tendsto (fun n => risk s (charPathOf (hφ (m n)).flow_continuous) (P n)) atTop (𝓝 0) ∧
    Tendsto (fun n => track s (S (m n)) (φ (m n)) (P n)) atTop (𝓝 0) ∧
    (∀ k, 1 ≤ k → Tendsto (fun n => klDiv (marg k n (P (k+n)))
      (prodLaw (u (m (k+n))) k)) atTop (𝓝 0)) ∧
    (q = 0 → ∀ k, 1 ≤ k → Tendsto (fun n => tvErr s (S (m n)) (P n)
      (fun t => pushDensity (u (m n)) (φ (m n)) t) k) atTop (𝓝 0)) := by
  simp only [deviations] at hd
  have a k := limit_parts (hd k)
  have b k := limit_parts (a k).2
  have c k := limit_parts (b k).2
  have e k := limit_parts (c k).2
  refine ⟨(a 0).1, ?_, (c 0).1, ?_, ?_⟩
  · have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (b 0).1
    simpa only [Function.comp_def, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (risk_nn _ _ _)] using hh
  · rintro (_|k) hk
    · omega
    have hh := (e k).1.comp
      (tendsto_atTop_mono (fun n => Nat.le_add_left n (k+1)) tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
      fun n => ?_
    exact le_iSup_of_le (Nat.le_add_right (k+1) n) le_rfl
  · rintro rfl (_|k) hk
    · omega
    simpa only [↓reduceIte] using (e k).2

