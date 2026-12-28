import FunctionFieldLRC.Basic

/-!
# From Laurent times to finite coefficient spaces

The Laurent indeterminate is U = T⁻¹. A time has only strictly positive
U-exponents. A speed f(T) is evaluated at U⁻¹. Testing the first k
positive coefficients of their product implements the strict cut-off
in the function-field lonely runner problem.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial

noncomputable section

variable {F : Type*} [Field F] {k D M : ℕ} {S : Finset F[X]}

/-- The time domain U F[[U]] inside F((U)). -/
def IsTime (α : LaurentSeries F) : Prop :=
  ∀ z : ℤ, z ≤ 0 → α.coeff z = 0

/-- Substitute T = U⁻¹. -/
def speed : F[X] →ₐ[F] LaurentSeries F :=
  aeval (HahnSeries.single (-1 : ℤ) (1 : F))

/-- The first k strictly positive coefficients of α f vanish. -/
def TimeHit (k : ℕ) (α : LaurentSeries F) (f : F[X]) : Prop :=
  ∀ j : Fin k, (α * speed f).coeff ((j.val : ℤ) + 1) = 0

/-- Laurent covering by an arbitrary finite set of nonzero speeds. -/
def TimeCover (k : ℕ) (S : Finset F[X]) : Prop :=
  (∀ f ∈ S, f ≠ 0) ∧ ∀ α : LaurentSeries F, IsTime α → ∃ f ∈ S, TimeHit k α f

/-- The first M strictly positive Laurent coefficients. -/
def timeVector (M : ℕ) (α : LaurentSeries F) : CoeffSpace F M :=
  fun i ↦ α.coeff ((i.val : ℤ) + 1)

/-- A finite time attaining the prescribed coefficient vector. -/
def realizeTime (x : CoeffSpace F M) : LaurentSeries F :=
  ∑ i : Fin M, HahnSeries.single ((i.val : ℤ) + 1) (x i)

theorem isTime_realizeTime (x : CoeffSpace F M) : IsTime (realizeTime x) := by
  intro z hz
  rw [realizeTime, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun i _ ↦ HahnSeries.coeff_single_of_ne (by omega)

theorem timeVector_realizeTime (x : CoeffSpace F M) : timeVector M (realizeTime x) = x := by
  funext i
  rw [timeVector, realizeTime, HahnSeries.coeff_sum, Finset.sum_eq_single i]
  · exact HahnSeries.coeff_single_same _ _
  · intro j _ hji
    apply HahnSeries.coeff_single_of_ne
    omega
  · simp

/-- The residue pairing with any polynomial fitting in the window. -/
theorem coeffPairing_timeVector (α : LaurentSeries F) (f : F[X]) (hd : f.natDegree < M) :
    coeffPairing (timeVector M α) (coeffVector M f) = (α * speed f).coeff 1 := by
  unfold coeffPairing timeVector coeffVector speed
  rw [aeval_def, eval₂_eq_sum_range' _ hd, Finset.mul_sum, HahnSeries.coeff_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [HahnSeries.single_pow, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.single_mul_single, HahnSeries.coeff_mul_single, zero_add, one_pow, mul_one]
  simp [add_comm]

/-- Shifting f by T^j shifts the tested coefficient by j. -/
theorem coeffPairing_shift (α : LaurentSeries F) {f : F[X]} (hd : f.natDegree ≤ D)
    (j : Fin k) :
    coeffPairing (timeVector (D + k) α) (coeffVector (D + k) (X ^ j.val * f)) =
      (α * speed f).coeff ((j.val : ℤ) + 1) := by
  have hj : (X ^ j.val * f).natDegree < D + k := by
    apply lt_of_le_of_lt (natDegree_mul_le)
    rw [natDegree_X_pow]
    omega
  rw [coeffPairing_timeVector _ _ hj, map_mul, map_pow, mul_comm _ (speed f),
    ← mul_assoc, speed, aeval_X, HahnSeries.single_pow, HahnSeries.coeff_mul_single]
  simp [add_comm]

theorem timeHit_iff_inKernel (α : LaurentSeries F) {f : F[X]} (hd : f.natDegree ≤ D) :
    TimeHit k α f ↔ InKernel D k f (timeVector (D + k) α) := by
  simp only [TimeHit, InKernel, coeffPairing_shift α hd]

/-- All Laurent times are tested exactly by the finite coefficient space. -/
theorem timeCover_iff_isCoveringFamily (hD : ∀ f ∈ S, f.natDegree ≤ D) :
    TimeCover k S ↔ IsCoveringFamily D k S := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨fun f hf ↦ ⟨hne f hf, hD f hf⟩, ?_⟩
    intro x
    obtain ⟨f, hf, hh⟩ := h (realizeTime x) (isTime_realizeTime x)
    refine ⟨f, hf, ?_⟩
    simpa only [timeVector_realizeTime] using
      (timeHit_iff_inKernel _ (hD f hf)).mp hh
  · rintro ⟨hne, h⟩
    refine ⟨fun f hf ↦ (hne f hf).1, ?_⟩
    intro α _
    obtain ⟨f, hf, hh⟩ := h (timeVector (D + k) α)
    exact ⟨f, hf, (timeHit_iff_inKernel _ (hD f hf)).mpr hh⟩

/-- No bound on the degrees is required. -/
theorem timeCover_iff_exists_isCoveringFamily :
    TimeCover k S ↔ ∃ D, IsCoveringFamily D k S := by
  constructor
  · intro h
    refine ⟨S.sup natDegree, (timeCover_iff_isCoveringFamily ?_).mp h⟩
    exact fun f hf ↦ Finset.le_sup (f := natDegree) hf
  · rintro ⟨D, h⟩
    exact (timeCover_iff_isCoveringFamily (fun f hf ↦ (h.1 f hf).2)).mpr h

/-- Fractional norm. The first nonzero positive coefficient in degree n+1
has absolute value q^(-(n+1)). A zero fractional part has norm zero. -/
def fracNorm (q : ℕ) (β : LaurentSeries F) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, β.coeff ((n : ℤ) + 1) ≠ 0 then
    1 / (q : ℝ) ^ (Nat.find h + 1)
  else 0

/-- The strict inequality includes the test at degree k. -/
theorem fracNorm_lt_iff {q : ℕ} (hq : 1 < q) (β : LaurentSeries F) :
    fracNorm q β < 1 / (q : ℝ) ^ k ↔ ∀ i : Fin k, β.coeff ((i.val : ℤ) + 1) = 0 := by
  classical
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := zero_lt_one.trans hqr
  unfold fracNorm
  split
  · rename_i h
    rw [one_div_lt_one_div (by positivity) (by positivity), pow_lt_pow_iff_right₀ hqr]
    constructor
    · intro hk i
      by_contra hi
      have hl : Nat.find h ≤ i.val := Nat.find_min' h hi
      omega
    · intro hzero
      by_contra! hk
      exact Nat.find_spec h (hzero ⟨Nat.find h, by omega⟩)
  · rename_i h
    constructor
    · intro _ i
      by_contra hi
      exact h ⟨i.val, hi⟩
    · intro _
      positivity

/-- Covering in the original fractional norm formulation. -/
def NormCover (q k : ℕ) (S : Finset F[X]) : Prop :=
  (∀ f ∈ S, f ≠ 0) ∧ ∀ α : LaurentSeries F, IsTime α →
    ∃ f ∈ S, fracNorm q (α * speed f) < 1 / (q : ℝ) ^ k

theorem normCover_iff_timeCover {q : ℕ} (hq : 1 < q) :
    NormCover q k S ↔ TimeCover k S := by
  simp only [NormCover, TimeCover, TimeHit, fracNorm_lt_iff hq]

theorem normCover_iff_exists_isCoveringFamily [Fintype F] :
    NormCover (Fintype.card F) k S ↔ ∃ D, IsCoveringFamily D k S :=
  (normCover_iff_timeCover Fintype.one_lt_card).trans timeCover_iff_exists_isCoveringFamily

end

end FunctionFieldLRC.Quadratic

