import FunctionFieldLRC.Quadratic.Minimal
import FunctionFieldLRC.Quadratic.ShiftDual
import FunctionFieldLRC.Quadratic.ShiftDrop
import FunctionFieldLRC.Quadratic.ShiftTransfer

/-!
# Compression using the actual span of the shifts

The span used here stops at shift k-2. At each step choose a multiplier
annihilating one top coefficient on that span. After the degree drops,
all k shifts transfer, and the dimension of the shorter span cannot increase.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial Compression Module

section Shifts
variable {F : Type*} [Field F] {D k : ℕ} {S : Finset F[X]}

/-- The span of the first n shifts, numbered 0 through n-1. -/
noncomputable def shifts (n : ℕ) (S : Finset F[X]) : Submodule F F[X] :=
  Submodule.span F {u | ∃ f ∈ S, ∃ j : Fin n, X ^ j.val * f = u}

theorem shift_mem {n : ℕ} {f : F[X]} (hf : f ∈ S) (j : Fin n) :
    X ^ j.val * f ∈ shifts n S :=
  Submodule.subset_span ⟨f, hf, j, rfl⟩

theorem shifts_le {n : ℕ} {W : Submodule F F[X]}
    (h : ∀ f ∈ S, ∀ j : Fin n, X ^ j.val * f ∈ W) : shifts n S ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, hf, j, rfl⟩
  exact h f hf j

theorem shifts_bound (h : FamilyInDegree D S) (n : ℕ) :
    shifts n S ≤ degreeLT F (D + n) := by
  apply shifts_le
  intro f hf j
  obtain ⟨hne, hd⟩ := h f hf
  rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) hne),
      natDegree_X_pow_mul _ hne]
  exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_of_le_of_lt hd j.isLt)

theorem dim_degreeLT (F : Type*) [Field F] (n : ℕ) :
    finrank F (degreeLT F n) = n := by
  rw [(degreeLTEquiv F n).finrank_eq, finrank_pi, Fintype.card_fin]

theorem shifts_image_le [DecidableEq F[X]] {n : ℕ} (T : F[X] →ₗ[F] F[X])
    (h : ∀ f ∈ S, ∀ j : Fin n, T (X ^ j.val * f) = X ^ j.val * T f) :
    shifts n (S.image T) ≤ (shifts n S).map T := by
  apply shifts_le
  intro g hg j
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
  exact ⟨_, shift_mem hf j, h f hf j⟩

end Shifts

variable {F : Type*} [Field F] {D k : ℕ} {S : Finset F[X]}

set_option maxHeartbeats 800000 in
-- Unfolding the modular image and its two nested domain restrictions is expensive.
theorem drop_if_short [Finite F] {d r : ℕ} (hc : IsCoveringFamily (d + 1) (r + 2) S)
    (hd : finrank F (shifts (r + 1) S) < d + r + 2) :
    ∃ T : Finset F[X], IsCoveringFamily d (r + 2) T ∧ T.card ≤ S.card ∧
      finrank F (shifts (r + 1) T) ≤ finrank F (shifts (r + 1) S) := by
  classical
  letI := Fintype.ofFinite F
  let W := shifts (r + 1) S
  letI : FiniteDimensional F W := Submodule.finiteDimensional_of_le
    (shifts_bound hc.1 (r + 1))
  obtain ⟨P, hp, hi, hM⟩ := irreducibleModulus F (d + r + 2) (by omega)
  obtain ⟨a, ha, ht⟩ := exists_shift_multiplier P (d + r + 2) W hd
  let T := modularImageLinear P a.val
  have hg : ∀ f ∈ S, (a.val * f) %ₘ P ≠ 0 ∧ ((a.val * f) %ₘ P).natDegree ≤ d := by
    intro f hf
    apply shiftDrop hp hi hM ha (hc.1 f hf).1 (hc.1 f hf).2
    intro j
    exact ht _ (shift_mem hf j)
  refine ⟨S.image T, shiftTransfer hc hp hM hg, Finset.card_image_le, ?_⟩
  have hle : shifts (r + 1) (S.image T) ≤ W.map T := by
    apply shifts_image_le (S := S) (n := r + 1) T
    intro f hf j
    simp only [T, modularImageLinear_apply]
    exact shift_modByMonic_after_drop (a := a.val) (f := f) hp hM (hg f hf).2
      ⟨j.val, by have := j.isLt; omega⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le T W)

theorem compress_shifts [Finite F] (hk : 2 ≤ k) (hc : IsCoveringFamily D k S) :
    ∃ (E : ℕ) (T : Finset F[X]), IsCoveringFamily E k T ∧ T.card ≤ S.card ∧
      (E = 0 ∨ E + (k - 1) ≤ finrank F (shifts (k - 1) S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  induction D generalizing S with
  | zero => exact ⟨0, S, hc, le_rfl, .inl rfl⟩
  | succ d ih =>
    by_cases hb : d + r + 2 ≤ finrank F (shifts (r + 1) S)
    · exact ⟨d + 1, S, hc, le_rfl, .inr (by
        change d + 1 + (r + 1) ≤ finrank F (shifts (r + 1) S)
        omega)⟩
    obtain ⟨T, ht, hcard, hr⟩ := drop_if_short hc (lt_of_not_ge hb)
    obtain ⟨E, U, hu, hsize, he⟩ := ih ht
    exact ⟨E, U, hu, hsize.trans hcard, he.imp_right (fun h => h.trans hr)⟩

variable [Fintype F]

theorem lower_of_shifts (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hsize : k ≤ Fintype.card F + 1)
    (hb : finrank F (shifts (k - 1) S) + 2 ≤ Fintype.card F + (k - 1)) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  obtain ⟨E, T, hT, hn, he⟩ := compress_shifts hk hc
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  exact (lower_of_degree hT (by omega) hsize (by omega)).trans hn

theorem MinimalCover.full_shifts (hm : MinimalCover D k S) (hk : 2 ≤ k) (hD : 0 < D) :
    shifts (k - 1) S = degreeLT F (D + (k - 1)) := by
  obtain ⟨E, T, hT, hn, he⟩ := compress_shifts hk hm.cover
  have h := hm.least hT hn
  apply Submodule.eq_of_le_of_finrank_le (shifts_bound hm.cover.1 (k - 1))
  rw [dim_degreeLT]
  omega

end FunctionFieldLRC.Quadratic
