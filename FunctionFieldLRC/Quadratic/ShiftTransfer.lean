import FunctionFieldLRC.Compression.ModularTransform

/-!
# Transferring a cover through a modular shift

The old coefficient space has dimension D+k. The degree bound on each
new speed guarantees that its k shifts fit under the modulus. No such
restriction on the old shifts relative to the modulus is needed.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Compression

variable {F : Type*} [Field F] {k d D r : ℕ}
  {S : Finset F[X]} {P a : F[X]}

/-- A shifted speed of degree at most D fits into the D+k coefficient window. -/
theorem shift_mem_degreeLT {f : F[X]} (hf : f.natDegree ≤ D) (j : Fin k) :
    X ^ j.val * f ∈ degreeLT F (D + k) := by
  rw [mem_degreeLT]
  apply lt_of_le_of_lt degree_le_natDegree
  have h : (X ^ j.val * f).natDegree < D + k := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_pow]
    omega
  exact_mod_cast h

open Classical in
/-- Pull back an arbitrary test vector and transfer each vanishing equation.
The argument also applies if two speeds have the same modular image. -/
theorem isCoveringFamily_modularImage
    (h : IsCoveringFamily D k S) (hP : P.Monic) (hdeg : d + k ≤ P.natDegree)
    (hg : ∀ f ∈ S, (a * f) %ₘ P ≠ 0 ∧ ((a * f) %ₘ P).natDegree ≤ d) :
    IsCoveringFamily d k (S.image (fun f ↦ (a * f) %ₘ P)) := by
  constructor
  · intro g hmem
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hmem
    exact hg f hf
  · intro x
    obtain ⟨f, hf, hker⟩ := h.2 (modularCoefficientPullback (D + k) (d + k) P a x)
    refine ⟨_, Finset.mem_image_of_mem _ hf, ?_⟩
    intro j
    have hold := shift_mem_degreeLT (h.1 f hf).2 j
    have hnew : (X ^ j.val * ((a * f) %ₘ P)).degree < P.degree := by
      rw [degree_eq_natDegree hP.ne_zero]
      apply lt_of_lt_of_le (mem_degreeLT.mp (shift_mem_degreeLT (hg f hf).2 j))
      exact_mod_cast hdeg
    have hrel :
        P ∣ X ^ j.val * ((a * f) %ₘ P) - C (1 : F) * a * (X ^ j.val * f) := by
      rw [C_1, one_mul, mul_left_comm a, ← mul_sub]
      exact dvd_mul_of_dvd_right (dvd_modByMonic_sub (a * f) P) _
    exact pairing_transfer_of_modular_relation hP hold hnew hrel x (hker j)

open Classical in
/-- One degree of compression at depth r+2. The initial coefficient
window is one entry longer than the modulus. -/
theorem shiftTransfer
    (h : IsCoveringFamily (d + 1) (r + 2) S) (hP : P.Monic)
    (hdeg : P.natDegree = d + r + 2)
    (hg : ∀ f ∈ S, (a * f) %ₘ P ≠ 0 ∧ ((a * f) %ₘ P).natDegree ≤ d) :
    IsCoveringFamily d (r + 2) (S.image (fun f ↦ (a * f) %ₘ P)) :=
  isCoveringFamily_modularImage h hP (by omega) hg

end FunctionFieldLRC.Quadratic

