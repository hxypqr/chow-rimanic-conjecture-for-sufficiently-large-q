import FunctionFieldLRC.Compression.ModularConstruction

/-!
# A degree drop from shifted leading coefficients

The top coefficient of each shifted residue tests one possible degree of
the unshifted residue. To exclude a degree larger than d, shift its leading
term exactly to the top slot of the residue space. This shift needs no
further reduction, so its top coefficient is nonzero.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial

variable {F : Type*} [Field F] {P a f : F[X]} {d r j : ℕ}

/-- A shifted residue is unchanged by reduction while its degree stays below
that of the modulus. -/
theorem shift_modByMonic_of_bounded (hP : P.Monic)
    (hdeg : ((a * f) %ₘ P).natDegree + j < P.natDegree) :
    (a * (X ^ j * f)) %ₘ P = X ^ j * ((a * f) %ₘ P) := by
  have hdiv : P ∣ X ^ j * ((a * f) %ₘ P) - a * (X ^ j * f) := by
    rw [show a * (X ^ j * f) = X ^ j * (a * f) by ac_rfl, ← mul_sub]
    exact dvd_mul_of_dvd_right (dvd_modByMonic_sub (a * f) P) _
  rw [← modByMonic_eq_of_dvd_sub hP hdiv]
  apply (modByMonic_eq_self_iff hP).mpr
  rw [degree_eq_natDegree hP.ne_zero]
  apply lt_of_le_of_lt degree_le_natDegree
  apply WithBot.coe_lt_coe.mpr
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_X_pow, add_comm]
  exact hdeg

/-- Vanishing of the top slot in the first r+1 shifts characterizes the
degree bound d. Neither irreducibility nor a nonzero speed is needed here. -/
theorem shifted_top_zero_iff (hP : P.Monic) (hM : P.natDegree = d + r + 2) :
    (∀ j : Fin (r + 1),
      ((a * (X ^ (j : ℕ) * f)) %ₘ P).coeff (d + r + 1) = 0) ↔
    ((a * f) %ₘ P).natDegree ≤ d := by
  let g := (a * f) %ₘ P
  constructor
  · intro h
    change g.natDegree ≤ d
    by_contra! hgd
    have hg : g ≠ 0 := by
      intro hz
      simp [hz] at hgd
    have hglt : g.natDegree < d + r + 2 := by
      have hh : g.degree < P.degree := degree_modByMonic_lt (a * f) hP
      rw [degree_eq_natDegree hP.ne_zero, hM] at hh
      exact (natDegree_lt_iff_degree_lt hg).mpr hh
    let i := d + r + 1 - g.natDegree
    have hi : i < r + 1 := by unfold i; omega
    have heq : g.natDegree + i = d + r + 1 := by unfold i; omega
    have hz := h ⟨i, hi⟩
    change ((a * (X ^ i * f)) %ₘ P).coeff (d + r + 1) = 0 at hz
    rw [shift_modByMonic_of_bounded hP (show g.natDegree + i < P.natDegree by omega)] at hz
    have hdeg : (X ^ i * g).natDegree = d + r + 1 :=
      (natDegree_X_pow_mul i hg).trans heq
    change (X ^ i * g).coeff (d + r + 1) = 0 at hz
    rw [← hdeg, coeff_natDegree] at hz
    exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ X_ne_zero) hg)) hz
  · intro h j
    have hj := j.isLt
    rw [shift_modByMonic_of_bounded hP (show ((a * f) %ₘ P).natDegree + j.val <
      P.natDegree by omega)]
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_pow]
    omega

/-- A nonzero multiplier and speed give a nonzero residue of degree at most d
when all the tested shifted leading coefficients vanish. -/
theorem shiftDrop (hP : P.Monic) (hirr : Irreducible P)
    (hM : P.natDegree = d + r + 2)
    {lam : DegreeBlock F (d + r + 2)} (hlam : lam ≠ 0)
    (hf : f ≠ 0) (hfd : f.natDegree ≤ d + 1)
    (htop : ∀ j : Fin (r + 1),
      ((lam.val * (X ^ (j : ℕ) * f)) %ₘ P).coeff (d + r + 1) = 0) :
    (lam.val * f) %ₘ P ≠ 0 ∧ ((lam.val * f) %ₘ P).natDegree ≤ d := by
  refine ⟨?_, (shifted_top_zero_iff (a := lam.val) (f := f) hP hM).mp htop⟩
  have hfM : f ∈ degreeLT F (d + r + 2) :=
    mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt hf).mp (by omega))
  have hf' : (⟨f, hfM⟩ : DegreeBlock F (d + r + 2)) ≠ 0 :=
    fun h => hf (congrArg Subtype.val h)
  exact Compression.modularImage_ne_zero (f := ⟨f, hfM⟩) (lambda := lam) hP hirr hM hlam hf'

/-- After the drop, all k = r+2 shifts, including the last untested one,
are obtained by ordinary multiplication in the residue space. -/
theorem shift_modByMonic_after_drop (hP : P.Monic) (hM : P.natDegree = d + r + 2)
    (hdeg : ((a * f) %ₘ P).natDegree ≤ d) (j : Fin (r + 2)) :
    (a * (X ^ (j : ℕ) * f)) %ₘ P = X ^ (j : ℕ) * ((a * f) %ₘ P) :=
  shift_modByMonic_of_bounded hP (by have := j.isLt; omega)

end FunctionFieldLRC.Quadratic
