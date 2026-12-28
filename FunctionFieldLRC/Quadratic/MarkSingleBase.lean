import FunctionFieldLRC.Quadratic.MarkCount
import FunctionFieldLRC.Quadratic.MarkNumeratorCount

/-!
# Nonzero rough numerators for one mark

Multiplying a monic rough polynomial by a nonzero field element gives
a distinct numerator of the required degree. Before deleting any divisibility
events these numerators fill at least one in 8J of the single-hit fibre.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {n k J : ℕ} {u f x z : F[X]}

open Classical in
def scaledRough (F : Type*) [Field F] [Fintype F] (J n : ℕ) : Finset F[X] :=
  ((roughLayer F J n) ×ˢ ((Finset.univ : Finset F).erase 0)).image fun p => p.1 * C p.2

theorem scaledRough_spec (hu : u ∈ scaledRough F J n) :
    u ≠ 0 ∧ u.natDegree = n ∧ ∀ p : F[X], Irreducible p → p ∣ u → J ≤ p.natDegree := by
  classical
  obtain ⟨⟨a, c⟩, h, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨ha, hc⟩ := Finset.mem_product.mp h
  obtain ⟨ham, had, har⟩ := mem_roughLayer.mp ha
  have hc' : c ≠ 0 := (Finset.mem_erase.mp hc).1
  have hC := C_ne_zero.mpr hc'
  refine ⟨mul_ne_zero ham.ne_zero hC, ?_, ?_⟩
  · rw [natDegree_mul ham.ne_zero hC, had, natDegree_C, add_zero]
  · intro p hp hd
    rcases hp.prime.dvd_or_dvd hd with hpa | hpc
    · exact har p hp hpa
    · have h := natDegree_le_of_dvd hpc hC
      rw [natDegree_C] at h
      exact (hp.natDegree_pos.not_ge h).elim

theorem scaledRough_lower (F : Type*) [Field F] [Fintype F] (hJ : 2 ≤ J)
    (hq : 16 ≤ Fintype.card F) (hn : J ≤ n) :
    Fintype.card F ^ (n + 1) ≤ 8 * J * (scaledRough F J n).card := by
  classical
  have hi : Set.InjOn (fun p : F[X] × F => p.1 * C p.2)
      ((roughLayer F J n ×ˢ (Finset.univ : Finset F).erase 0 : Finset (F[X] × F)) :
        Set (F[X] × F)) := by
    rintro ⟨a, c⟩ ha ⟨b, d⟩ hb he
    obtain ⟨ham, hc⟩ := Finset.mem_product.mp ha
    obtain ⟨hbm, _⟩ := Finset.mem_product.mp hb
    have hc' : c ≠ 0 := (Finset.mem_erase.mp hc).1
    change a * C c = b * C d at he
    have hco := congrArg leadingCoeff he
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
      (mem_roughLayer.mp ham).1.leadingCoeff, (mem_roughLayer.mp hbm).1.leadingCoeff,
      one_mul, one_mul] at hco
    subst d
    exact Prod.ext (mul_right_cancel₀ (C_ne_zero.mpr hc') he) rfl
  rw [scaledRough, Finset.card_image_of_injOn hi, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, pow_succ]
  refine (Nat.mul_le_mul (roughLayer_card_bounds F hJ hq hn).1
    (show Fintype.card F ≤ 2 * (Fintype.card F - 1) by omega)).trans_eq ?_
  ring

theorem single_supply (hf : f ≠ 0) (hx : x ≠ 0) (hxD : x.natDegree ≤ f.natDegree)
    (hJ : 2 ≤ J) (hjk : J ≤ k) (hfar : 3 * k < pairHeight f x)
    (hq : 16 ≤ Fintype.card F) :
    Fintype.card F ^ (f.natDegree - k) ≤ 8 * J *
      Nat.card {z : degreeLT F f.natDegree //
        numerator f x z.val ∈ scaledRough F J (pairHeight f x - k - 1)} := by
  have hn : J ≤ pairHeight f x - k - 1 := by omega
  have hd := center_add_pairHeight hf hx hxD
  have hs : ∀ u ∈ scaledRough F J (pairHeight f x - k - 1),
      u ∈ degreeLT F (pairHeight f x - k) := by
    intro u hu
    obtain ⟨hu, he, _⟩ := scaledRough_spec hu
    rw [mark_short hu, he]
    omega
  rw [numerator_count hf hx rfl hxD hs, mul_left_comm (8 * J)]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (scaledRough_lower F hJ hq hn))
  rw [← pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

theorem single_upper (hf : f ≠ 0) (hx : x ≠ 0) (hxD : x.natDegree ≤ f.natDegree)
    (hJ : 2 ≤ J) (hjk : J ≤ k) (hfar : 3 * k < pairHeight f x)
    (hq : 16 ≤ Fintype.card F) :
    J * Nat.card {z : degreeLT F f.natDegree // chartMark k J f x z.val} ≤
      Fintype.card F ^ (f.natDegree - k) := by
  classical
  let V := roughVectors F J (pairHeight f x - k - 1)
  have hv : ∀ u ∈ V, u ∈ degreeLT F (pairHeight f x - k) := by
    intro u hu
    by_cases hz : u = 0
    · rw [hz]; exact Submodule.zero_mem _
    rw [mark_short hz]
    obtain ⟨⟨a, c⟩, ha, rfl⟩ := Finset.mem_image.mp hu
    have hd := (mem_roughLayer.mp (Finset.mem_product.mp ha).1).2.1
    apply natDegree_mul_le.trans_lt
    rw [natDegree_C, hd]
    omega
  letI : Finite (degreeLT F f.natDegree) :=
    Finite.of_injective _ (degreeLTEquiv F f.natDegree).injective
  have hsub : Nat.card {z : degreeLT F f.natDegree // chartMark k J f x z.val} ≤
      Nat.card {z : degreeLT F f.natDegree // numerator f x z.val ∈ V} := by
    refine Nat.card_le_card_of_injective (fun z => ⟨z.val, mark_numerator hf z.property⟩) ?_
    intro z w he
    have he' := congrArg Subtype.val he
    exact Subtype.ext he'
  refine (Nat.mul_le_mul_left J hsub).trans ?_
  rw [numerator_count hf hx rfl hxD hv, mul_left_comm J]
  refine (Nat.mul_le_mul_left _ (roughVectors_card F hJ hq
    (show J ≤ pairHeight f x - k - 1 by omega))).trans ?_
  have hd := center_add_pairHeight hf hx hxD
  rw [← pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

open Classical in
omit [Fintype F] in
private theorem normalized_prime {p : F[X]} (hf : f ≠ 0)
    (hi : Irreducible p) (hd : p ∣ f) : normalize p ∈ primeSupport f := by
  classical
  exact (mem_primeSupport hf).mpr
    ⟨monic_normalize hi.ne_zero, (normalize_associated p).symm.irreducible hi,
      normalize_dvd_iff.mpr hd⟩

theorem scaledRough_mark (hf : f ≠ 0) (hx : x ≠ 0) (hxD : x.natDegree ≤ f.natDegree)
    (hfar : 3 * k < pairHeight f x)
    (hu : numerator f x z ∈ scaledRough F J (pairHeight f x - k - 1))
    (hf' : ∀ p ∈ primeSupport f, ¬ p ∣ z)
    (hx' : ∀ p ∈ primeSupport x, p.natDegree ≤ k → ¬ p ∣ (z * x / f)) :
    chartMark k J f x z := by
  classical
  have hc : IsCoprime f z := mark_coprime hf fun p hi hd h =>
    hf' _ (normalized_prime hf hi hd) (normalize_dvd_iff.mpr h)
  obtain ⟨hn, hd, hr⟩ := scaledRough_spec hu
  have he := mod_eq_center_mul_numerator hf x z
  refine ⟨hc, hx, hxD, ?_, ?_, he.symm ▸ mul_ne_zero (center_ne hf x) hn,
    ⟨_, he, hr⟩, ?_⟩
  · rw [add_comm, EuclideanDomain.mod_add_div]
  · rw [he, natDegree_mul (center_ne hf x) hn, hd]
    have := center_add_pairHeight hf hx hxD
    omega
  · intro p hi hp hpx h
    exact hx' _ (normalized_prime hx hi hpx)
      ((natDegree_le_of_dvd (normalize_associated p).dvd hi.ne_zero).trans hp)
      (normalize_dvd_iff.mpr h)

theorem scaledRough_hit (hf : f ≠ 0) (hx : x ≠ 0) (hxD : x.natDegree ≤ f.natDegree)
    (hfar : 3 * k < pairHeight f x)
    (hu : numerator f x z ∈ scaledRough F J (pairHeight f x - k - 1)) :
    (z * x) % f ∈ degreeLT F (f.natDegree - k) := by
  obtain ⟨hn, hd, _⟩ := scaledRough_spec hu
  rw [mod_eq_center_mul_numerator hf, mark_short (mul_ne_zero (center_ne hf x) hn),
    natDegree_mul (center_ne hf x) hn, hd]
  have := center_add_pairHeight hf hx hxD
  omega

end
end FunctionFieldLRC.Quadratic.LinearRange
