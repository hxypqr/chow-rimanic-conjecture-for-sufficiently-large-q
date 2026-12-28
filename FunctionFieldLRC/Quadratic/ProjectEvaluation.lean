import FunctionFieldLRC.Quadratic.RandomEvaluation

/-!
# Evaluation points in an extension of degree k + 1

Use the one-dimensional case of random evaluation and project out the scalar.
A large proportion of pairs gives at least as large a proportion of points.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Module

noncomputable section

variable {F : Type*} [Field F]

open Classical in
/-- Number of zeros of a nonzero polynomial in any finite extension. -/
theorem project_roots (K : Type*) [Field K] [Fintype K] [Algebra F K]
    (p : F[X]) (hp : p ≠ 0) :
    (Finset.univ.filter fun t : K => aeval t p = 0).card ≤ p.natDegree := by
  classical
  refine (Finset.card_le_card ?_).trans
    ((card_badRoots K {p}).trans (by simp))
  intro t ht
  exact by_contra fun hn => eval_ne_of_avoids hn (Finset.mem_singleton_self _) hp
    (Finset.mem_filter.mp ht).2

variable [Fintype F]

/-- Choose a finite extension of degree k + 1, in universe zero. -/
theorem project_extension (F : Type*) [Field F] [Finite F] (k : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K),
      finrank F K = k + 1 := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  let K := FiniteField.Extension F (ringChar F) (k + 1)
  exact ⟨K, inferInstance, Fintype.ofFinite K, inferInstance,
    FiniteField.finrank_extension F (ringChar F) (k + 1)⟩

/-- At least half the points are simultaneously good for the prescribed
family and all nonzero polynomials of degree at most k. -/
theorem project_good_set (K : Type*) [Field K] [Fintype K] [Algebra F K]
    {k w : ℕ} {S : Finset F[X]} {A : F[X] → F[X]}
    (hdim : finrank F K = k + 1)
    (hA : ∀ g ∈ S, A g ≠ 0 ∧ (A g).natDegree ≤ w)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hw : 2 * (w + k + 1) + 1 ≤ Fintype.card F) :
    ∃ T : Finset K, Fintype.card K ≤ 2 * T.card ∧
      ∀ t ∈ T, (∀ g ∈ S, aeval t (A g) ≠ 0) ∧
        ∀ p : F[X], p ∈ degreeLT F (k + 1) → p ≠ 0 → aeval t p ≠ 0 := by
  classical
  have hK : Fintype.card K = Fintype.card F ^ (k + 1) := by
    rw [Module.card_eq_pow_finrank (K := F), hdim]
  obtain ⟨P, hP, hg⟩ := exists_large_eval_set (A := fun g (_ : Unit) => A g) hK
    (fun g hg he => (hA g hg).1 (congrFun he ())) (fun g hg _ => (hA g hg).2) hw hN
  let T := P.image Prod.fst
  refine ⟨T, ?_, ?_⟩
  · have hsub : P ⊆ T ×ˢ Finset.univ :=
      fun p hp => Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ _⟩
    have h := hP.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
    rw [Finset.card_product, Finset.card_univ, ← Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h Fintype.card_pos
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨?_, (hg p hp).2⟩
    intro g hgs he
    apply (hg p hp).1 g hgs
    simp [vectorEval, he]

end
end FunctionFieldLRC.Quadratic.LinearRange
