import FunctionFieldLRC.Quadratic.Upper
import FunctionFieldLRC.Quadratic.Projection

/-!
# Avoiding bad evaluation points

Testing monic polynomials of degree below k is enough to ensure
that 1, t, ..., t^(k - 1) are linearly independent.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial
noncomputable section

variable {F : Type*} [Field F]

theorem threshold_mul {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    projectiveThreshold q k * (q - 1) + 1 = q ^ (k + 1) := by
  have h := geom_sum_mul_add (q - 1) (k + 1)
  rw [Nat.sub_add_cancel hq] at h
  exact h

theorem threshold_succ (q k : ℕ) :
    projectiveThreshold q (k + 1) = projectiveThreshold q k * q + 1 := by
  unfold projectiveThreshold
  simpa [Finset.sum_mul, pow_succ] using
    (Finset.sum_range_succ' (fun i : ℕ => q ^ i) (k + 1))

open Classical in
def badRoots (K : Type*) [Field K] [Algebra F K] (S : Finset F[X]) : Finset K :=
  S.biUnion (fun f => (f.aroots K).toFinset)

theorem card_badRoots (K : Type*) [Field K] [Algebra F K] (S : Finset F[X]) :
    (badRoots K S).card ≤ ∑ f ∈ S, f.natDegree := by
  classical
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
  intro f _
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' (f.map (algebraMap F K))).trans natDegree_map_le)

theorem eval_ne_of_avoids {K : Type*} [Field K] [Algebra F K] {S : Finset F[X]}
    {t : K} (h : t ∉ badRoots K S) {f : F[X]} (hf : f ∈ S) (hne : f ≠ 0) :
    aeval t f ≠ 0 := by
  classical
  intro he
  exact h (Finset.mem_biUnion.mpr ⟨f, hf,
    Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hne, he⟩)⟩)

theorem sum_degree_bound {d : ℕ} {S : Finset F[X]} (h : ∀ f ∈ S, f.natDegree ≤ d) :
    ∑ f ∈ S, f.natDegree ≤ S.card * d := by
  simpa using (Finset.sum_le_sum (s := S) (g := fun _ => d) h)

variable [Fintype F]

theorem low_eval_ne {K : Type*} [Field K] [Algebra F K] {t : K} {k : ℕ}
    (h : t ∉ badRoots K (standardCover F (k - 1))) (g : F[X])
    (hg : g ∈ degreeLT F k) (hne : g ≠ 0) : aeval t g ≠ 0 := by
  have hd := (natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp hg)
  have hm := monic_mul_leadingCoeff_inv hne
  have he : g * C g.leadingCoeff⁻¹ ∈ standardCover F (k - 1) :=
    (mem_standardCover F).mpr ⟨hm, (natDegree_mul_C_le g _).trans (by omega)⟩
  intro heval
  apply eval_ne_of_avoids h he hm.ne_zero
  rw [map_mul, heval, zero_mul]

theorem exists_eval (K : Type*) [Field K] [Fintype K] [Algebra F K]
    {k : ℕ} {S : Finset F[X]} (hne : ∀ f ∈ S, f ≠ 0)
    (hb : (∑ f ∈ S, f.natDegree) + projectiveThreshold (Fintype.card F) (k - 1) * (k - 1) <
       Fintype.card K) :
    ∃ t : K, (∀ f ∈ S, aeval t f ≠ 0) ∧
      ∀ g : F[X], g ∈ degreeLT F k → g ≠ 0 → aeval t g ≠ 0 := by
  classical
  let A := standardCover F (k - 1)
  have hA : (badRoots K A).card ≤ projectiveThreshold (Fintype.card F) (k - 1) * (k - 1) := by
    have h := sum_degree_bound (d := k - 1) (S := A)
      (fun _ hf => ((mem_standardCover F).mp hf).2)
    rw [show A.card = _ from card_standardCover F (k - 1)] at h
    exact (card_badRoots K A).trans h
  have hlt : (badRoots K S ∪ badRoots K A).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    exact (Finset.card_union_le _ _).trans_lt
      ((Nat.add_le_add (card_badRoots K S) hA).trans_lt hb)
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_union, not_or] at ht
  exact ⟨t, fun f hf => eval_ne_of_avoids ht.1 hf (hne f hf), low_eval_ne ht.2⟩

theorem root_budget {q k D n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hsize : k ≤ q + 1) (hD : D + 2 ≤ q)
    (hn : n ≤ projectiveThreshold q k) :
    n * D + projectiveThreshold q (k - 1) * (k - 1) < q^(k + 1) := by
  have hsmall : projectiveThreshold q (k - 1) * (k - 1) ≤ projectiveThreshold q k := by
    have hx := threshold_succ q (k - 1)
    rw [Nat.sub_add_cancel hk] at hx
    exact (Nat.mul_le_mul_left _ (show k - 1 ≤ q by omega)).trans (by omega)
  calc
    _ ≤ projectiveThreshold q k * D + projectiveThreshold q k :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hn) hsmall
    _ = projectiveThreshold q k * (D + 1) := by rw [Nat.mul_succ]
    _ ≤ projectiveThreshold q k * (q - 1) := Nat.mul_le_mul_left _ (by omega)
    _ < q^(k + 1) := by rw [← threshold_mul (by omega : 1 ≤ q) k]; omega

theorem lower_of_total_degree {D k : ℕ} {S : Finset F[X]} (hc : IsCoveringFamily D k S)
    (hb : (∑ f ∈ S, f.natDegree) + projectiveThreshold (Fintype.card F) (k - 1) * (k - 1)
       < Fintype.card F ^ (k + 1)) : projectiveThreshold (Fintype.card F) k ≤ S.card := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  let K := FiniteField.Extension F (ringChar F) (k + 1)
  letI : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = Fintype.card F ^ (k + 1) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact FiniteField.natCard_extension F (ringChar F) (k + 1)
  rw [← hK] at hb
  obtain ⟨t, ht, hlow⟩ := exists_eval K (k := k) (S := S) (fun f hf => (hc.1 f hf).1) hb
  exact projectiveThreshold_le_of_eval hc t
    (FiniteField.finrank_extension F (ringChar F) (k + 1)) ht hlow

theorem lower_of_degree {D k : ℕ} {S : Finset F[X]} (hc : IsCoveringFamily D k S)
    (hk : 1 ≤ k) (hsize : k ≤ Fintype.card F + 1) (hD : D + 2 ≤ Fintype.card F) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  by_contra! hn
  apply hn.not_ge
  apply lower_of_total_degree hc
  exact (Nat.add_le_add_right (sum_degree_bound (S := S) (d := D)
    (fun f hf => (hc.1 f hf).2)) _).trans_lt (root_budget (by omega) hk hsize hD hn.le)

end
end FunctionFieldLRC.Quadratic
