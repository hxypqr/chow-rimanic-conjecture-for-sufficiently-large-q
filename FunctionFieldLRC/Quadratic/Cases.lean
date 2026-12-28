import FunctionFieldLRC.Quadratic.Saturation

/-!
# Two necessary alternatives for a counterexample

A small cover has a large rational part. After clearing frequent factors,
either the constant-denominator part forces many partial intersections,
or almost all speeds have positive denominators with no frequent prime.
The alternatives have not been excluded.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Module

universe u

variable {F : Type*} [Field F] {k D : ℕ} {S : Finset F[X]}

/-- The inner family has bounded total shift dimension and a quantitative
number of distinct outer partial intersections. -/
def ManyIntersections [Fintype F] (k : ℕ) (S : Finset F[X]) : Prop :=
  ∃ I ⊆ S, S.card ≤ 1000 * I.card ∧
    finrank F (shifts k I) ≤ 740004 * k ^ 2 ∧
    Fintype.card F ≤ 2000 * (partialOverlaps k I S).card

/-- Here the height is the actual degree of a nonconstant finite
denominator. Speeds carrying a remaining factor at infinity were discarded. -/
def Dispersed (k : ℕ) (S : Finset F[X]) : Prop :=
  ∃ J ⊆ S, 9979 * S.card ≤ 10000 * J.card ∧
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → F[X]) (w : ι → ℕ)
      (M : F[X]) (E : F[X] → F[X]),
      Fintype.card ι ≤ 2 * k ∧ M ≠ 0 ∧ M.natDegree ≤ 370000 * k ∧
      (∑ i, (w i + 370038 * k)) ≤ 740078 * k ^ 2 ∧
      (∀ f ∈ J, E f ≠ 0 ∧ 1 ≤ (E f).natDegree ∧ (E f).natDegree ≤ 37 * k ∧
        ∃ A : ι → F[X], (∀ i, (A i).natDegree ≤ w i + 370000 * k + (E f).natDegree) ∧
          E f * (M * f) = ∑ i, b i * A i) ∧
      ∀ P : F[X], Irreducible P → 9000 * (denomIndices J E P).card < J.card

private theorem collapse_constant {ι : Type*} [Fintype ι] {b A : ι → F[X]} {w : ι → ℕ}
    {E y : F[X]} (he : E ≠ 0) (hd : E.natDegree = 0)
    (ha : ∀ i, (A i).natDegree ≤ w i) (hy : E * y = ∑ i, b i * A i) :
    ∃ C : ι → F[X], (∀ i, (C i).natDegree ≤ w i) ∧ y = ∑ i, b i * C i := by
  have hu := isUnit_iff_degree_eq_zero.mpr ((degree_eq_natDegree he).trans (by simp [hd]))
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hu
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have hcD := congrArg natDegree hc
  rw [natDegree_mul he hc0, natDegree_one] at hcD
  refine ⟨fun i => A i * c, fun i => natDegree_mul_le.trans (by have := ha i; omega), ?_⟩
  simp only [← mul_assoc, ← Finset.sum_mul, ← hy]
  rw [mul_right_comm, hc, one_mul]

variable [Fintype F]

theorem counterexample_cases (hk : 2 ≤ k) (hS : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F) :
    ManyIntersections k S ∨ Dispersed k S := by
  classical
  obtain ⟨v, hv, _, _, hU, hdec⟩ := thin_blocks (by omega) hS hN.le hq
  let U := excluded (37 * k) S v
  have hus : U ⊆ S := fun _ h => (excluded_spec.mp h).1
  have huc : U.card ≤ S.card := Finset.card_le_card hus
  change 999 * S.card ≤ 1000 * U.card at hU
  obtain ⟨ι, fi, b, w, _, _, _, hw, hcard, M, s, E, e, hm, hms, hs, hE, hp, hinf⟩ :=
    hdec (370001 * k)
  have hwidth : (∑ i, (w i + (370001 * k + 1))) ≤ 740004 * k ^ 2 :=
    hw.trans ((Nat.mul_le_mul_right _ hv).trans (by nlinarith))
  have hsm : s ≤ 370000 * k := by omega
  let I := U.filter (fun f => e f = 0)
  have his : I ⊆ S := (Finset.filter_subset _ _).trans hus
  by_cases hi : S.card ≤ 1000 * I.card
  · left
    have hrep : Represented I b (fun i => w i + s) := by
      refine ⟨M, hm, fun f hf => ?_⟩
      obtain ⟨hu, hzero⟩ := Finset.mem_filter.mp hf
      obtain ⟨he, hdeg, _, A, ha, heq⟩ := hE f hu
      rw [hzero] at hdeg ha
      exact collapse_constant he (Nat.eq_zero_of_le_zero hdeg) ha heq
    have hdim : finrank F (shifts k I) ≤ 740004 * k ^ 2 :=
      (hrep.dimension k).trans ((Finset.sum_le_sum (fun _ _ => by omega)).trans hwidth)
    exact ⟨I, his, hi, hdim, many_partial_overlaps hS hN hk (by nlinarith) (by nlinarith)
      his hi (by nlinarith)⟩
  right
  let T := U.filter (fun f => (E f).natDegree < e f)
  change 10000 * T.card < U.card at hinf
  let J := U \ (I ∪ T)
  have hju : J ⊆ U := Finset.sdiff_subset
  have hjs := hju.trans hus
  have hcc : U.card ≤ J.card + (I.card + T.card) := by
    have hsub : I ∪ T ⊆ U :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact (Finset.card_sdiff_add_card_eq_card hsub).symm.le.trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  have hj : 9979 * S.card ≤ 10000 * J.card := by omega
  refine ⟨J, hjs, hj, ι, fi, b, w, M, E, hcard.trans hv, hm, hms.trans hsm, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, (w i + (370001 * k + 1) + 37 * k) :=
        Finset.sum_le_sum (fun _ _ => by omega)
      _ = (∑ i, (w i + (370001 * k + 1))) + Fintype.card ι * (37 * k) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ _ := by have := hcard.trans hv; nlinarith
  · intro f hf
    obtain ⟨hfu, hn⟩ := Finset.mem_sdiff.mp hf
    have h0 : e f ≠ 0 := fun he =>
      hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfu, he⟩))
    have h₁ : ¬ (E f).natDegree < e f := fun he =>
      hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfu, he⟩))
    obtain ⟨he, hd, ha, A, hA, heq⟩ := hE f hfu
    exact ⟨he, by omega, hd.trans ha, A, fun i => by have := hA i; omega, heq⟩
  · intro P hP
    have hsub : denomIndices J E P ⊆ denomIndices U E P :=
      fun _ hh => Finset.mem_filter.mpr ⟨hju (Finset.mem_filter.mp hh).1,
        (Finset.mem_filter.mp hh).2⟩
    have hpc : 10000 * (denomIndices U E P).card < U.card := hp P hP
    have := Finset.card_le_card hsub
    omega

end FunctionFieldLRC.Quadratic
