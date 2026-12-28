import FunctionFieldLRC.Quadratic.Walk
import FunctionFieldLRC.Quadratic.Transition

/-!
# Low-degree rational directions

A tuple is recorded with its most recent generator first. We use ordinary
polynomials of degree at most L, which parametrise homogeneous forms of
degree L after setting Y to one.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial
variable {F : Type*} [Field F]

def Through (L : ℕ) (v : List F[X]) : Prop :=
  ∀ A : Fin v.length → F[X], (∀ i, (A i).natDegree ≤ L) →
    (∑ i, v.get i * A i) = 0 → ∀ i, A i = 0

def InDirections (L : ℕ) (v : List F[X]) (f : F[X]) : Prop :=
  ∃ (B : F[X]) (A : Fin v.length → F[X]), B ≠ 0 ∧ B.natDegree ≤ L ∧
    (∀ i, (A i).natDegree ≤ L) ∧ (∑ i, v.get i * A i) = f * B

variable {L : ℕ} {v : List F[X]} {f : F[X]}

theorem through_nil (L : ℕ) : Through (F := F) L [] := by
  intro _ _ _ i
  exact Fin.elim0 i

theorem Through.cons (hv : Through L v) (hf : ¬ InDirections L v f) :
    Through L (f :: v) := by
  intro A ha he
  change (∑ i : Fin (v.length + 1), (f :: v).get i * A i) = 0 at he
  rw [Fin.sum_univ_succ] at he
  change f * A 0 + (∑ i : Fin v.length, v.get i * A i.succ) = 0 at he
  have h0 : A 0 = 0 := by
    by_contra hn
    refine hf ⟨-A 0, fun i => A i.succ, neg_ne_zero.mpr hn, ?_, fun i => ha _, ?_⟩
    · rw [natDegree_neg]
      exact ha _
    · rw [mul_neg]
      exact eq_neg_of_add_eq_zero_right he
  rw [h0, mul_zero, zero_add] at he
  exact Fin.cases h0 (hv (fun i => A i.succ) (fun i => ha _) he)

theorem through_one (L : ℕ) (hf : f ≠ 0) : Through L [f] := by
  apply (through_nil L).cons
  rintro ⟨B, A, hb, _, _, he⟩
  apply mul_ne_zero hf hb
  rw [← he]
  exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

/-- Cross multiplication at the stopping threshold fixes every coordinate
of the rational direction of an endpoint. -/
theorem Through.unique_ratio {d : ℕ} (hv : Through L v) (hd : d + d ≤ L)
    {A C : Fin v.length → F[X]} {B E : F[X]}
    (ha : ∀ i, (A i).natDegree ≤ d) (hc : ∀ i, (C i).natDegree ≤ d)
    (hb : B.natDegree ≤ d) (he : E.natDegree ≤ d)
    (h₁ : (∑ i, v.get i * A i) = f * B) (h₂ : (∑ i, v.get i * C i) = f * E) :
    ∀ i, A i * E = C i * B := by
  have hsum : (∑ i, v.get i * (A i * E - C i * B)) = 0 := by
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, h₁, h₂]
    ring
  have hdeg (i : Fin v.length) : (A i * E - C i * B).natDegree ≤ L := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans ((Nat.add_le_add (ha i) he).trans hd))
      (natDegree_mul_le.trans ((Nat.add_le_add (hc i) hb).trans hd))
  exact fun i => sub_eq_zero.mp (hv _ hdeg hsum i)

/-- The adaptive exclusion only matters on actual histories in S. -/
noncomputable def excluded (L : ℕ) (S : Finset F[X]) (v : List F[X]) : Finset F[X] := by
  classical
  exact S.filter fun f => (∀ g ∈ v, g ∈ S) ∧ InDirections L v f

theorem excluded_spec {S : Finset F[X]} :
    f ∈ excluded L S v ↔ f ∈ S ∧ (∀ g ∈ v, g ∈ S) ∧ InDirections L v f := by
  classical
  exact Finset.mem_filter

theorem fresh_preserves [DecidableEq F[X]] {S : Finset F[X]}
    (hv : Through L v) (hs : ∀ g ∈ v, g ∈ S) (hf : f ∈ S \ excluded L S v) :
    Through L (f :: v) ∧ ∀ g ∈ f :: v, g ∈ S := by
  obtain ⟨hf, hn⟩ := Finset.mem_sdiff.mp hf
  refine ⟨hv.cons (fun hh => hn (excluded_spec.mpr ⟨hf, hs, hh⟩)), ?_⟩
  simpa using And.intro hf hs

namespace Transition

variable [Fintype F] {D k : ℕ} (A : Transition F D k)

theorem walk_bounds (hd : FamilyInDegree D A.S) (hi : Set.InjOn A.idx (A.S : Set F[X]))
    (hl : 20 * (∑ f ∈ A.S, ∑ g ∈ A.S, (1 - A.row f g)) ≤ (A.S.card : ℝ) ^ 2) :
    Walk.Bounds A.S A.P := by
  refine ⟨fun x _ g _ u _ => A.P_nonneg x g u,
    fun _ hx _ hg => A.row_le_one hd hx hg,
    fun _ hx _ hu => A.column_le_one hd hi hx hu, ?_⟩
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, row, Walk.row] using hl

open Classical in
/-- The survival inequality, after summing over the independently
chosen generators. Its normalization is obtained by dividing by N^(m+1). -/
theorem rational_survival {m : ℕ}
    (hd : FamilyInDegree D A.S) (hi : Set.InjOn A.idx (A.S : Set F[X]))
    (hl : 20 * (∑ f ∈ A.S, ∑ g ∈ A.S, (1 - A.row f g)) ≤ (A.S.card : ℝ) ^ 2)
    (hc : ∀ v : List F[X], v.length ≤ m → (∀ g ∈ v, g ∈ A.S) →
      1000 * (excluded L A.S v).card ≤ A.S.card) :
    ((A.S.card : ℝ) / 2) ^ (m + 1) ≤ ∑ x ∈ Walk.good A.S A.P,
      Walk.mass A.S A.P (excluded L A.S) m [x] x := by
  apply (A.walk_bounds hd hi hl).survival
  intro l hlen
  refine ⟨fun _ hx => (excluded_spec.mp hx).1, ?_⟩
  by_cases h : ∀ g ∈ l, g ∈ A.S
  · have hx := hc l hlen h
    exact_mod_cast (show 20 * (excluded L A.S l).card ≤ A.S.card by omega)
  · have hem : excluded L A.S l = ∅ := by
      exact Finset.eq_empty_of_forall_notMem fun _ hx => h (excluded_spec.mp hx).2.1
    simp [hem]

end Transition
end FunctionFieldLRC.Quadratic
