import FunctionFieldLRC.Quadratic.Rational
import FunctionFieldLRC.Quadratic.Loss
import FunctionFieldLRC.Quadratic.Survival
import FunctionFieldLRC.Quadratic.Path

/-!
# Capture by rational generators

We reduce Proposition 2 to two quantitative estimates on the original
cover. Both quantities, including the stopped-path comparison, are
expressed as finite sums. Neither estimate is declared as an axiom.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial Transition

variable {F : Type*} [Field F] {D k : ℕ} {S : Finset F[X]}

theorem represented_excluded (S : Finset F[X]) (v : List F[X]) (L : ℕ) :
    ∃ B : F[X] → F[X], RationalFamily (excluded L S v) v.get B L := by
  classical
  have h (f : F[X]) : ∃ b : F[X], f ∈ excluded L S v →
      b ≠ 0 ∧ b.natDegree ≤ L ∧ ∃ A : Fin v.length → F[X],
      (∀ i, (A i).natDegree ≤ L) ∧ b * f = ∑ i, v.get i * A i := by
    by_cases hf : f ∈ excluded L S v
    · obtain ⟨b, A, hb, hd, ha, he⟩ := (excluded_spec.mp hf).2.2
      exact ⟨b, fun _ => ⟨hb, hd, A, ha, by rw [he, mul_comm]⟩⟩
    exact ⟨0, fun h' => (hf h').elim⟩
  choose B hB using h
  exact ⟨B, fun f hf => hB f hf⟩

/-- The output in (3), keeping the rational coefficients and denominators. -/
def Captured (k : ℕ) (S : Finset F[X]) : Prop :=
  ∃ (v : List F[X]) (I : Finset F[X]) (B : F[X] → F[X]),
    v.length ≤ 2 * k ∧ (∀ f ∈ v, f ∈ S) ∧ I ⊆ S ∧ S.card ≤ 1000 * I.card ∧
    RationalFamily I v.get B (12 * k)

theorem small_exclusions (hn : ¬ Captured k S) (v : List F[X]) (hv : v.length ≤ 2 * k) :
    1000 * (excluded (12 * k) S v).card ≤ S.card := by
  by_contra! h
  have hpos : 0 < (excluded (12 * k) S v).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨B, hb⟩ := represented_excluded S v (12 * k)
  exact hn ⟨v, _, B, hv, (excluded_spec.mp hx).2.1, fun _ he => (excluded_spec.mp he).1,
    h.le, hb⟩

variable [Fintype F]

open Classical in
noncomputable def survivalMass (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) : ℝ :=
  let P := (rationalKernel D k S idx).P
  ∑ x ∈ Walk.good S P, Walk.mass S P (excluded (12 * k) S) (2 * k) [x] x

noncomputable def stoppedBound (q k N : ℕ) : ℝ :=
  let r := 600 * (k : ℝ) / q
  N * r ^ (2 * k) + N * (3 * (k : ℝ) / q) ^ (4 * k) *
    (∑ i ∈ Finset.range (2 * k), r ^ (i + 1))

theorem survivalMass_lower (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hs : S.card ≤ projectiveThreshold (Fintype.card F) k) (hq : 100000 ≤ Fintype.card F)
    {idx : F[X] → ℕ} (hi : Set.InjOn idx (S : Set F[X])) (hn : ¬ Captured k S)
    (hd : deletionCost D k S idx ≤ (S.card : ℝ) ^ 2 / 100) :
    ((S.card : ℝ) / 2) ^ (2 * k + 1) ≤ survivalMass D k S idx := by
  classical
  have hx : smallSingletons k S := fun f _ => small_exclusions hn [f] (by simp; omega)
  have hb := walkBounds_of_deletionCost hc hs hq hx hi hd
  apply hb.survival (ban := excluded (12 * k) S)
  intro v hv
  refine ⟨fun _ he => (excluded_spec.mp he).1, ?_⟩
  have h := small_exclusions hn v hv
  exact_mod_cast (show 20 * (excluded (12 * k) S v).card ≤ S.card by omega)

theorem stoppedBound_lt (hk : 1 ≤ k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F)
    (hs : S.card ≤ projectiveThreshold (Fintype.card F) k) :
    stoppedBound (Fintype.card F) k S.card < (1 / 2 : ℝ) ^ (2 * k + 1) := by
  have hq' : 100000000 * ((k : ℝ) + 1) ^ 2 ≤ Fintype.card F := by exact_mod_cast hq
  have hn : (S.card : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ k := by
    exact_mod_cast hs.trans (threshold_le_twice Fintype.one_lt_card k)
  exact survival_gap hk hq' (by positivity) hn (2 * k)

/-- The two remaining losses are displayed explicitly on the right. -/
theorem capture_or_excess (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hs : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F)
    {idx : F[X] → ℕ} (hi : Set.InjOn idx (S : Set F[X])) :
    Captured k S ∨ (S.card : ℝ) ^ 2 / 100 < deletionCost D k S idx ∨
      (S.card : ℝ) ^ (2 * k + 1) * stoppedBound (Fintype.card F) k S.card <
        survivalMass D k S idx := by
  by_cases hn : Captured k S
  · exact .inl hn
  right
  by_cases hd : deletionCost D k S idx ≤ (S.card : ℝ) ^ 2 / 100
  · right
    have hpos : (0 : ℝ) < S.card := by
      exact_mod_cast (Nat.zero_le _).trans_lt (Rank.power_lt_family_card_of_cover hk hc)
    apply lt_of_lt_of_le _ (survivalMass_lower hk hc hs (by nlinarith) hi hn hd)
    have hu := mul_lt_mul_of_pos_left (stoppedBound_lt hk hq hs)
      (pow_pos hpos (2 * k + 1))
    rwa [← mul_pow, mul_one_div] at hu
  exact .inl (lt_of_not_ge hd)

end FunctionFieldLRC.Quadratic
