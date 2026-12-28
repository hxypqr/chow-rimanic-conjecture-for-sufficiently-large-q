import FunctionFieldLRC.Quadratic.WeightedCapture
import FunctionFieldLRC.Quadratic.Budget

/-!
# Labels with small removal cost

Markov's inequality leaves at least 99 percent of the labels. For each
far pair of retained labels, both survive the original cleaning in at
least 98 percent of the samples hitting them simultaneously.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Transition Cleaning

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}
    {idx : F[X] → ℕ} {f g : F[X]}

def Cheap (k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) (f : F[X]) : Prop :=
  100 * removalWeightNum k f (dedup k S idx f) ≤ Fintype.card F ^ k

open Classical in
theorem many_cheap (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 120000 * k + 1 ≤ Fintype.card F) (idx : F[X] → ℕ) :
    99 * S.card ≤ 100 * (S.filter (Cheap k S idx)).card := by
  let q := Fintype.card F
  let W := fun f => removalWeightNum k f (dedup k S idx f)
  let B := S.filter fun f => ¬ Cheap k S idx f
  have hw : 10000 * (∑ f ∈ S, W f) ≤ S.card * q ^ k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q - 1 from Nat.sub_pos_of_lt Fintype.one_lt_card)
    calc
      _ = 10000 * ((∑ f ∈ S, W f) * (q - 1)) := mul_assoc _ _ _
      _ ≤ 10000 * (12 * k * q ^ k * q ^ k) :=
        Nat.mul_le_mul_left _ (weight_total_mul_le hc hN (pointwise_dedup hk hc.1 idx))
      _ = (120000 * k * q ^ k) * q ^ k := by ring
      _ ≤ ((q - 1) * S.card) * q ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by unfold q; omega)
          (Rank.power_le_family_card_of_cover hc))
      _ = _ := by ac_rfl
  have hbad : B.card * q ^ k ≤ 100 * ∑ f ∈ S, W f := by
    calc
      _ = ∑ _ ∈ B, q ^ k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ f ∈ B, 100 * W f := by
        refine Finset.sum_le_sum fun f hf => ?_
        exact le_of_not_ge (Finset.mem_filter.mp hf).2
      _ ≤ ∑ f ∈ S, 100 * W f := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hsmall : 100 * B.card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < q from Fintype.card_pos) k)
    rw [mul_assoc]
    omega
  have hpart : (S.filter (Cheap k S idx)).card + B.card = S.card :=
    Finset.card_filter_add_card_filter_not (Cheap k S idx)
  omega

theorem cheap_pair_survives (hd : FamilyInDegree D S)
    (hf : f ∈ S) (hg : g ∈ S) (hfar : far k f g)
    (hcf : Cheap k S idx f) (hcg : Cheap k S idx g) :
    98 * pairHits D k f g ≤ 100 * Nat.card {x : CoeffSpace F (D + k) //
      f ∈ survivors D k S idx (closePair k) x ∧ g ∈ survivors D k S idx (closePair k) x} := by
  have hj := witnesses_dedup hd k idx
  have he : Nat.card {x : CoeffSpace F (D + k) //
      f ∈ survivors D k S idx (closePair k) x ∧ g ∈ survivors D k S idx (closePair k) x} =
      survivingPairHits D k f g (dedup k S idx f) (dedup k S idx g) := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun x => ?_
    constructor
    · rintro ⟨hfx, hgx⟩
      have hx := (mem_hits.mp (survivors_subset hfx)).2
      have hy := (mem_hits.mp (survivors_subset hgx)).2
      exact ⟨⟨hx, hy⟩, (hj.survives hf x hx).mp hfx, (hj.survives hg x hy).mp hgx⟩
    · rintro ⟨⟨hx, hy⟩, hfx, hgx⟩
      exact ⟨(hj.survives hf x hx).mpr hfx, (hj.survives hg x hy).mpr hgx⟩
  rw [he]
  have h := survivingPairHits_lower (hd f hf).1 (hd f hf).2 (hd g hg).1 (hd g hg).2
    hfar.2.le (hj.near hd hf) (hj.near hd hg)
  unfold Cheap at hcf hcg
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := F)) k)
  linarith only [h, Nat.mul_le_mul_left (pairHits D k f g) hcf,
    Nat.mul_le_mul_left (pairHits D k f g) hcg]

end FunctionFieldLRC.Quadratic.LinearRange
