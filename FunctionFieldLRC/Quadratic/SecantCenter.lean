import FunctionFieldLRC.LinearProjection

/-!
# Selecting a centre with a dense neighbourhood and few failed triangles

The failure hypothesis only controls distinct endpoints. In the total
triple count we charge the diagonal separately and allow all six orders
of a failed triple. Comparing this cost to the sum of degrees produces
a single centre with both conclusions.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {ι : Type*}

def triBad (W : ι → ι → ι → Prop) (o f g : ι) : Prop :=
  W o f g ∨ W o g f ∨ W f o g ∨ W f g o ∨ W g o f ∨ W g f o

private def tripleMass (S : Finset ι) (a : ι → ι → ι → ℕ) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, a x y z

private theorem triple_swap (S : Finset ι) (a : ι → ι → ι → ℕ) :
    tripleMass S (fun x y z => a x z y) = tripleMass S a := by
  unfold tripleMass
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem triple_rotate (S : Finset ι) (a : ι → ι → ι → ℕ) :
    tripleMass S (fun x y z => a y z x) = tripleMass S a := by
  unfold tripleMass
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem triple_all (S : Finset ι) (a : ι → ι → ι → ℕ) :
    tripleMass S (fun x y z =>
      a x y z + a x z y + a y x z + a y z x + a z x y + a z y x) =
        6 * tripleMass S a := by
  have ho : tripleMass S (fun x y z => a z x y) = tripleMass S a :=
    (triple_rotate S (fun x y z => a y z x)).trans (triple_rotate S a)
  have hp : tripleMass S (fun x y z => a y x z) = tripleMass S a :=
    (triple_rotate S (fun x y z => a x z y)).trans (triple_swap S a)
  have hq : tripleMass S (fun x y z => a z y x) = tripleMass S a :=
    (triple_rotate S (fun x y z => a y x z)).trans hp
  have ha := triple_swap S a
  have hb := triple_rotate S a
  unfold tripleMass at *
  simp only [Finset.sum_add_distrib]
  rw [ha, hb, ho, hp, hq]
  ring

private theorem triple_charge (S : Finset ι) (W : ι → ι → ι → Prop)
    [∀ x f g, Decidable (W x f g)] (hp : 10 ^ 40 ≤ S.card)
    (hw : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      10 ^ 30 * (S.filter fun x => W x f g).card ≤ S.card) :
    10 ^ 30 * tripleMass S (fun x y z => if W x y z then 1 else 0) ≤ 2 * S.card^3 := by
  classical
  let a := fun x y z => if W x y z then 1 else 0
  have hrow (f) (hf : f ∈ S) :
      10 ^ 30 * (∑ g ∈ S, ∑ x ∈ S, a x f g) ≤ 2 * S.card^2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ g ∈ S, (S.card + if f = g then 10 ^ 30 * S.card else 0) := by
        refine Finset.sum_le_sum ?_
        intro g hg
        rw [show (∑ x ∈ S, a x f g) = (S.filter fun x => W x f g).card by
          simp only [a, Finset.card_filter]]
        by_cases he : f = g
        · rw [if_pos he]
          exact (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)).trans (Nat.le_add_left _ _)
        · rw [if_neg he, add_zero]
          exact hw _ hf _ hg he
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Finset.sum_ite_eq_of_mem S f _ hf]
        have := Nat.mul_le_mul_right S.card (by omega : 10^30 ≤ S.card)
        rw [sq]
        omega
  have he : tripleMass S a = tripleMass S (fun x y z => a z x y) :=
    ((triple_rotate S (fun x y z => a y z x)).trans (triple_rotate S a)).symm
  change 10 ^ 30 * tripleMass S a ≤ _
  rw [he, tripleMass, Finset.mul_sum]
  refine (Finset.sum_le_sum hrow).trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul]
  ring

open Classical in
theorem secant_triangles (S : Finset ι) (W : ι → ι → ι → Prop)
    [∀ x f g, Decidable (W x f g)] (hp : 10 ^ 40 ≤ S.card)
    (hw : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      10 ^ 30 * (S.filter fun x => W x f g).card ≤ S.card) :
    10 ^ 30 * (∑ o ∈ S, ((S ×ˢ S).filter fun z => triBad W o z.1 z.2).card) ≤
      12 * S.card ^ 3 := by
  classical
  let a := fun x y z => if W x y z then 1 else 0
  have h : (∑ o ∈ S, ((S ×ˢ S).filter fun z => triBad W o z.1 z.2).card) ≤
      6 * tripleMass S a := by
    rw [← triple_all]
    simp only [tripleMass, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
    unfold a
    by_cases h : triBad W x y z
    · rw [if_pos h]
      rcases h with h | h | h | h | h | h <;> rw [if_pos h] <;> omega
    · rw [if_neg h]
      exact Nat.zero_le _
  have hc := triple_charge S W hp hw
  change 10 ^ 30 * tripleMass S a ≤ _ at hc
  omega

open Classical in
theorem secant_center (S : Finset ι) (t : ι → ι → ℕ) {L : ℕ} (W : ι → ι → ι → Prop)
    [∀ x f g, Decidable (W x f g)] (hp : 10 ^ 40 ≤ S.card)
    (hden : S.card ^ 2 ≤ 40 * ((S ×ˢ S).filter fun z => 32 * L ≤ t z.1 z.2).card)
    (hw : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      10 ^ 30 * (S.filter fun x => W x f g).card ≤ S.card) :
    ∃ o ∈ S, S.card ≤ 100 * (S.filter fun f => 32 * L ≤ t o f).card ∧
      10 ^ 20 * ((S ×ˢ S).filter fun z => triBad W o z.1 z.2).card ≤ S.card ^ 2 := by
  classical
  let deg (o) := (S.filter fun f => 32 * L ≤ t o f).card
  let err (o) := ((S ×ˢ S).filter fun z => triBad W o z.1 z.2).card
  have herr : 10 ^ 30 * (∑ o ∈ S, err o) ≤ 12 * S.card ^ 3 := secant_triangles S W hp hw
  have hdeg : S.card ^ 2 ≤ 40 * (∑ o ∈ S, deg o) := by
    simpa only [deg, Finset.card_filter, Finset.sum_product] using hden
  by_contra! hn
  have hrow (o) (ho : o ∈ S) : 100 * (S.card * deg o) ≤ S.card ^ 2 + 10 ^ 22 * err o := by
    by_cases h : S.card ≤ 100 * deg o
    · have he : S.card ^ 2 < 10 ^ 20 * err o := hn o ho h
      have hd : S.card * deg o ≤ S.card ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
      omega
    · rw [mul_left_comm, sq]
      exact (Nat.mul_le_mul_left _ (le_of_not_ge h)).trans (Nat.le_add_right _ _)
  have hs := Finset.sum_le_sum hrow
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, smul_eq_mul, ← pow_succ'] at hs
  have he := Nat.mul_le_mul_left S.card hdeg
  rw [← pow_succ', mul_left_comm] at he
  rw [show 2 + 1 = 3 by rfl] at he hs
  have hh : 0 < S.card ^ 3 := pow_pos (by omega) _
  omega

end FunctionFieldLRC.Quadratic.LinearRange
