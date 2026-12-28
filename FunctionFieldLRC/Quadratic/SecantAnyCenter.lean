import FunctionFieldLRC.Quadratic.SecantCenter

/-!
# Selecting a centre at inverse density R

Allow both the density and the triangle error bound to vary with R.
The diagonal contribution is absorbed by the size hypothesis. Choosing
a high-degree centre costs one power of R in the final error bound.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {ι : Type*}

private def scaledTripleMass (S : Finset ι) (a : ι → ι → ι → ℕ) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, a x y z

private theorem scaled_triple_swap (S : Finset ι) (a : ι → ι → ι → ℕ) :
    scaledTripleMass S (fun x y z => a x z y) = scaledTripleMass S a := by
  unfold scaledTripleMass
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem scaled_triple_rotate (S : Finset ι) (a : ι → ι → ι → ℕ) :
    scaledTripleMass S (fun x y z => a y z x) = scaledTripleMass S a := by
  unfold scaledTripleMass
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem scaled_triple_all (S : Finset ι) (a : ι → ι → ι → ℕ) :
    scaledTripleMass S (fun x y z =>
      a x y z + a x z y + a y x z + a y z x + a z x y + a z y x) =
        6 * scaledTripleMass S a := by
  have ho : scaledTripleMass S (fun x y z => a z x y) = scaledTripleMass S a :=
    (scaled_triple_rotate S (fun x y z => a y z x)).trans (scaled_triple_rotate S a)
  have hp : scaledTripleMass S (fun x y z => a y x z) = scaledTripleMass S a :=
    (scaled_triple_rotate S (fun x y z => a x z y)).trans (scaled_triple_swap S a)
  have hq : scaledTripleMass S (fun x y z => a z y x) = scaledTripleMass S a :=
    (scaled_triple_rotate S (fun x y z => a y x z)).trans hp
  have ha := scaled_triple_swap S a
  have hb := scaled_triple_rotate S a
  unfold scaledTripleMass at *
  simp only [Finset.sum_add_distrib]
  rw [ha, hb, ho, hp, hq]
  ring

private theorem scaled_triple_charge (S : Finset ι) (W : ι → ι → ι → Prop)
    [∀ x f g, Decidable (W x f g)] {R : ℕ}
    (hp : 10 ^ 40 * R ^ 4 ≤ S.card)
    (hw : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      10 ^ 30 * R ^ 4 * (S.filter fun x => W x f g).card ≤ S.card) :
    10 ^ 30 * R ^ 4 * scaledTripleMass S (fun x y z => if W x y z then 1 else 0) ≤
      2 * S.card ^ 3 := by
  classical
  let a := fun x y z => if W x y z then 1 else 0
  have hrow (f) (hf : f ∈ S) :
      10 ^ 30 * R ^ 4 * (∑ g ∈ S, ∑ x ∈ S, a x f g) ≤ 2 * S.card^2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ g ∈ S, (S.card + if f = g then 10 ^ 30 * R ^ 4 * S.card else 0) := by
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
        have hp' : 10 ^ 30 * R ^ 4 ≤ S.card :=
          (Nat.mul_le_mul_right _ (by norm_num : 10 ^ 30 ≤ 10 ^ 40)).trans hp
        linarith only [Nat.mul_le_mul_right S.card hp']
  have he : scaledTripleMass S a = scaledTripleMass S (fun x y z => a z x y) :=
    ((scaled_triple_rotate S (fun x y z => a y z x)).trans (scaled_triple_rotate S a)).symm
  change 10 ^ 30 * R ^ 4 * scaledTripleMass S a ≤ _
  rw [he, scaledTripleMass, Finset.mul_sum]
  refine (Finset.sum_le_sum hrow).trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul]
  ring

open Classical in
theorem secant_triangles_any (S : Finset ι) (W : ι → ι → ι → Prop)
    [∀ x f g, Decidable (W x f g)] {R : ℕ}
    (hp : 10 ^ 40 * R ^ 4 ≤ S.card)
    (hw : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      10 ^ 30 * R ^ 4 * (S.filter fun x => W x f g).card ≤ S.card) :
    10 ^ 30 * R ^ 4 * (∑ o ∈ S, ((S ×ˢ S).filter fun z => triBad W o z.1 z.2).card) ≤
      12 * S.card ^ 3 := by
  classical
  let a := fun x y z => if W x y z then 1 else 0
  have h : (∑ o ∈ S, ((S ×ˢ S).filter fun z => triBad W o z.1 z.2).card) ≤
      6 * scaledTripleMass S a := by
    rw [← scaled_triple_all]
    simp only [scaledTripleMass, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
    unfold a
    by_cases h : triBad W x y z
    · rw [if_pos h]
      rcases h with h | h | h | h | h | h <;> rw [if_pos h] <;> omega
    · rw [if_neg h]
      exact Nat.zero_le _
  have hc := scaled_triple_charge S W hp hw
  change 10 ^ 30 * R ^ 4 * scaledTripleMass S a ≤ _ at hc
  linarith only [hc, Nat.mul_le_mul_left (10 ^ 30 * R ^ 4) h]

open Classical in
theorem secant_center_any (S : Finset ι) (t : ι → ι → ℕ) {L : ℕ} (W : ι → ι → ι → Prop)
    [∀ x f g, Decidable (W x f g)] {R : ℕ} (hr : 1 ≤ R)
    (hp : 10 ^ 40 * R ^ 4 ≤ S.card)
    (hden : S.card ^ 2 ≤ 40 * R * ((S ×ˢ S).filter fun z => 32 * L ≤ t z.1 z.2).card)
    (hw : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      10 ^ 30 * R ^ 4 * (S.filter fun x => W x f g).card ≤ S.card) :
    ∃ o ∈ S, S.card ≤ 100 * R * (S.filter fun f => 32 * L ≤ t o f).card ∧
      10 ^ 20 * R ^ 3 * ((S ×ˢ S).filter fun z => triBad W o z.1 z.2).card ≤ S.card ^ 2 := by
  classical
  let deg (o) := (S.filter fun f => 32 * L ≤ t o f).card
  let err (o) := ((S ×ˢ S).filter fun z => triBad W o z.1 z.2).card
  have herr : 10 ^ 30 * R ^ 4 * (∑ o ∈ S, err o) ≤ 12 * S.card ^ 3 :=
    secant_triangles_any S W hp hw
  have hdeg : S.card ^ 2 ≤ 40 * R * (∑ o ∈ S, deg o) := by
    simpa only [deg, Finset.card_filter, Finset.sum_product] using hden
  by_contra! hn
  have hrow (o) (ho : o ∈ S) :
      100 * R * (S.card * deg o) ≤ S.card ^ 2 + 10 ^ 22 * R ^ 4 * err o := by
    by_cases h : S.card ≤ 100 * R * deg o
    · have he : S.card ^ 2 < 10 ^ 20 * R ^ 3 * err o := hn o ho h
      have hd : S.card * deg o ≤ S.card ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
      have hh := Nat.mul_le_mul_left (100 * R) (hd.trans he.le)
      exact hh.trans ((show 100 * R * (10 ^ 20 * R ^ 3 * err o) =
        10 ^ 22 * R ^ 4 * err o by ring).le.trans (Nat.le_add_left _ _))
    · rw [mul_left_comm, sq]
      exact (Nat.mul_le_mul_left _ (le_of_not_ge h)).trans (Nat.le_add_right _ _)
  have hs := Finset.sum_le_sum hrow
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, smul_eq_mul, ← pow_succ'] at hs
  have he := Nat.mul_le_mul_left S.card hdeg
  rw [← pow_succ', mul_left_comm] at he
  rw [show 2 + 1 = 3 by rfl] at he hs
  have hh : 0 < S.card ^ 3 := pow_pos ((show 0 < 10 ^ 40 * R ^ 4 by positivity).trans_le hp) _
  linarith only [hs, he, herr, hh]

end FunctionFieldLRC.Quadratic.LinearRange

