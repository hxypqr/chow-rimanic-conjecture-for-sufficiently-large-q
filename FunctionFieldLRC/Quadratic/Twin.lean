import FunctionFieldLRC.Quadratic.BlockIntersection
import FunctionFieldLRC.Quadratic.Pair

/-!
# Two uniform extensions of a common restriction

Pairs are counted without denominators. Each first coordinate has exactly
`size W` choices for the second one. Conditioning the first coordinate to
kill V makes the second coordinate uniform on the annihilator of W ∩ V.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial BlockIntersection Module

variable {F : Type*} [Field F] {n : ℕ}

noncomputable def size (W : Submodule F (CoeffSpace F n)) : ℕ :=
  Nat.card {x // kills W x}

noncomputable def joint (W : Submodule F (CoeffSpace F n))
    (A B : CoeffSpace F n → Prop) : ℕ :=
  Nat.card {p : CoeffSpace F n × CoeffSpace F n //
    agrees W p.1 p.2 ∧ A p.1 ∧ B p.2}

theorem agrees_swap {W : Submodule F (CoeffSpace F n)} {x y : CoeffSpace F n}
    (h : agrees W x y) : agrees W y x :=
  agrees_iff.mpr fun p hp => ((agrees_iff.mp h) p hp).symm

theorem joint_swap (W : Submodule F (CoeffSpace F n))
    (A B : CoeffSpace F n → Prop) : joint W A B = joint W B A := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.prodComm _ _)
  exact fun _ => ⟨fun h => ⟨agrees_swap h.1, h.2.2, h.2.1⟩,
    fun h => ⟨agrees_swap h.1, h.2.2, h.2.1⟩⟩

theorem joint_mono [Finite F] (W : Submodule F (CoeffSpace F n))
    {A A' B B' : CoeffSpace F n → Prop}
    (ha : ∀ x, A x → A' x) (hb : ∀ x, B x → B' x) :
    joint W A B ≤ joint W A' B' := by
  refine Nat.card_le_card_of_injective
    (fun p => ⟨p.val, p.property.1, ha _ p.property.2.1, hb _ p.property.2.2⟩) ?_
  intro x y h
  have e := congrArg Subtype.val h
  exact Subtype.ext e

open Classical in
theorem joint_filter [Fintype F] (W : Submodule F (CoeffSpace F n)) (A B : CoeffSpace F n → Prop) :
    joint W A B = (Finset.univ.filter (fun p : CoeffSpace F n × CoeffSpace F n =>
      agrees W p.1 p.2 ∧ A p.1 ∧ B p.2)).card := by
  classical
  rw [joint, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem joint_disjoint_sum [Finite F] {ι : Type*} (W : Submodule F (CoeffSpace F n))
    (A : CoeffSpace F n → Prop) (s : Finset ι) (B : ι → CoeffSpace F n → Prop)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, B i x → ¬ B j x) :
    (∑ i ∈ s, joint W A (B i)) = joint W A (fun x => ∃ i ∈ s, B i x) := by
  classical
  letI := Fintype.ofFinite F
  let T := fun i => Finset.univ.filter (fun p : CoeffSpace F n × CoeffSpace F n =>
    agrees W p.1 p.2 ∧ A p.1 ∧ B i p.2)
  have h : (s : Set ι).PairwiseDisjoint T := by
    intro i hi j hj hn
    refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
    exact hd i hi j hj hn p.2 (Finset.mem_filter.mp hpi).2.2.2
      (Finset.mem_filter.mp hpj).2.2.2
  simp_rw [joint_filter]
  rw [← Finset.card_biUnion h]
  congr 1
  ext p
  simp only [Finset.mem_biUnion, T, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, he, ha, hb⟩ => ⟨he, ha, i, hi, hb⟩,
    fun ⟨he, ha, i, hi, hb⟩ => ⟨i, hi, he, ha, hb⟩⟩

theorem joint_kills [Finite F] (W V : Submodule F (CoeffSpace F n)) (B : CoeffSpace F n → Prop) :
    joint W (kills V) B = size (W ⊔ V) * Nat.card {x // kills (W ⊓ V) x ∧ B x} := by
  classical
  letI := Fintype.ofFinite F
  let Y := {y // kills (W ⊓ V) y ∧ B y}
  let X (y : Y) := {x // agrees W y.val x ∧ kills V x}
  let e : {p : CoeffSpace F n × CoeffSpace F n //
      agrees W p.1 p.2 ∧ kills V p.1 ∧ B p.2} ≃ Σ y : Y, X y :=
    { toFun := fun p =>
        ⟨⟨p.val.2, compatible_iff.mpr ⟨p.val.1, agrees_swap p.property.1, p.property.2.1⟩,
          p.property.2.2⟩, ⟨p.val.1, agrees_swap p.property.1, p.property.2.1⟩⟩
      invFun := fun p => ⟨(p.2.val, p.1.val), agrees_swap p.2.property.1, p.2.property.2,
        p.1.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h (y : Y) : Nat.card (X y) = size (W ⊔ V) := joint_card y.property.1
  rw [joint, Nat.card_congr e, Nat.card_sigma]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_comm, Nat.card_eq_fintype_card]

theorem joint_univ_right [Finite F] (W : Submodule F (CoeffSpace F n))
    (A : CoeffSpace F n → Prop) :
    joint W A (fun _ => True) = size W * Nat.card {x // A x} := by
  have ht : (fun _ : CoeffSpace F n => True) = kills (⊥ : Submodule F (CoeffSpace F n)) := by
    ext x
    simp [kills]
  rw [ht, joint_swap, joint_kills, sup_bot_eq, inf_bot_eq, ← ht]
  simp

theorem agrees_trans {W : Submodule F (CoeffSpace F n)} {x y z : CoeffSpace F n}
    (h : agrees W x y) (h' : agrees W y z) : agrees W x z :=
  agrees_iff.mpr fun p hp => ((agrees_iff.mp h') p hp).trans ((agrees_iff.mp h) p hp)

/-- First sample a restriction uniformly, then choose both extensions
independently. Each compatible pair is counted once for every element
of the fiber representing its restriction. -/
theorem joint_moment [Fintype F] (W : Submodule F (CoeffSpace F n))
    (A B : CoeffSpace F n → Prop) :
    (∑ y : CoeffSpace F n, Nat.card {x // agrees W y x ∧ A x} *
        Nat.card {x // agrees W y x ∧ B x}) = size W * joint W A B := by
  classical
  let E := fun p : CoeffSpace F n × CoeffSpace F n =>
    agrees W p.1 p.2 ∧ A p.1 ∧ B p.2
  calc
    _ = ∑ y : CoeffSpace F n, ∑ p : CoeffSpace F n × CoeffSpace F n,
          if E p ∧ agrees W p.1 y then 1 else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter,
        Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h : E (x, z) ∧ agrees W x y ↔ (agrees W y x ∧ A x) ∧ (agrees W y z ∧ B z) :=
        ⟨fun ⟨⟨h₁, ha, hb⟩, h₂⟩ =>
          ⟨⟨agrees_swap h₂, ha⟩, agrees_trans (agrees_swap h₂) h₁, hb⟩,
         fun ⟨⟨h₁, ha⟩, h₂, hb⟩ =>
          ⟨⟨agrees_trans (agrees_swap h₁) h₂, ha, hb⟩, agrees_swap h₁⟩⟩
      simp only [h, ite_and, ite_mul, one_mul, zero_mul]
    _ = _ := by
      rw [Finset.sum_comm, joint_filter, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      change (∑ y, if E p ∧ agrees W p.1 y then 1 else 0) = size W * (if E p then 1 else 0)
      by_cases hp : E p
      · simp only [hp, true_and, if_true, mul_one]
        rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, agrees_card]
        rfl
      · simp [hp]

variable [Fintype F]

theorem size_factor (W V : Submodule F (CoeffSpace F n)) :
    size (W ⊔ V) * size (W ⊓ V) * Fintype.card F ^ finrank F V =
      size W * Fintype.card F ^ n := by
  have hi : finrank F ↥(W ⊓ V) ≤ finrank F V := Submodule.finrank_mono inf_le_right
  let q := Fintype.card F
  calc
    _ = size (W ⊔ V) * size (W ⊓ V) *
        q ^ (finrank F V - finrank F ↥(W ⊓ V) + finrank F ↥(W ⊓ V)) := by
      rw [Nat.sub_add_cancel hi]
    _ = (size (W ⊔ V) * q ^ (finrank F V - finrank F ↥(W ⊓ V))) *
          (size (W ⊓ V) * q ^ finrank F ↥(W ⊓ V)) := by rw [pow_add]; ac_rfl
    _ = _ := by unfold size q; rw [kills_sup_conditional, kills_card_mul]

theorem joint_independent (W V U : Submodule F (CoeffSpace F n))
    (h : W ⊓ V ⊓ U = ⊥) :
    joint W (kills V) (kills U) * Fintype.card F ^ (finrank F V + finrank F U) =
      size W * Fintype.card F ^ n := by
  have he : Nat.card {x // kills (W ⊓ V) x ∧ kills U x} = size (W ⊓ V ⊔ U) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => (kills_sup _ _ x).symm)
  rw [joint_kills, he, pow_add, mul_comm (_ ^ finrank F V), mul_assoc, ← mul_assoc
    (size (W ⊓ V ⊔ U))]
  have hi : size (W ⊓ V ⊔ U) * Fintype.card F ^ finrank F U = size (W ⊓ V) :=
    kills_sup_independent _ _ h
  rw [hi, ← mul_assoc, size_factor]

end FunctionFieldLRC.Quadratic.LinearRange
