import FunctionFieldLRC.Quadratic.Twin
import FunctionFieldLRC.Quadratic.First
import FunctionFieldLRC.Quadratic.Interlock
import FunctionFieldLRC.Quadratic.ExtensionUnion

/-!
# Paying for dependent pairs with the ordinary excess

Take two uniform extensions of one restriction. For a fixed first speed g,
the second extension has to annihilate the intersection with the restriction
space. Intersections with earlier speeds transfer to a union of extension
events controlled by the ordinary deletion event of g.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Module Rank Cleaning Removal BlockIntersection Numerator
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {S J : Finset F[X]} {idx : F[X] → ℕ} {W : Submodule F F[X]} {g h : F[X]}

abbrev baseSpace (D k : ℕ) (W : Submodule F F[X]) := coeffSubspace (D + k) W

theorem joint_independent_le (hg : g ≠ 0) (hdg : g.natDegree ≤ D)
    (hh : h ≠ 0) (hdh : h.natDegree ≤ D) (hn : ¬ meets k W g h) :
    joint (baseSpace D k W) (first D k J idx g) (first D k J idx h) * Fintype.card F ^ k ≤
      size (baseSpace D k W) * Fintype.card F ^ D := by
  have he := joint_independent (baseSpace D k W) (shiftBlock D k g) (shiftBlock D k h)
    (independent_of_not_meets hg hdg hh hdh hn)
  rw [finrank_shiftBlock hg hdg, finrank_shiftBlock hh hdh, pow_add, pow_add,
    ← mul_assoc, ← mul_assoc] at he
  have he' := Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos k) he
  apply le_trans _ he'.le
  apply Nat.mul_le_mul_right
  exact joint_mono _ (fun x hx => (inKernel_iff_kills x).mp (first_hit hx))
    (fun x hx => (inKernel_iff_kills x).mp (first_hit hx))


private theorem card_imp {α : Type*} [Finite α] {A B : α → Prop}
    (h : ∀ x, A x → B x) : Nat.card {x // A x} ≤ Nat.card {x // B x} :=
  Nat.card_le_card_of_injective (fun x => ⟨x.val, h x.val x.property⟩)
    (fun _ _ he => Subtype.ext (congrArg (fun y : {x // B x} => y.val) he))

theorem joint_diagonal_le (hg : g ≠ 0) (hdg : g.natDegree ≤ D)
    (hk : 0 < k) (hw : Outside k W g) :
    joint (baseSpace D k W) (first D k J idx g) (first D k J idx g) * Fintype.card F ^ k ≤
      size (baseSpace D k W) * Fintype.card F ^ D * Fintype.card F ^ (k - 1) := by
  let U := baseSpace D k W
  let V := shiftBlock D k g
  let m := finrank F ↥(U ⊓ V)
  let q := Fintype.card F
  have hm : m < k := (block_rank hg hdg k W).trans_lt (hw.dim_lt hg hk)
  have hs : size (U ⊔ V) * q ^ (k - m) = size U := by
    have ht := kills_sup_conditional U V
    rw [show finrank F V = k from finrank_shiftBlock hg hdg] at ht
    exact ht
  have h0 : joint U (first D k J idx g) (first D k J idx g) ≤ size (U ⊔ V) * q ^ D := by
    apply le_trans (joint_mono (A' := kills V) (B' := InKernel D k g) U
      (fun x hx => (inKernel_iff_kills x).mp (first_hit hx)) (fun _ hx => first_hit hx))
    rw [joint_kills]
    apply Nat.mul_le_mul_left
    exact (card_imp (fun _ hx => hx.2)).trans (inKernel_card (k := k) hg hdg).le
  apply le_trans (Nat.mul_le_mul_right (q ^ k) h0)
  calc
    _ = size (U ⊔ V) * q ^ (k - m) * q ^ D * q ^ m := by
      rw [show q ^ k = q ^ (k - m) * q ^ m by rw [← pow_add, Nat.sub_add_cancel hm.le]]
      ac_rfl
    _ ≤ _ := by
      rw [hs]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (by omega))

open scoped Classical in
def badMass (D k : ℕ) (W : Submodule F F[X]) (J : Finset F[X]) (idx : F[X] → ℕ)
    (g h : F[X]) : ℕ :=
  if idx h < idx g ∧ meets k W g h then
    joint (baseSpace D k W) (first D k J idx g) (first D k J idx h) else 0

/-- Earlier dependent partners are charged as a union, once per speed. -/
theorem badMass_row (hJ : FamilyInDegree D J)
    (hi : Set.InjOn idx (J : Set F[X])) (hg : g ∈ J) (hw : Outside k W g) :
    ∑ h ∈ J, badMass D k W J idx g h ≤
      size (baseSpace D k W) * (deletionEvent D k J idx (fun _ _ => True) g).card := by
  classical
  let U := baseSpace D k W
  let V := shiftBlock D k g
  let A := before k W J idx g
  have hf : ∑ h ∈ J, badMass D k W J idx g h =
      ∑ h ∈ A, joint U (first D k J idx g) (first D k J idx h) := by
    unfold A before
    rw [Finset.sum_filter]
    rfl
  rw [hf]
  obtain ⟨hg0, hdg⟩ := hJ g hg
  rcases hw with he | ⟨b, B, _, hb, hB, hd, he⟩
  · have hA : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro h hh
      exact (mem_before.mp hh).2.2 (by rw [he, bot_inf_eq])
    simp [hA]
  have hp : ∀ h ∈ A, pairHeight g h < k ∧
      ∀ x : CoeffSpace F (D + k), event (g * B) (k - b) x → InKernel D k h x →
        event (center g h * B) (k - b + pairHeight g h) x := by
    intro h hh
    obtain ⟨hhJ, _, hn⟩ := mem_before.mp hh
    obtain ⟨hh0, hdh⟩ := hJ h hhJ
    exact interlock hg0 hdg hh0 hdh hB hd hb (by rw [← he]; exact hn)
  have hsize : size (U ⊔ V) * Fintype.card F ^ b = size U := by
    have ht := kills_sup_conditional (coeffSubspace (D + k) W) (shiftBlock D k g)
    rw [finrank_shiftBlock hg0 hdg, block_rank hg0 hdg k W, he,
      finrank_polynomialBlock (mul_ne_zero hg0 hB), Nat.sub_sub_self hb.le] at ht
    exact ht
  rw [joint_disjoint_sum U _ A (first D k J idx)
    (fun _ _ _ _ hne _ hx hy => first_disjoint hi hne hx hy)]
  apply le_trans (joint_mono (A' := kills V) (B' := hitSome D k A) U
    (fun x hx => (inKernel_iff_kills x).mp (first_hit hx))
    (fun _ ⟨h, hh, hx⟩ => ⟨h, hh, first_hit hx⟩))
  rw [joint_kills, ← show size U = size (baseSpace D k W) from rfl, ← hsize, mul_assoc]
  apply Nat.mul_le_mul_left
  have hu := extension_union (J := A) hg0 hdg hB hd hb (by
    intro h hh
    obtain ⟨hh0, hdh⟩ := hJ _ (mem_before.mp hh).1
    exact ⟨hh0, hdh, (hp h hh).1⟩)
  refine le_trans (le_trans ?_ hu.le) (Nat.mul_le_mul_left _ ?_)
  · apply card_imp
    rintro x ⟨hx, h, hh, hx'⟩
    have hx0 := (base_event hg0 hdg he).mp hx
    exact ⟨hx0, h, hh, (hp h hh).2 x hx0 hx'⟩
  · let T := deletionEvent D k J idx (fun _ _ => True) g
    have hcard : Nat.card {x // x ∈ T} = T.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    apply le_trans _ hcard.le
    apply card_imp
    rintro x ⟨hx, h, hh, hx'⟩
    obtain ⟨hhJ, hlt, _⟩ := mem_before.mp hh
    exact mem_deletionEvent.mpr ⟨mem_hits.mpr ⟨hg, hx⟩, h, mem_hits.mpr ⟨hhJ, hx'⟩, hlt, trivial⟩

end
end FunctionFieldLRC.Quadratic.LinearRange
