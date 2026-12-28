import FunctionFieldLRC.Quadratic.MarkWaste
import FunctionFieldLRC.Quadratic.MarkAssemble

/-!
# Reduction to the sum over positive small degrees

The density cap and the energy minimization are internal. The one
remaining hypothesis here concerns a sum over the typical neighbors
of a single center. The sum has no unknown transition weights.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Removal MarkRow
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J : ℕ} {S G Y : Finset F[X]}
    {x y f : F[X]} {w : CoeffSpace F (D + k)}

universe u

def smallSum (k J : ℕ) (f : F[X]) (Y : Finset F[X]) : ℝ :=
  ∑ x ∈ Y, ∑ y ∈ Y, lowCharge k J f x y

def SmallRelationStep (A : ℕ) : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F] (k D N J : ℕ) (S C G : Finset F[X])
    (ν : F[X] → ℝ) (b : ℝ) (f : F[X]),
    2 ≤ J → J ≤ k → 2048 * k < D → D ≤ 2000000 * k ^ 2 →
    10 ^ 60 ≤ Fintype.card F → A * k ≤ Fintype.card F →
    Fintype.card F ^ k ≤ N → N ≤ projectiveThreshold (Fintype.card F) k →
    Screened D k N S → TypicalFamily D k S C G ν b → f ∈ G →
    smallSum k J f (markNeighbors D k S C G ν b f) ≤
      (A : ℝ) * (1 + (D : ℝ) / (Fintype.card F : ℝ)) * S.card

def markCost (A : ℕ) := 10 ^ 60 + A + 16 * (10 ^ 51 + A) ^ 4

theorem marking_at {A N : ℕ} {C : Finset F[X]} {ν : F[X] → ℝ} {b : ℝ}
    (hs : Screened D k N S) (ht : TypicalFamily D k S C G ν b)
    (hJ : 2 ≤ J) (hjk : J ≤ k) (hd : 2048 * k < D) (hD' : D ≤ Fintype.card F ^ 2)
    (hl : 10 ^ 20 * k ≤ Fintype.card F)
    (hN : N < projectiveThreshold (Fintype.card F) k)
    (h : ∀ f ∈ G, smallSum k J f (markNeighbors D k S C G ν b f) ≤
      (A : ℝ) * (1 + (D : ℝ) / (Fintype.card F : ℝ)) * S.card) :
    ∃ B : ℝ, 1 ≤ B ∧ 16 * B ^ 4 ≤ (markCost A : ℝ) ∧
      ∃ G H L, Marks B b D k J S G H L := by
  classical
  let q := Fintype.card F
  let B := (10 : ℝ) ^ 51 + A
  have hB : 10 ^ 14 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) A]
  have hba : 16 * B ^ 4 ≤ (markCost A : ℝ) := by
    unfold B
    exact_mod_cast (show 16 * (10 ^ 51 + A) ^ 4 ≤ markCost A from Nat.le_add_left ..)
  refine ⟨B,by linarith,hba,G,_,_,marks_of_waste hs ht hJ hjk hd hD'
    (by omega) hB ?_⟩
  intro f hf
  let Y := markNeighbors D k S C G ν b f
  have hY : Y ⊆ S := fun x hx => (mem_markNeighbors.mp hx).2.1
  have hfull := (ht.typical f hf).full
  have hsmall := h f hf
  rw [live_waste _ hY]
  refine (mark_waste_sum hJ hjk (by omega) (by omega) (by omega) hs.near.degree
    hs.distinct (ht.core (ht.centers hf)) hfull hY
    (hs.near.card.trans (hN.le.trans (threshold_le_twice (by omega) k)))
    (fun x hx => (mem_markNeighbors.mp hx).2.2.short)
    (fun x hx => marked_upper hfull (mem_markNeighbors.mp hx).2.2 hJ hjk
      (by omega) (by omega))).trans ?_
  refine (add_le_add (le_refl _) hsmall).trans ?_
  unfold B
  have hnn : 0 ≤ (D : ℝ) / (q : ℝ) * S.card := by positivity
  unfold q at hnn
  linarith only [hnn]

theorem marking_of_small {A : ℕ} (h : SmallRelationStep.{u} A) :
    MarkingStep.{u} (markCost A) := by
  classical
  intro F _ _ k D N J S b hk hd hD _ hlin hn hN hs _ hcore hJ hjk _ _ hb hbq
  let q := Fintype.card F
  have hc : 10 ^ 60 + A ≤ markCost A := Nat.le_add_right ..
  have hl := (Nat.mul_le_mul_right k hc).trans hlin
  rw [add_mul] at hl
  have hq : 10 ^ 60 ≤ q := le_trans
    (Nat.le_mul_of_pos_right _ (by omega : 0 < k)) (by omega)
  have hD' : D ≤ Fintype.card F ^ 2 := by
    have hp := Nat.pow_le_pow_left (show 2000 * k ≤ q by omega) 2
    unfold q at hp
    rw [mul_pow] at hp
    omega
  obtain ⟨C,G,ν,ht⟩ := mark_typical hs hcore hq hD' hb hbq hn hN.le
  exact marking_at hs ht hJ hjk hd hD' (by omega) hN
    (h F k D N J S C G ν b · hJ hjk hd hD hq (by omega) hn hN.le hs ht)

theorem linear_of_small {A : ℕ} (h : SmallRelationStep.{u} A) : LinearThreshold.{u} :=
  linear_of_marking (by unfold markCost; omega) (marking_of_small h)

theorem slope_of_small {A : ℕ} (h : SmallRelationStep.{u} A) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ),
      1 ≤ k → (k : ℝ) ≤ c * (Fintype.card F : ℝ) →
        coveringNumber F k = projectiveThreshold (Fintype.card F) k :=
  linear_iff_real_slope.mp (linear_of_small h)

end
end FunctionFieldLRC.Quadratic.LinearRange
