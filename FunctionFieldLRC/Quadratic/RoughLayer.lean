import FunctionFieldLRC.Quadratic.RoughPrimes

/-!
# Monic polynomials with a lower bound on prime degrees

The constant polynomial one belongs to every roughness class. There
are no other members below the prescribed minimum prime degree.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {J r : ℕ} {p : F[X]}

open Classical in
def roughLayer (F : Type*) [Field F] [Fintype F] (J r : ℕ) : Finset F[X] :=
  (monicLayer F r).filter fun p => ∀ a : F[X], Irreducible a → a ∣ p → J ≤ a.natDegree

@[simp] theorem mem_roughLayer :
    p ∈ roughLayer F J r ↔ p.Monic ∧ p.natDegree = r ∧
      ∀ a : F[X], Irreducible a → a ∣ p → J ≤ a.natDegree := by
  classical
  rw [roughLayer, Finset.mem_filter, mem_monicLayer, and_assoc]

theorem roughLayer_zero (F : Type*) [Field F] [Fintype F] (J : ℕ) :
    (roughLayer F J 0).card = 1 := by
  classical
  have h : (1 : F[X]) ∈ roughLayer F J 0 := by
    refine mem_roughLayer.mpr ⟨monic_one, natDegree_one, fun a ha h => ?_⟩
    exact (ha.not_isUnit (isUnit_of_dvd_one h)).elim
  have hu := Finset.card_le_card (show roughLayer F J 0 ⊆ monicLayer F 0 from
    Finset.filter_subset _ _)
  rw [card_monicLayer, pow_zero] at hu
  exact le_antisymm hu (Finset.card_pos.mpr ⟨_, h⟩)

theorem roughLayer_small (F : Type*) [Field F] [Fintype F] {J r : ℕ}
    (hr : 0 < r) (hJ : r < J) : (roughLayer F J r).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨hm, hd, h⟩ := mem_roughLayer.mp hf
  have hn : ¬IsUnit f := fun hu => hr.ne (hd.symm.trans (natDegree_eq_zero_of_isUnit hu)).symm
  obtain ⟨a, ha, haf⟩ := WfDvdMonoid.exists_irreducible_factor hn hm.ne_zero
  exact hJ.not_ge ((h a ha haf).trans ((natDegree_le_of_dvd haf hm.ne_zero).trans_eq hd))

end
end FunctionFieldLRC.Quadratic.LinearRange
