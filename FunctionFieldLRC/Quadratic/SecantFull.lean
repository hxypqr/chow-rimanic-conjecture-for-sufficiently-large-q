import FunctionFieldLRC.Quadratic.SecantAnyBad
import FunctionFieldLRC.Quadratic.SecantAnyCenter
import FunctionFieldLRC.Quadratic.SecantAnyStar
import FunctionFieldLRC.Quadratic.SecantAnyClosure
import FunctionFieldLRC.Quadratic.SecantUniform
import FunctionFieldLRC.Quadratic.SecantAdd
import FunctionFieldLRC.Quadratic.SecantBlock

/-!
# Section 5 at every positive density

This proof uses only the exterior secant bound and the incidence data.
In particular, it is independent of the marking and descent theorems.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
open Association Association.Law
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S I J : Finset F[X]}
    {x z f g : F[X]}

open Classical in
theorem short_lines_any {L R : ℕ} (hr : 1 ≤ R) (hS : Obstruction k D S) (hk : 2 ≤ k)
    (hq : 10 ^ 40 * R ^ 4 ≤ Fintype.card F) (hlin : 11000000 * k ≤ Fintype.card F)
    (hL : 10 ^ 48 * R ^ 4 ≤ L) :
    40 * R * ((S ×ˢ S).filter fun z => 32 * L ≤ (slopes S z.1 z.2).card).card <
      S.card ^ 2 := by
  classical
  have hr4 : R ≤ R ^ 4 := Nat.le_self_pow (by decide) _
  have hl : 10 ^ 48 ≤ L := by omega
  by_contra! hden
  have hm : ∀ f ∈ S, f.Monic := fun f hf => ((mem_standardCover F).mp (hS.monic hf)).1
  have hbound := uniform_secants (by omega) hS.cover hS.small hlin
  have hp : 10 ^ 40 * R ^ 4 ≤ S.card :=
    hq.trans ((Nat.le_self_pow (by omega : k ≠ 0) _).trans hS.large.le)
  let t := fun f g => (slopes S f g).card
  obtain ⟨o,_,hd,hb⟩ := secant_center_any S t (L := L) (ratioBad L S) hr hp hden
    (fun f hf g hg hfg => secant_bad_any hr hm hf hg hfg hL hbound hS.cover.1)
  obtain ⟨M,C,E,hM,hC,hn,ht,hE,he⟩ := secant_star_any S t o (triBad (ratioBad L S) o)
    (L := L) hr (by omega) (fun f _ g _ => tri_good (by omega)) hd (by omega) hb
  obtain ⟨hs,hclose⟩ := star_close_any hr hm hl hM hC hn ht hE he hb
  have hbig : 30000 * S.card < (star S C o).card := by
    have hmc := Nat.mul_le_mul_right C.card (by omega : 10 ^ 12 * R ≤ M)
    rw [mul_assoc] at hmc hn
    omega
  obtain ⟨B,_,hsub,hsize,hrep⟩ := secant_add
    (Finset.card_pos.mp (by omega : 0 < (star S C o).card)) hclose
  apply hS.small.not_ge
  refine secant_block hS.monic ?_ hrep hsub hsize hS.large.le hbig hbound
  intro a ha
  obtain ⟨f,hf,c,hc,rfl⟩ := mem_star.mp ha
  exact ⟨f,hC hf,c,(mem_slopes.mp hc).2.1,rfl⟩

open Classical in
/-- The distinct ordered pairs on lines containing more than K family points. -/
def longPairs (S : Finset F[X]) (K : ℕ) : Finset (F[X] × F[X]) :=
  (S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧
    K < (S.filter fun h => OnLine z.1 z.2 h ∨ h = z.1).card

universe u

/-- The length cutoff and field threshold may depend on ε alone. -/
theorem short_lines_epsilon (ε : ℝ) (hε : 0 < ε) :
    ∃ K q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (k D : ℕ) (S : Finset F[X]),
      Obstruction k D S → 2 ≤ k → q₀ ≤ Fintype.card F → 11000000 * k ≤ Fintype.card F →
      ((longPairs S K).card : ℝ) < ε * (S.card : ℝ) ^ 2 := by
  classical
  obtain ⟨R,hR⟩ := exists_nat_gt ε⁻¹
  have hr : 1 ≤ R := by exact_mod_cast (show (0 : ℝ) < R from (inv_pos.mpr hε).trans hR)
  let L := 10 ^ 48 * R ^ 4
  refine ⟨32 * L + 1, 10 ^ 40 * R ^ 4, ?_⟩
  intro F _ _ k D S hS hk hq hl
  have hm : ∀ f ∈ S, f.Monic := fun f hf => ((mem_standardCover F).mp (hS.monic hf)).1
  have hsub : longPairs S (32 * L + 1) ⊆
      (S ×ˢ S).filter fun z => 32 * L ≤ (slopes S z.1 z.2).card := by
    intro z hz
    obtain ⟨hz,hne,hh⟩ := Finset.mem_filter.mp hz
    obtain ⟨hf,hg⟩ := Finset.mem_product.mp hz
    rw [← slopes_card hm hf hg hne] at hh
    exact Finset.mem_filter.mpr ⟨hz,by omega⟩
  have hN := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
    (short_lines_any hr hS hk hq hl (le_refl L))
  have hB : R * (longPairs S (32 * L + 1)).card < S.card ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hN
  have hh : (R : ℝ) * (longPairs S (32 * L + 1)).card < (S.card : ℝ) ^ 2 := by
    exact_mod_cast hB
  have hi : 1 ≤ ε * R := by
    rw [← inv_mul_le_iff₀ hε, mul_one]
    exact hR.le
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hh hε)
  rw [← mul_assoc ε (R : ℝ)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hi
    (Nat.cast_nonneg (α := ℝ) (longPairs S (32 * L + 1)).card)

end
end FunctionFieldLRC.Quadratic.LinearRange
