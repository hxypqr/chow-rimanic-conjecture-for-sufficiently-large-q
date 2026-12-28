import FunctionFieldLRC.Quadratic.Width
import FunctionFieldLRC.Quadratic.Obstruction

/-!
# The unrestricted quadratic target and its finite obstruction

QuadraticThreshold is the statement to be proved. This module proves an
equivalent reduction to families in a finite window for each q and k.
It does not assume or declare the nonexistence of these families.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial Compression Module

universe u

/-- A single constant precedes both the field and the order. -/
def QuadraticThreshold : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ),
    1 ≤ k → C * (k + 1) ^ 2 ≤ Fintype.card F →
      coveringNumber F k = projectiveThreshold (Fintype.card F) k

variable {F : Type*} [Field F] [Fintype F] {k D : ℕ} {S : Finset F[X]}

/-- Necessary conditions involving only finite objects at a fixed q and k. -/
structure Obstruction (k D : ℕ) (S : Finset F[X]) : Prop where
  monic : S ⊆ standardCover F D
  cover : IsCoveringFamily D k S
  large : Fintype.card F ^ k < S.card
  small : S.card < projectiveThreshold (Fintype.card F) k
  degree_lower : Fintype.card F ≤ D + 1
  degree_upper : D < (k - 1) * familyRank S
  window : D < (k - 1) * (projectiveThreshold (Fintype.card F) k - 1)
  full : shifts (k - 1) S = degreeLT F (D + (k - 1))
  witness : ∀ f ∈ S, ∃ x : CoeffSpace F (D + k), InKernel D k f x ∧
    ∀ g ∈ S, InKernel D k g x → g = f
  total : Fintype.card F ^ (k + 1) ≤ (∑ f ∈ S, f.natDegree) +
    projectiveThreshold (Fintype.card F) (k - 1) * (k - 1)
  modulus : ∀ P : F[X], P.Monic → P.natDegree = k + 1 →
    ∃ f ∈ S, ∃ g ∈ degreeLT F k, g ≠ 0 ∧ P ∣ g * f
  prime : ∀ P : F[X], P.Monic → Irreducible P →
    k ≤ P.natDegree → P.natDegree ≤ k + 1 → ∃ f ∈ S, P ∣ f

theorem exists_obstruction (hk : 2 ≤ k) (hs : k ≤ Fintype.card F + 1)
    (hne : coveringNumber F k ≠ projectiveThreshold (Fintype.card F) k) :
    ∃ (D : ℕ) (S : Finset F[X]), Obstruction k D S := by
  obtain ⟨D, S, hm, hmon⟩ := exists_minimal F k
  have hl : S.card < projectiveThreshold (Fintype.card F) k := by
    rw [hm.card]
    exact lt_of_le_of_ne (coveringNumber_le_projectiveThreshold F k) hne
  have hd : Fintype.card F ≤ D + 1 := by
    by_contra! hh
    exact hl.not_ge (lower_of_degree hm.cover (by omega) hs (by omega))
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  refine ⟨D, S, ?_, hm.cover, Rank.power_lt_family_card_of_cover (by omega) hm.cover, hl,
    hd, hm.degree_lt_rank hk, ?_, hm.full_shifts hk (by omega), hm.private_witness, ?_,
    fun _ hp hp' => hits_every_modulus hm.cover hl hp hp',
    fun _ hp hi h₁ h₂ => hits_every_prime hm.cover hl hp hi h₁ h₂⟩
  · exact fun f hf => (mem_standardCover F).mpr ⟨hmon f hf, (hm.cover.1 f hf).2⟩
  · exact (hm.degree_lt_card hk).trans_le (Nat.mul_le_mul_left _ (by omega))
  · exact le_of_not_gt fun ht => hl.not_ge (lower_of_total_degree hm.cover ht)

theorem exact_iff_no_obstruction (F : Type*) [Field F] [Fintype F]
    (hk : 2 ≤ k) (hs : k ≤ Fintype.card F + 1) :
    coveringNumber F k = projectiveThreshold (Fintype.card F) k ↔
    ¬ ∃ (D : ℕ) (S : Finset F[X]), Obstruction k D S := by
  constructor
  · rintro he ⟨D, S, h⟩
    exact h.small.not_ge ((coveringNumber_eq_iff F k).mp he D S h.cover)
  · exact fun h => Classical.byContradiction fun hn => h (exists_obstruction hk hs hn)

theorem Obstruction.width {m : ℕ} {b : Fin m → F[X]} {w : Fin m → ℕ}
    (h : Obstruction k D S) (hr : Represented S b w) :
    D + (k - 1) ≤ ∑ i, (w i + (k - 1)) := by
  have hu := hr.dimension (k - 1)
  rwa [h.full, dim_degreeLT] at hu

theorem quadratic_iff_no_obstruction :
    QuadraticThreshold.{u} ↔
    ∃ C : ℕ, 0 < C ∧ ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ),
      2 ≤ k → C * (k + 1) ^ 2 ≤ Fintype.card F →
      ¬ ∃ (D : ℕ) (S : Finset F[X]), Obstruction k D S := by
  have hs (q k C : ℕ) (hc : 0 < C) (hq : C * (k + 1) ^ 2 ≤ q) : k ≤ q + 1 := by
    have h := (Nat.le_mul_of_pos_left _ hc).trans hq
    nlinarith
  constructor
  · rintro ⟨C, hc, h⟩
    exact ⟨C, hc, fun F _ _ k hk hq =>
      (exact_iff_no_obstruction F hk (hs _ k C hc hq)).mp (h F k (by omega) hq)⟩
  · rintro ⟨C, hc, h⟩
    refine ⟨C, hc, ?_⟩
    intro F _ _ k hk hq
    by_cases h1 : k = 1
    · subst k
      rw [coveringNumber_one]
      simp [projectiveThreshold, Finset.sum_range_succ, add_comm]
    have h2 : 2 ≤ k := by omega
    exact (exact_iff_no_obstruction F h2 (hs _ k C hc hq)).mpr (h F k h2 hq)

end FunctionFieldLRC.Quadratic
