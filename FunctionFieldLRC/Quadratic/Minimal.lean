import FunctionFieldLRC.Quadratic.Avoidance
import FunctionFieldLRC.Quadratic.Modulus
import FunctionFieldLRC.Quadratic.Minimum

/-!
# Unrestricted-degree reductions for the quadratic threshold

We minimize cardinality over the Laurent time problem first, then minimize
the degree among all families of that cardinality.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial Compression

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}

theorem lower_of_rank (hc : IsCoveringFamily D k S) (hk : 2 ≤ k)
    (hsize : k ≤ Fintype.card F + 1)
    (hr : (k - 1) * familyRank S < Fintype.card F) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  obtain ⟨D', T, hD, ht, hcard⟩ := compress_cover hk hc
  exact (lower_of_degree ht (by omega) hsize (by omega)).trans hcard

/-- The quadratic scale suffices for any family of rank at most a(k+1). -/
theorem lower_of_linear_rank (hc : IsCoveringFamily D k S) (hk : 2 ≤ k)
    {a : ℕ} (ha : 1 ≤ a) (hq : a * (k + 1) ^ 2 ≤ Fintype.card F)
    (hr : familyRank S ≤ a * (k + 1)) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  have hsq : (k + 1) ^ 2 ≤ Fintype.card F := (Nat.le_mul_of_pos_left _ ha).trans hq
  apply lower_of_rank hc hk (by nlinarith)
  calc
    _ ≤ (k - 1) * (a * (k + 1)) := Nat.mul_le_mul_left _ hr
    _ < (k + 1) * (a * (k + 1)) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = a * (k + 1) ^ 2 := by ring
    _ ≤ _ := hq

structure MinimalCover (D k : ℕ) (S : Finset F[X]) : Prop where
  cover : IsCoveringFamily D k S
  card : S.card = coveringNumber F k
  least : ∀ {E : ℕ} {T : Finset F[X]}, IsCoveringFamily E k T → T.card ≤ S.card → D ≤ E

theorem exists_minimal (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    ∃ (D : ℕ) (S : Finset F[X]), MinimalCover D k S ∧ IsMonicFamily S := by
  classical
  have h := coveringNumber_attained_finite F k
  obtain ⟨S, hc, hn⟩ := Nat.find_spec h
  have ht := normalizeFamily_cover hc
  have he : (normalizeFamily S).card = coveringNumber F k :=
    le_antisymm ((normalizeFamily_card_le S).trans hn.le) (coveringNumber_le_card_of_cover ht)
  refine ⟨Nat.find h, normalizeFamily S, ⟨ht, he, ?_⟩, normalizeFamily_isMonic hc⟩
  intro E T hT hcard
  exact Nat.find_min' h ⟨T, hT, le_antisymm (hcard.trans he.le)
    (coveringNumber_le_card_of_cover hT)⟩

theorem MinimalCover.degree_lt_rank (hm : MinimalCover D k S) (hk : 2 ≤ k) :
    D < (k - 1) * familyRank S := by
  obtain ⟨E, T, hb, hc, hn⟩ := compress_cover hk hm.cover
  exact (hm.least hc hn).trans_lt hb

theorem MinimalCover.degree_lt_card (hm : MinimalCover D k S) (hk : 2 ≤ k) :
    D < (k - 1) * S.card :=
  (hm.degree_lt_rank hk).trans_le
    (Nat.mul_le_mul_left _ (finrank_span_finset_le_card (R := F) S))

/-- Every speed has a witness that it alone hits. -/
theorem MinimalCover.private_witness (hm : MinimalCover D k S) (f : F[X]) (hf : f ∈ S) :
    ∃ x : CoeffSpace F (D + k), InKernel D k f x ∧
      ∀ g ∈ S, InKernel D k g x → g = f := by
  classical
  by_contra! hb
  have hc : IsCoveringFamily D k (S.erase f) := by
    refine ⟨fun g hg => hm.cover.1 g (Finset.mem_of_mem_erase hg), ?_⟩
    intro x
    obtain ⟨g, hg, hx⟩ := hm.cover.2 x
    by_cases he : g = f
    · subst g
      obtain ⟨p, hp, hx', hn⟩ := hb x hx
      exact ⟨p, Finset.mem_erase.mpr ⟨hn, hp⟩, hx'⟩
    exact ⟨g, Finset.mem_erase.mpr ⟨he, hg⟩, hx⟩
  exact (Finset.card_erase_lt_of_mem hf).not_ge (hm.card.trans_le
    (coveringNumber_le_card_of_cover hc))

/-- Any failure of equality already occurs inside an explicit finite search window. -/
theorem exact_iff_finite_window (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 2 ≤ k) :
    coveringNumber F k = projectiveThreshold (Fintype.card F) k ↔
    ∀ D < (k - 1) * (projectiveThreshold (Fintype.card F) k - 1),
      ∀ S : Finset F[X], S ⊆ standardCover F D → IsCoveringFamily D k S →
        projectiveThreshold (Fintype.card F) k ≤ S.card := by
  constructor
  · intro he D _ S _ hS
    exact (coveringNumber_eq_iff F k).mp he D S hS
  intro h
  obtain ⟨D, S, hm, hmon⟩ := exists_minimal F k
  apply le_antisymm (coveringNumber_le_projectiveThreshold F k)
  rw [← hm.card]
  by_contra! hn
  have hb := (hm.degree_lt_card hk).trans_le
    (Nat.mul_le_mul_left (k - 1)
      (show S.card ≤ projectiveThreshold (Fintype.card F) k - 1 by omega))
  exact hn.not_ge (h D hb S (fun f hf => (mem_standardCover F).mpr
    ⟨hmon f hf, (hm.cover.1 f hf).2⟩) hm.cover)

end FunctionFieldLRC.Quadratic
