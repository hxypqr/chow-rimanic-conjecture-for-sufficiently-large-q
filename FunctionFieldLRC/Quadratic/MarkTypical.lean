import FunctionFieldLRC.Quadratic.MarkStatistic
import FunctionFieldLRC.Quadratic.MarkSelector

/-!
# Typical centers and their short neighbors

We optimize the cubic energy on a short-edge core. The same distribution
controls how often centers share cubic and higher factors with any fixed
neighbor. The final selection uses cardinality for the neighbors and
the capped distribution for the centers.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Removal

variable {F : Type*} [Field F] [Fintype F] {D k N : ℕ}
  {S C G : Finset F[X]} {ν : F[X] → ℝ} {b : ℝ}

/-- Typical centers have a controlled cubic count in addition to the
bounds on degree, linear and quadratic factors, weight and double hits. -/
structure TypicalCenter (D k : ℕ) (S C : Finset F[X]) (ν : F[X] → ℝ)
    (b : ℝ) (f : F[X]) : Prop extends TypicalBase D k S b f where
  cubic : (markOmega 3 f : ℝ) ≤ 10 ^ 14 * markTotal S C ν 3

structure TypicalNeighbor (D k : ℕ) (S C : Finset F[X]) (ν : F[X] → ℝ)
    (b : ℝ) (f x : F[X]) : Prop extends TypicalBase D k S b x where
  short : shortEdge (10 ^ 48) D k S f x
  energy : markSquare S C ν 3 ≤ markMoment S C ν 3 x
  cubic : (markOmega 3 (center f x) : ℝ) ≤ 10 ^ 14 * markMoment S C ν 3 x
  high : (markOmega 4 (center f x) : ℝ) ≤ 10 ^ 14 * markMoment S C ν 4 x

open Classical in
structure TypicalFamily (D k : ℕ) (S C G : Finset F[X]) (ν : F[X] → ℝ) (b : ℝ) : Prop where
  core : C ⊆ S
  centers : G ⊆ C
  many : S.card ≤ 100000 * G.card
  nonneg : ∀ f, 0 ≤ ν f
  total : ∑ f ∈ C, ν f = 1
  cap : ∀ f ∈ C, ν f * S.card ≤ 10000
  energy : (markTotal S C ν 3) ^ 2 ≤ (Fintype.card F : ℝ) ^ 3 * markSquare S C ν 3
  typical : ∀ f ∈ G, TypicalCenter D k S C ν b f
  neighbors : ∀ f ∈ G,
    S.card ≤ 20 * (C.filter (TypicalNeighbor D k S C ν b f)).card

open Classical in
theorem TypicalFamily.neighbors_in_family (h : TypicalFamily D k S C G ν b)
    {f : F[X]} (hf : f ∈ G) :
    S.card ≤ 20 * (S.filter (TypicalNeighbor D k S C ν b f)).card :=
  (h.neighbors f hf).trans (Nat.mul_le_mul_left _
    (Finset.card_le_card (Finset.filter_subset_filter _ h.core)))

omit [Fintype F] in
private theorem mark_shared_loss (hn : ∀ f ∈ S, f ≠ 0) (hc : C ⊆ S)
    (hν : ∀ f, 0 ≤ ν f) (x : F[X]) (hx : x ∈ C) :
    markLoss C ν (fun f =>
      (markOmega 3 (center f x) : ℝ) ≤ 10 ^ 14 * markMoment S C ν 3 x ∧
      (markOmega 4 (center f x) : ℝ) ≤ 10 ^ 14 * markMoment S C ν 4 x) ≤ 1 / 10000 := by
  have hm (d : ℕ) := markLoss_mean C ν (fun f => (markOmega d (center f x) : ℝ)) _
    hν (by intros; positivity) (markMoment_eq hn hc ν d (hc hx))
  refine (markLoss_and C ν _ _ hν).trans ?_
  exact (add_le_add (hm 3) (hm 4)).trans (by norm_num)

omit [Fintype F] in
private theorem mark_cubic_loss (hn : ∀ f ∈ S, f ≠ 0) (hc : C ⊆ S)
    (hν : ∀ f, 0 ≤ ν f) :
    markLoss C ν (fun f => (markOmega 3 f : ℝ) ≤ 10 ^ 14 * markTotal S C ν 3) ≤ 1 / 100 := by
  refine (markLoss_mean C ν (fun f => (markOmega 3 f : ℝ)) _ hν
    (by intros; positivity) (markTotal_eq hn hc ν 3)).trans ?_
  norm_num

open Classical in
private theorem mark_cubic_energy (hn : ∀ f ∈ S, f ≠ 0) (hs : 0 < S.card)
    (hc : S.card ≤ 10 * C.card) :
    ∃ ν : F[X] → ℝ, (∀ f, 0 ≤ ν f) ∧ (∑ f ∈ C, ν f) = 1 ∧
      (∀ f ∈ C, ν f * S.card ≤ 10000) ∧
      10000 * (C.filter fun x => ¬ markSquare S C ν 3 ≤ markMoment S C ν 3 x).card ≤ S.card ∧
      (markTotal S C ν 3) ^ 2 ≤ (Fintype.card F : ℝ) ^ 3 * markSquare S C ν 3 := by
  classical
  obtain ⟨ν, hν, ht, hb, hm, he⟩ :=
    mark_energy C (markPrimes S 3) (fun f p => p ∣ f) hs hc
  refine ⟨ν, hν, ht, hb, ?_, ?_⟩
  · simp only [not_le]
    exact hm
  · refine he.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact_mod_cast markPrimes_cubic hn
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The short-edge core contains many typical centers, each with
at least one twentieth of the ambient family as typical neighbors. -/
theorem mark_typical (h : Screened D k N S) (hcore : shortCore (10 ^ 48) D k S)
    (hq : 10 ^ 60 ≤ Fintype.card F) (hD : D ≤ Fintype.card F ^ 2)
    (hb : 2 ≤ b) (hbq : b ^ 64 = (Fintype.card F : ℝ))
    (hn : Fintype.card F ^ k ≤ N) (hN : N ≤ projectiveThreshold (Fintype.card F) k) :
    ∃ C G : Finset F[X], ∃ ν : F[X] → ℝ, TypicalFamily D k S C G ν b := by
  classical
  obtain ⟨C, hc, ⟨x, hx⟩, ha⟩ := hcore
  have hnz : ∀ f ∈ S, f ≠ 0 := fun f hf => (h.near.degree f hf).1
  have hs : 0 < S.card := Finset.card_pos.mpr ⟨x, hc hx⟩
  have hsize := (ha x hx).trans (Nat.mul_le_mul_left 10 (Finset.card_filter_le _ _))
  obtain ⟨ν, hν, ht, hcap, hl, he⟩ := mark_cubic_energy hnz hs hsize
  have hv : 10 ^ 6 * (C.filter fun f => ¬ TypicalBase D k S b f).card ≤ S.card :=
    (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset_filter _ hc))).trans
      (typical_base_tail h hq hD hb hbq hn hN)
  let L := fun x => markSquare S C ν 3 ≤ markMoment S C ν 3 x
  let P := fun f : F[X] => (markOmega 3 f : ℝ) ≤ 10 ^ 14 * markTotal S C ν 3
  let Q := fun (f x : F[X]) => (markOmega 3 (center f x) : ℝ) ≤ 10 ^ 14 * markMoment S C ν 3 x ∧
    (markOmega 4 (center f x) : ℝ) ≤ 10 ^ 14 * markMoment S C ν 4 x
  obtain ⟨G, hg, hmany, hsel⟩ := mark_selector C ν (shortEdge (10 ^ 48) D k S)
    (TypicalBase D k S b) L P Q hs (Finset.card_le_card hc) hν ht hcap ha hv hl
    (mark_cubic_loss hnz hc hν) (mark_shared_loss hnz hc hν)
  refine ⟨C, G, ν, hc, hg, hmany, hν, ht, hcap, he, ?_, ?_⟩
  · intro f hf
    exact ⟨(hsel f hf).1, (hsel f hf).2.1⟩
  · intro f hf
    refine (hsel f hf).2.2.trans (Nat.mul_le_mul_left 20 (Finset.card_le_card ?_))
    intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨hy, hshort, hv, hl, h3, h4⟩ := hy
    exact Finset.mem_filter.mpr ⟨hy, hv, hshort, hl, h3, h4⟩

end FunctionFieldLRC.Quadratic.LinearRange
