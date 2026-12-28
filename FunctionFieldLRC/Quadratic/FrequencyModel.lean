import FunctionFieldLRC.Quadratic.FrequencySharp
import FunctionFieldLRC.Quadratic.FrequencyGraph
import FunctionFieldLRC.Quadratic.FrequencyPairs

/-!
# Many pairs are far apart and have no shared small prime

The height balls are controlled in the original cover. Rarity of
quadratic factors is proved directly in the model. No bound on the
number of points on a projective line is imposed in this file.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

variable [Fintype F] {r N : ℕ}

open Classical in
private theorem count_rows {α : Type*} {T : Finset α} (L : α → α → Prop) [DecidableRel L]
    (h : ∀ f ∈ T, 100 * (T.filter (L f)).card ≤ T.card) :
    100 * ((T ×ˢ T).filter (fun z => L z.1 z.2)).card ≤ T.card ^ 2 := by
  classical
  have he : ((T ×ˢ T).filter (fun z => L z.1 z.2)).card =
      ∑ f ∈ T, (T.filter (L f)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [he, Finset.mul_sum]
  simpa [sq] using Finset.sum_le_sum h

theorem near_full_size (h : NearCover D k N 180 S)
    (hq : 1000000 ≤ Fintype.card F) : 99 * N ≤ 100 * S.card := by
  have h1 := (Nat.mul_le_mul_left (N - S.card)
    (show 18000 ≤ Fintype.card F - 1 by omega)).trans h.loss
  omega

def cleanEdge (D k : ℕ) (f g : F[X]) : Prop :=
  ¬ sharesSmall D f g ∧ ¬ pairHeight f g ≤ 3 * k

omit [Fintype F] in
theorem cleanEdge_symm {f : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : cleanEdge D k f g) : cleanEdge D k g f := by
  refine ⟨?_, by rw [pairHeight_comm hg hf]; exact h.2⟩
  rintro ⟨P, he, hp, hg', hf', h'⟩
  exact h.1 ⟨P, he, hp, hf', hg', fun h1 => (h' h1).symm⟩

private theorem inner_row_size {x y n : ℕ}
    (h : 200 * x ≤ n) (h' : 99 * n ≤ 100 * y) : 100 * x ≤ y := by omega

set_option maxHeartbeats 600000 in
-- Comparing the product filters unfolds several decidability instances.
open Classical in
theorem many_clean_edges (h : NearCover D k N 180 S)
    (hq : 10 ^ 40 ≤ Fintype.card F) (hn : Fintype.card F ^ k ≤ N)
    (hN : N ≤ projectiveThreshold (Fintype.card F) k)
    (hr : ∀ Q : F[X], Q ≠ 0 → ∀ s : ℕ, 0 < Q.natDegree + s →
      (homogeneousFibre D S Q s).card * (Fintype.card F - 1) ≤ 148 * N)
    (hb : ∀ f ∈ S, (Fintype.card F / 1000) *
      (S.filter (fun g => pairHeight f g ≤ 3 * k)).card < N)
    (hsharp : ∀ R : F[X], Irreducible R → R.natDegree = 2 →
      ((homogeneousFibre D S R 0).card : ℝ) / (Fintype.card F : ℝ) ^ k ≤
        (101 / 100) / (Fintype.card F : ℝ)) :
    2 * S.card ^ 2 ≤ 5 * ((S ×ˢ S).filter (fun z => cleanEdge D k z.1 z.2)).card := by
  classical
  have hc := near_full_size h (by omega)
  have hm := frequency_pairs h.degree hq hN hr hsharp
  have he := count_rows (T := S) (fun f g => pairHeight f g ≤ 3 * k) (by
    intro f hf
    have ht := (Nat.mul_le_mul_right _
      (by omega : 200 ≤ Fintype.card F / 1000)).trans (hb f hf).le
    exact inner_row_size ht hc)
  have hdens := frequency_edges (B := fun f g => pairHeight f g ≤ 3 * k) (A := sharesSmall D)
    (by omega : 99 * Fintype.card F ^ k ≤ 100 * S.card) hm he
  refine hdens.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  exact fun z hz => Finset.mem_filter.mpr (Finset.mem_filter.mp hz)

open Classical in
structure Screened (D k N : ℕ) (S : Finset F[X]) : Prop where
  near : NearCover D k N 180 S
  rare : ∀ Q : F[X], Q ≠ 0 → ∀ s : ℕ, 0 < Q.natDegree + s →
    (homogeneousFibre D S Q s).card * (Fintype.card F - 1) ≤ 148 * N
  distinct : Separated S
  balls : ∀ f ∈ S, (Fintype.card F / 1000) *
    (S.filter (fun g => pairHeight f g ≤ 2048 * k)).card < N
  quadratic : ∀ R : F[X], Irreducible R → R.natDegree = 2 →
    ((homogeneousFibre D S R 0).card : ℝ) / (Fintype.card F : ℝ) ^ k ≤
      (101 / 100) / (Fintype.card F : ℝ)
  edges : 2 * S.card ^ 2 ≤ 5 * ((S ×ˢ S).filter (fun z => cleanEdge D k z.1 z.2)).card
  core : ∃ C ⊆ S, C.Nonempty ∧ ∀ x ∈ C, S.card ≤ 10 * (C.filter (cleanEdge D k x)).card

open Classical in
theorem screened_of_regular (hk : 2 ≤ k) (hS : Obstruction k D S)
    (hq : 10 ^ 40 ≤ Fintype.card F) (hlin : 8200000000 * k ≤ Fintype.card F)
    (hd : d ≤ 2000000 * k ^ 2) (hm : RegularModel k (2048 * k + 1) d S) :
    ∃ (I : Finset F[X]) (τ : F[X] → F[X]), I ⊆ S ∧ Set.InjOn τ (I : Set F[X]) ∧
      Preserves (2048 * k + 1) I τ ∧ Screened d k S.card (I.image τ) := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  obtain ⟨I, τ, hI, hi, hp, hn, hr⟩ := hm
  have ht : ∀ g ∈ I, τ g ≠ 0 := fun _ hg => (hn.degree _ (Finset.mem_image_of_mem τ hg)).1
  have hs := hp.separated (by omega) hI hS.cover.1 (monic_separated hS.monic) ht
  have hb (l : ℕ) (hl : l ≤ 2048 * (r + 2)) := fun f (hf : f ∈ I.image τ) =>
    hp.sparse_ball (r := l) hI (by omega) hS.cover hS.small (by omega) (by omega) ht hf
  have hd' : d ≤ Fintype.card F ^ 2 := by
    have hu := Nat.pow_le_pow_left (by omega : 2000 * (r + 2) ≤ Fintype.card F) 2
    rw [mul_pow] at hu
    omega
  have hq' := fun R => quadratic_frequency (R := R) hn hq hS.large.le hS.small.le hd' hr hs
    (hb (3*r) (by omega))
  have he := many_clean_edges hn hq hS.large.le hS.small.le hr (hb _ (by omega)) hq'
  refine ⟨I, τ, hI, hi, hp, hn, hr, hs, hb _ le_rfl, hq', he, ?_⟩
  refine frequency_core (L := cleanEdge d (r+2)) ?_ ?_ he
  · exact fun _ hf _ hg => cleanEdge_symm (hn.degree _ hf).1 (hn.degree _ hg).1
  · have h1 := near_full_size hn (by omega)
    have h2 := hS.large
    omega

end
end FunctionFieldLRC.Quadratic.LinearRange
