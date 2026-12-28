import FunctionFieldLRC.Quadratic.PackedModel
import FunctionFieldLRC.Quadratic.WideCapture

/-!
# A polynomial degree bound independent of the input degrees

The first pass preserves all polynomial relations of coefficient
degree at most 2048k. The estimate on the exceptional set is measured
relative to the size of the initial covering family.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k n L : ℕ} {S : Finset F[X]}

theorem seed_model {a : ℕ} {v : List F[X]} (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 50000 * k ≤ Fintype.card F) (ha : 0 < a) (hn : k ≤ n)
    (hL : 1000 * a * a + 3 * a + 2 * k ≤ L) (hlen : 1000 * a * a + n ≤ L + 1)
    (hU : 7 * S.card ≤ 8 * (excluded a S v).card) (hseed : SeedBlocks D L a S v) :
    ∃ d ≤ v.length * (L + 1) + 1000 * a * a, Model k n d 32 S := by
  obtain ⟨ι, fi, b, w, B, _, _, hi, hw, _, hr⟩ := hseed
  have hu : excluded a S v ⊆ S := fun _ h => (excluded_spec.mp h).1
  obtain ⟨M, s, I, hm, hms, hs, hI, hl, hrep⟩ :=
    rational_window (by omega) hc hN (by omega) (by omega) hu hU ha hL (hi L le_rfl) hr
  have hshort : s + n ≤ L + 1 := by omega
  have hdim : (∑ i, (w i + (s + n))) ≤ v.length * (L + 1) :=
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => Nat.add_le_add_left hshort (w i))).trans hw
  exact ⟨_, Nat.add_le_add hdim hs, packed_model hc (by omega) hn
    (ShiftDecomposition.injective_mono hshort (hi L le_rfl)) hm hms hI hl hrep⟩

theorem coarse_model (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 50000 * k ≤ Fintype.card F) :
    ∃ d ≤ 5000000 * k ^ 5, Model k (2048 * k + 1) d 32 S := by
  obtain ⟨v, hv, _, _, he, hb⟩ := wide_seed (by omega) hc hN (by omega) (by omega)
  let a := 37 * k ^ 2
  let L := 1000 * a * a + 3 * a + 2048 * k
  have hu : 7 * S.card ≤ 8 * (excluded a S v).card := by
    have he' := (Nat.mul_le_mul_left (S.card - (excluded a S v).card)
      (show 48000 ≤ Fintype.card F - 1 by omega)).trans he
    omega
  obtain ⟨d, hd, h⟩ := seed_model (a := a) (L := L) (n := 2048 * k + 1) hk hc hN hq
    (show 0 < 37 * k ^ 2 from Nat.mul_pos (by decide) (pow_pos (by omega) _)) (by omega)
    (by unfold L; omega) (by unfold L; omega) hu (hb L)
  refine ⟨d, hd.trans ((Nat.add_le_add (Nat.mul_le_mul_right _ hv) le_rfl).trans ?_), h⟩
  dsimp [L, a]
  have hpow := fun (j : ℕ) (h : j ≤ 5) => Nat.pow_le_pow_right (show 0 < k by omega) h
  nlinarith only [hpow 1 (by decide), hpow 2 (by decide), hpow 3 (by decide),
    hpow 4 (by decide), Nat.zero_le (k ^ 5)]

theorem coarse_degree_le {q : ℕ} (hk : 2 ≤ k) (hq : 50000 * k ≤ q) :
    5000000 * k ^ 5 ≤ q ^ 6 := by
  refine le_trans ?_ (Nat.pow_le_pow_left hq 6)
  nlinarith only [Nat.pow_le_pow_right (show 0 < k by omega) (show 5 ≤ 6 by decide),
    Nat.zero_le (k ^ 6)]


end
end FunctionFieldLRC.Quadratic.LinearRange
