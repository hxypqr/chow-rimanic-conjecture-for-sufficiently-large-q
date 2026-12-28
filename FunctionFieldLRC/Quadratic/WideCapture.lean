import FunctionFieldLRC.Quadratic.Seed
import FunctionFieldLRC.Quadratic.ThinLoss
import FunctionFieldLRC.Quadratic.ThinSlope
import FunctionFieldLRC.Quadratic.WidePath
import FunctionFieldLRC.Quadratic.WideEnlarge

/-!
# First capture at an explicit linear scale

Only the output of the old transition has been further restricted. The
extra cost was summed by columns. A single slope now costs at most 100/q
and the paths use a quadratic degree window to avoid early stopping.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {S : Finset F[X]} {idx : F[X] → ℕ} {f g u : F[X]}

theorem wide_gap {q n : ℝ} (hk : 1 ≤ k) (hq : 100000 ≤ q)
    (hN : n ≤ 2 * q ^ k) :
    n * (100 / q) ^ (2 * k) < (1 / 2 : ℝ) ^ (2 * k) := by
  have hp : 0 < q := by linarith
  have hb : q * (100 / q) ^ 2 ≤ (2 / 5) * (1 / 2) ^ 2 := by
    field_simp
    linarith
  have ht : (2 / 5 : ℝ) ^ k ≤ 2 / 5 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ 2 * q ^ k * (100 / q) ^ (2 * k) := by gcongr
    _ = 2 * (q * (100 / q) ^ 2) ^ k := by rw [pow_mul, mul_pow, mul_assoc]
    _ ≤ 2 * ((2 / 5) * (1 / 2) ^ 2) ^ k := by gcongr
    _ = 2 * (2 / 5) ^ k * (1 / 2) ^ (2 * k) := by rw [mul_pow, pow_mul, mul_assoc]
    _ < _ := mul_lt_of_lt_one_left (by positivity) (by linarith)

/-- First capture at the linear scale. -/
theorem wide_capture (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000 ≤ Fintype.card F) (hlin : 2400 * k + 1 ≤ Fintype.card F) :
    ∃ v : List F[X], v.length ≤ 2 * k ∧ (∀ f ∈ v, f ∈ S) ∧
      S.card ≤ 1000 * (excluded (12 * k ^ 2) S v).card := by
  classical
  have hn : 0 < S.card :=
    (pow_pos Fintype.card_pos k).trans_le (Rank.power_le_family_card_of_cover hc)
  by_contra! hbad
  have ha (v : List F[X]) (hv : v.length ≤ 2 * k) :
      1000 * (excluded (12 * k ^ 2) S v).card ≤ S.card := by
    by_cases h : ∀ f ∈ v, f ∈ S
    · exact (hbad v hv h).le
    · have he : excluded (12 * k ^ 2) S v = ∅ :=
        Finset.eq_empty_of_forall_notMem (fun _ he => h (excluded_spec.mp he).2.1)
      simp [he]
  have hs : smallSingletons k S := by
    intro f _
    have hm : excluded (12 * k) S [f] ⊆ excluded (12 * k ^ 2) S [f] :=
      Conditional.excluded_mono (by nlinarith)
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hm)).trans (ha [f] (by simp; omega))
  obtain ⟨idx, hi⟩ := exists_numbering S
  let P := thinP D k S idx
  have hb : Walk.Bounds S P := thin_walk hk hc hN hq hlin hs hi
  have hn' : 0 < (S.card : ℝ) := by exact_mod_cast hn
  have hg : 0 < ((Walk.good S P).card : ℝ) := lt_of_lt_of_le (by positivity) hb.good_card
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (Walk.good S P).card by exact_mod_cast hg)
  have hl := hb.mass_leading (m := 2 * k) (ban := excluded (12 * k ^ 2) S)
    (fun v hv => ⟨fun _ he => (excluded_spec.mp he).1, by
      have hh := ha v hv
      exact_mod_cast (show 20 * (excluded (12 * k ^ 2) S v).card ≤ S.card by omega)⟩)
    (2 * k) [x] x hx (by simp [add_comm])
  have hu := wide_path_mass hk hc.1 hb (fun _ _ _ _ _ _ hp => thinP_valid hp)
    (thinP_slope hc.1 hi) (Walk.good_sub hx)
  have hgap := wide_gap (q := (Fintype.card F : ℝ)) (n := S.card) hk (by exact_mod_cast hq)
    (by exact_mod_cast hN.trans (threshold_le_twice Fintype.one_lt_card k))
  have hstrict := mul_lt_mul_of_pos_left hgap (pow_pos hn' (2 * k))
  rw [← mul_pow, mul_one_div] at hstrict
  exact hstrict.not_ge (hl.trans hu)

/-- The same list captures almost every member in the larger window. -/
theorem wide_seed (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000 ≤ Fintype.card F) (hlin : 48000 * k + 1 ≤ Fintype.card F) :
    ∃ v : List F[X], v.length ≤ 2 * k ∧ (∀ f ∈ v, f ∈ S) ∧
      S.card ≤ 1000 * (excluded (12 * k ^ 2) S v).card ∧
      (S.card - (excluded (37 * k ^ 2) S v).card) * (Fintype.card F - 1) ≤ 6000 * S.card ∧
      ∀ L, SeedBlocks D L (37 * k ^ 2) S v := by
  classical
  obtain ⟨v, hv, hvs, hm⟩ := wide_capture hk hc hN hq (by omega)
  have he := wide_enlarge hk hc hN hlin hm
  have hsub : excluded (37 * k ^ 2) S v ⊆ S := fun _ hx => (excluded_spec.mp hx).1
  rw [Finset.card_sdiff_of_subset hsub] at he
  exact ⟨v, hv, hvs, hm, he, fun L => seedBlocks_of_tuple hc.1 hvs L _⟩

end
end FunctionFieldLRC.Quadratic.LinearRange
