import FunctionFieldLRC.Quadratic.TrimOutput
import FunctionFieldLRC.Quadratic.TrimSlope
import FunctionFieldLRC.Quadratic.WeightedGap
import FunctionFieldLRC.Quadratic.SecondWindow

/-!
# Capture in a linear window and a second compression

The walk still runs on the original covering family. Only retained
outputs are given positive weight. The capture is consequently available
on the original side, without a covering assumption on either model.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

variable [Fintype F]

theorem linear_window_capture (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 6 ^ 16 ≤ Fintype.card F) (hlin : 50000 * k ≤ Fintype.card F) :
    ∃ v : List F[X], v.length ≤ 2 * k ∧ (∀ f ∈ v, f ∈ S) ∧
      S.card ≤ 1000 * (excluded (2048 * k) S v).card := by
  classical
  have hn : 0 < S.card :=
    (pow_pos Fintype.card_pos k).trans_le (Rank.power_le_family_card_of_cover hc)
  by_contra! hbad
  have ha (v : List F[X]) (hv : v.length ≤ 2 * k) :
      1000 * (excluded (2048 * k) S v).card ≤ S.card := by
    by_cases h : ∀ f ∈ v, f ∈ S
    · exact (hbad v hv h).le
    · have he : excluded (2048 * k) S v = ∅ :=
        Finset.eq_empty_of_forall_notMem (fun _ he => h (excluded_spec.mp he).2.1)
      simp [he]
  have hs : smallSingletons k S := by
    intro f _
    have hm : excluded (12 * k) S [f] ⊆ excluded (2048 * k) S [f] :=
      Conditional.excluded_mono (by nlinarith)
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hm)).trans (ha [f] (by simp; omega))
  obtain ⟨idx, hi⟩ := exists_numbering S
  obtain ⟨d, hd, hm⟩ := coarse_model hk hc hN hlin
  obtain ⟨e, he, hr⟩ := hm.regularize hk hc hN hlin
  obtain ⟨b, hb2, hb6, hp⟩ := walk_base hq
  have he' := he.trans (hd.trans (coarse_degree_le hk hlin))
  obtain ⟨T, τ, hT, hl, hrel, hw⟩ := hr.trim he' hq hb6 hp
  let P := trimP D k S idx T
  have hb : Walk.Bounds S P := trim_walk (by omega) hc hN (by omega) (by omega) hs hi hT hl
  have hn' : 0 < (S.card : ℝ) := by exact_mod_cast hn
  have hg : 0 < ((Walk.good S P).card : ℝ) := lt_of_lt_of_le (by positivity) hb.good_card
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (Walk.good S P).card by exact_mod_cast hg)
  have hl := hb.mass_leading (m := 2 * k) (ban := excluded (2048 * k) S)
    (fun v hv => ⟨fun _ he => (excluded_spec.mp he).1, by
      have hh := ha v hv
      exact_mod_cast (show 20 * (excluded (2048 * k) S v).card ≤ S.card by omega)⟩)
    (2 * k) [x] x hx (by simp [add_comm])
  have hq' : (6 : ℝ) ^ 16 ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hu := weighted_path_mass (by omega) hc.1 hb
    (fun _ _ _ _ _ _ h => thinP_valid (trimP_pos h).2)
    (trim_slope hb2 hp hc.1 hi hrel hw) (by linarith) (by positivity)
    (weighted_rate_le hq') (Walk.good_sub hx)
  have hgap := weighted_gap (n := (S.card : ℝ)) (by omega : 1 ≤ k) hq'
    (by exact_mod_cast (show k ≤ Fintype.card F by omega)) hn'.le
    (by exact_mod_cast hN.trans (threshold_le_twice Fintype.one_lt_card k)) hb2 hp
  have hstrict := mul_lt_mul_of_pos_left hgap (pow_pos hn' (2 * k))
  rw [← mul_pow, mul_one_div] at hstrict
  exact hstrict.not_ge (hl.trans hu)

theorem cubic_model (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 6 ^ 16 ≤ Fintype.card F) (hlin : 50000 * k ≤ Fintype.card F) :
    ∃ d ≤ 200000000000 * k ^ 3, d ≤ Fintype.card F ^ 3 ∧
      RegularModel k (2048 * k + 1) d S := by
  obtain ⟨v, hv, hvs, hm⟩ := linear_window_capture hk hc hN hq hlin
  obtain ⟨d, hd, he⟩ := second_model hk hc hN hlin hvs (by omega) hm
  obtain ⟨e, he', hr⟩ := he.regularize hk hc hN hlin
  exact ⟨e, he'.trans hd, he'.trans (hd.trans (second_degree_le hlin)), hr⟩


end
end FunctionFieldLRC.Quadratic.LinearRange
