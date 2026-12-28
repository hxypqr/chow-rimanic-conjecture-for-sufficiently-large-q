import FunctionFieldLRC.LinearCompression
import FunctionFieldLRC.Quadratic.QuadraticModel

/-!
# Quadratic compression in the linear range

A counterexample sequence with sublinear orders can be taken to have
regular near covers of degree o(q²). This is a reduction of the linear
threshold, leaving the exclusion of those sequences as an open problem.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Filter Topology Module

universe u
variable {F : Type*} [Field F] [Fintype F] {k D : ℕ} {S : Finset F[X]}

theorem quadratic_partial_count (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k)
    (hq : 6 ^ 16 ≤ Fintype.card F) (hlin : 100000000 * k ≤ Fintype.card F)
    (hw : 2000000 * k ^ 2 + 3 ≤ Fintype.card F) :
    ∃ I ⊆ S, (S.card - I.card) * (Fintype.card F - 1) ≤ 180 * S.card ∧
      finrank F (shifts k I) ≤ 2000000 * k ^ 2 + k ∧
      Fintype.card F ≤ 181 + (partialOverlaps k I S).card := by
  classical
  obtain ⟨d, hd, I, τ, hI, hi, hp, hn, _⟩ := quadratic_model hk hc hN.le hq hlin
  have hl := hn.loss
  rw [Finset.card_image_of_injOn hi] at hl
  have hr := (hp.rank_le hi (by omega : k ≤ 2048 * k + 1) hn.degree).trans
    (Nat.add_le_add_right hd k)
  exact ⟨I, hI, hl, hr, almost_q_intersections hk hc hN (by omega) (by omega) hI hl
    (by omega)⟩

def ModelBad (q k d : ℕ) : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧
    ∃ (D : ℕ) (S : Finset F[X]), CompressedObstruction k D S ∧
      RegularModel k (2048 * k + 1) d S

theorem ModelBad.bad {q d : ℕ} (h : ModelBad.{u} q k d) : Bad.{u} q k := by
  obtain ⟨F, hf, ht, rfl, D, S, hs, _⟩ := h
  refine ⟨F, hf, ht, rfl, fun he => hs.original.small.not_ge ?_⟩
  exact (coveringNumber_eq_iff F k).mp he D S hs.original.cover

theorem model_bad_at_every_scale (h : ¬ LinearThreshold.{u}) (n : ℕ) :
    ∃ q k d : ℕ, 2 ≤ k ∧ (n + 1) * k ≤ q ∧ d ≤ 2000000 * k ^ 2 ∧
      ModelBad.{u} q k d := by
  obtain ⟨q, k, hk, hb, F, hf, ht, rfl, hne⟩ := bad_at_every_scale h (n + 6 ^ 16)
  rw [Nat.add_right_comm, Nat.add_mul] at hb
  have hm : 6 ^ 16 ≤ 6 ^ 16 * k := Nat.le_mul_of_pos_right _ hk
  have hk' : 2 ≤ k := by
    by_contra! hlt
    have he : k = 1 := by omega
    subst k
    apply hne
    rw [coveringNumber_one]
    simp [projectiveThreshold, Finset.sum_range_succ, add_comm]
  have hq : 6 ^ 16 ≤ Fintype.card F := by omega
  have hl : 100000000 * k ≤ Fintype.card F := by omega
  obtain ⟨D, S, ho⟩ := exists_obstruction hk' (by omega) hne
  obtain ⟨d, hd, hr⟩ := quadratic_model hk' ho.cover ho.small.le hq hl
  exact ⟨Fintype.card F, k, d, hk', by omega, hd, F, hf, ht, rfl, D, S,
    compress_obstruction hk' ho hq (by omega), hr⟩

theorem ratio_degree_zero {q k d : ℕ → ℕ}
    (hd : ∀ n, d n ≤ 2000000 * k n ^ 2)
    (hk : Tendsto (fun n => (k n : ℝ) / (q n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (d n : ℝ) / (q n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => (2000000 : ℝ) * ((k n : ℝ) / (q n : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    simpa using (hk.pow 2).const_mul (2000000 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => by positivity)
  intro n
  dsimp only
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hd n) (sq_nonneg _)

/-- The degree bound and the little-o conclusion concern a near cover.
The strict covering hypothesis remains on the original family. -/
theorem linear_iff_no_quadratic_model_sequence :
    LinearThreshold.{u} ↔ ¬ ∃ q k d : ℕ → ℕ,
      (∀ n, 2 ≤ k n ∧ d n ≤ 2000000 * k n ^ 2 ∧ ModelBad.{u} (q n) (k n) (d n)) ∧
      Tendsto q atTop atTop ∧
      Tendsto (fun n => (k n : ℝ) / (q n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (d n : ℝ) / (q n : ℝ) ^ 2) atTop (𝓝 0) := by
  constructor
  · rintro h ⟨q, k, d, hh, hq, hk, _⟩
    apply linear_iff_no_sublinear_counterexamples.mp h
    exact ⟨q, k, fun n => ⟨le_trans (by decide : 1 ≤ 2) (hh n).1, (hh n).2.2.bad⟩, hq, hk⟩
  · intro hn
    by_contra h
    choose q k d hk hb hd hm using model_bad_at_every_scale h
    have hq (n : ℕ) : n + 1 ≤ q n := (Nat.le_mul_of_pos_right _
      (show 0 < k n by have := hk n; omega)).trans (hb n)
    have ht : Tendsto (fun n => (k n : ℝ) / (q n : ℝ)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun n => by dsimp; positivity)
      intro n
      have hp : 0 < (q n : ℝ) := by
        exact_mod_cast (show 0 < q n from (Nat.succ_pos _).trans_le (hq n))
      rw [div_le_div_iff₀ hp (by positivity), one_mul, mul_comm]
      exact_mod_cast hb n
    exact hn ⟨q, k, d, fun n => ⟨hk n, hd n, hm n⟩,
      tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hq n)) tendsto_id,
      ht, ratio_degree_zero hd ht⟩

end FunctionFieldLRC.Quadratic.LinearRange
