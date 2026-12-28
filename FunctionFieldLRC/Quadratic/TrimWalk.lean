import FunctionFieldLRC.Quadratic.ThinLoss

/-!
# Restricting the outputs of the thin walk

The state and generator still range over the original family. The
second marginal bounds the loss of each row by the number of omitted
outputs, independently of how the retained set was selected.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Transition Cleaning

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {S T : Finset F[X]} {idx : F[X] → ℕ} {x g u : F[X]}

open Classical in
noncomputable def trimP (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (T : Finset F[X]) (x g u : F[X]) : ℝ :=
  if u ∈ T then thinP D k S idx x g u else 0

theorem trimP_pos (hp : 0 < trimP D k S idx T x g u) :
    u ∈ T ∧ 0 < thinP D k S idx x g u := by
  unfold trimP at hp
  split at hp
  · exact ⟨by assumption, hp⟩
  · exact False.elim (lt_irrefl _ hp)

open Classical in
private theorem trim_row_loss (hb : Walk.Bounds S (thinP D k S idx))
    (hT : T ⊆ S) (hx : x ∈ S) :
    Walk.row S (thinP D k S idx) x - Walk.row S (trimP D k S idx T) x ≤
      ((S \ T).card : ℝ) := by
  have hfilter : S.filter (· ∈ T) = T := by
    ext u
    exact Finset.mem_filter.trans ⟨And.right, fun hu => ⟨hT hu, hu⟩⟩
  simp only [Walk.row, trimP, ← Finset.sum_filter, hfilter,
    ← Finset.sum_sub_distrib, ← Finset.sum_sdiff_eq_sub hT]
  rw [Finset.sum_comm]
  simpa using (Finset.sum_le_card_nsmul (S \ T) (fun u => ∑ g ∈ S, thinP D k S idx x g u) 1
    (fun u hu => hb.second x hx u (Finset.mem_sdiff.mp hu).1))

open Classical in
theorem trim_walk (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000 ≤ Fintype.card F) (hlin : 2400 * k + 1 ≤ Fintype.card F)
    (hs : smallSingletons k S) (hi : Set.InjOn idx (S : Set F[X]))
    (hT : T ⊆ S) (hl : 1000 * (S.card - T.card) ≤ S.card) :
    Walk.Bounds S (trimP D k S idx T) := by
  have hb := thin_walk hk hc hN hq hlin hs hi
  have hle (x g u : F[X]) : trimP D k S idx T x g u ≤ thinP D k S idx x g u := by
    unfold trimP
    split
    · exact le_rfl
    · exact thinP_nonneg _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx g hg u hu
    unfold trimP
    split
    · exact hb.nonneg x hx g hg u hu
    · exact le_rfl
  · intro x hx g hg
    exact (Finset.sum_le_sum fun u _ => hle x g u).trans (hb.first x hx g hg)
  · intro x hx u hu
    exact (Finset.sum_le_sum fun g _ => hle x g u).trans (hb.second x hx u hu)
  · have hcard : 1000 * ((S \ T).card : ℝ) ≤ (S.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hT]
      exact_mod_cast hl
    have hextra := Finset.sum_le_sum (s := S) (fun _ hx => trim_row_loss hb hT hx)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hextra
    have hcost := Finset.sum_le_sum (s := S) (fun _ hu => loss_per_output hc.1 hN hs hi hu)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at hcost
    have hrow (f : F[X]) : (∑ u ∈ S, loss D k S idx f u) =
        Walk.row S (rationalKernel D k S idx).P f - Walk.row S (thinP D k S idx) f := by
      unfold loss
      rw [Finset.sum_comm]
      simp only [Walk.row, Finset.sum_sub_distrib]
    simp only [hrow, Finset.sum_sub_distrib] at hcost
    have hbase := row_deficit_of_deletionCost hc hN hq hs hi (deletion_budget hk hc hN hlin idx)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Transition.row] at hbase
    simp only [Walk.row] at hcost hextra
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Walk.row]
    linarith! only [hbase, hcost, hextra, sq_nonneg (S.card : ℝ),
      mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (α := ℝ) S.card)]

end FunctionFieldLRC.Quadratic.LinearRange
