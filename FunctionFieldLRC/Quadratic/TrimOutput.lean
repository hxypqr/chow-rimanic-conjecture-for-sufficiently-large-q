import FunctionFieldLRC.Quadratic.WeightTail

/-!
# A set of light outputs for the second walk

The regular model and the removal of large prime weights each cost
at most one part in two thousand of the original family.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] {k d : ℕ} {S : Finset F[X]} {b : ℝ}

def OutputSet (k : ℕ) (S : Finset F[X]) (b : ℝ) : Prop :=
  ∃ (T : Finset F[X]) (τ : F[X] → F[X]), T ⊆ S ∧
    1000 * (S.card - T.card) ≤ S.card ∧ Preserves (2048 * k + 1) T τ ∧
    ∀ u ∈ T, τ u ≠ 0 ∧ primeWeight (b ^ 2) (τ u) ≤ 1

theorem walk_base {q : ℕ} (hq : 6 ^ 16 ≤ q) :
    ∃ b : ℝ, 2 ≤ b ∧ 6 ≤ b ^ 2 ∧ b ^ 32 = (q : ℝ) := by
  have h0 : 0 ≤ weightBase q := zero_le_one.trans (weightBase_ge (by omega))
  have ha : 6 ≤ weightBase q := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ h h0 (by decide : 16 ≠ 0)
    rw [weightBase_pow] at hlt
    exact hlt.not_ge (by exact_mod_cast hq)
  have hs := Real.sq_sqrt h0
  refine ⟨Real.sqrt (weightBase q), ?_, hs.symm ▸ ha, ?_⟩
  · nlinarith [Real.sqrt_nonneg (weightBase q)]
  · rw [show 32 = 2 * 16 by decide, pow_mul, hs, weightBase_pow]

theorem RegularModel.trim [Fintype F] (h : RegularModel k (2048 * k + 1) d S)
    (hd : d ≤ Fintype.card F ^ 6) (hq : 6 ^ 16 ≤ Fintype.card F)
    (hb : 6 ≤ b ^ 2) (hp : b ^ 32 = (Fintype.card F : ℝ)) :
    OutputSet k S b := by
  classical
  obtain ⟨I, τ, hI, ht, hrel, hn, hr⟩ := h
  let T := I.filter fun u => primeWeight (b ^ 2) (τ u) ≤ 1
  have hT : T ⊆ I := Finset.filter_subset _ _
  refine ⟨T, τ, hT.trans hI, ?_, ?_, ?_⟩
  · have hfirst : 2000 * (S.card - I.card) ≤ S.card := by
      have hl := hn.loss
      rw [Finset.card_image_iff.mpr ht] at hl
      have hm := (Nat.mul_le_mul_left (S.card - I.card)
        (show 360000 ≤ Fintype.card F - 1 by omega)).trans hl
      omega
    let B := (I.image τ).filter fun f => 1 < primeWeight (b ^ 2) f
    have hsecond : 2000 * B.card ≤ S.card := by
      have hpow : (b ^ 2) ^ 16 = (Fintype.card F : ℝ) := by rw [← pow_mul]; exact hp
      have htail := weight_tail (a := b ^ 2) (by linarith) hpow hd hn.degree hn.card hr
      have hb9 : (2000 : ℝ) * 2073 ≤ (b ^ 2) ^ 9 :=
        le_trans (by norm_num : (2000 : ℝ) * 2073 ≤ 6 ^ 9)
          (pow_le_pow_left₀ (by norm_num) hb 9)
      have hm := (mul_le_mul_of_nonneg_left hb9 (Nat.cast_nonneg (α := ℝ) B.card)).trans htail
      have hle : 2000 * (B.card : ℝ) ≤ S.card := by linarith only [hm]
      exact_mod_cast hle
    have hremove : I.card - T.card ≤ B.card := by
      rw [← Finset.card_sdiff_of_subset hT]
      apply Finset.card_le_card_of_injOn τ
      · intro u hu
        obtain ⟨huI, huT⟩ := Finset.mem_sdiff.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem τ huI,
          lt_of_not_ge fun hw => huT (Finset.mem_filter.mpr ⟨huI, hw⟩)⟩
      · exact ht.mono (fun _ hu => (Finset.mem_sdiff.mp hu).1)
    omega
  · intro m v c hv hc
    exact hrel m v c (fun i => hT (hv i)) hc
  · intro u hu
    exact ⟨(hn.degree _ (Finset.mem_image_of_mem τ (hT hu))).1, (Finset.mem_filter.mp hu).2⟩

end FunctionFieldLRC.Quadratic.LinearRange
