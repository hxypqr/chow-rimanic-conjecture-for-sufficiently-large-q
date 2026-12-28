import FunctionFieldLRC.Quadratic.MarkAux
import FunctionFieldLRC.Quadratic.MarkTerminal
import FunctionFieldLRC.Quadratic.MarkAllocation

/-!
# Allocating cubic and higher prime factors

We allocate all higher factors and all but the final cubic factor
using distinct labels. Each assigned prime fixes a congruence of the
polynomial parameter. When a final cubic remains, its moment is bounded
on the resulting fibre by the cubic incidence estimate. With no cubics,
the dimension bound for the fibre suffices.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D N k h t e i : ℕ}
    {S C G Y U : Finset F[X]} {f y : F[X]} {ν : F[X] → ℝ} {b M : ℝ} {L : F[X] → F[X]}

open Classical in
private def allocSet (S : Finset F[X]) (f : F[X]) (i : ℕ) (y : F[X]) :=
  (markPrimes S i).filter fun p => p ∣ y ∧ ¬ p ∣ f

private theorem allocHalf_nonneg (ht : TypicalFamily D k S C G ν b) (i : ℕ) (y : F[X]) :
    0 ≤ markMoment S C ν i y / 2 := by
  rw [markMoment_filter]
  exact div_nonneg (Finset.sum_nonneg fun p _ => markPrimeProb_nonneg C ht.nonneg p)
    (by norm_num)

open Classical in
private theorem allocHalf_le (ht : TypicalFamily D k S C G ν b)
    (hs : Screened D k N S) (hk : 2 ≤ k) (hq : 10 ^ 40 * k ≤ Fintype.card F)
    (hf : f ∈ G) (hy : y ∈ S) (hty : TypicalNeighbor D k S C ν b f y)
    (hi : i = 3 ∨ i = 4) (hpos : 0 < markOmega i (center f y))
    (U : Finset F[X]) (hu : U.card ≤ 2 * k) :
    markMoment S C ν i y / 2 ≤ ∑ p ∈ allocSet S f i y \ U, markPrimeProb C ν p := by
  classical
  have heq : allocSet S f i y \ U =
      (markPrimes S i).filter (fun p => p ∣ y ∧ ¬ p ∣ f ∧ p ∉ U) := by
    ext p
    simp [allocSet, and_assoc]
  rw [heq]
  exact ht.mark_aux hs hk hq (ht.core (ht.centers hf)) hy hty hi hpos U hu

private theorem alloc_terminal (ht : TypicalFamily D k S C G ν b)
    (hs : Screened D k N S) (hk : 2 ≤ k) (hq : 10 ^ 40 * k ≤ Fintype.card F)
    (hf : f ∈ G) (hY : Y ⊆ S) (hty : ∀ y ∈ Y, TypicalNeighbor D k S C ν b f y)
    (hpos : ∀ y ∈ Y, 0 < markOmega 3 (center f y))
    (hinj : Set.InjOn L (Y : Set F[X])) (hL : ∀ y ∈ Y, (L y).natDegree ≤ e)
    (hdiv : ∀ p : F[X], p.Monic → Irreducible p → ¬ p ∣ f →
      ∀ y ∈ Y, ∀ z ∈ Y, p ∣ y → p ∣ z → p ∣ L y - L z)
    (hU : ∀ p ∈ U, p.Monic ∧ Irreducible p)
    (hd : ∀ p ∈ U, ∀ y ∈ Y, ∀ z ∈ Y, p ∣ L y - L z)
    (hc : U.card ≤ 2 * k) (he : 3 + i ≤ e) (ha : i ≤ ∑ p ∈ U, p.natDegree)
    (hM : 0 ≤ M) (hT : (markTotal S C ν 3) ^ 2 ≤ M ^ 3) :
    (∑ y ∈ Y, markMoment S C ν 3 y / 2) ≤
      10 ^ 10 * (Fintype.card F : ℝ) ^ (e - 2 - i) * M := by
  classical
  let R := markPrimes S 3 \ U
  have hR : R ⊆ markPrimes S 3 := Finset.sdiff_subset
  let Inc (p y : F[X]) := p ∣ y ∧ ¬ p ∣ f
  have hp (p) (_ : p ∈ markPrimes S 3) := markPrimeProb_nonneg C ht.nonneg p
  have htR : (∑ p ∈ R, markPrimeProb C ν p) ^ 2 ≤ M ^ 3 :=
    (pow_le_pow_left₀ (Finset.sum_nonneg fun p h => hp p (hR h))
      (Finset.sum_le_sum_of_subset_of_nonneg hR fun p h _ => hp p h) 2).trans hT
  have hr (p) (h : p ∈ R) : p.Monic ∧ Irreducible p ∧ p.natDegree = 3 := by
    obtain ⟨hm, hi, hd⟩ := markPrimes_spec (fun x hx => (hs.near.degree x hx).1) (hR h)
    exact ⟨hm, hi, by omega⟩
  refine le_trans (b := ∑ y ∈ Y, markMoment S C ν 3 y) ?_ ?_
  · refine Finset.sum_le_sum fun y _ => ?_
    linarith only [allocHalf_nonneg ht 3 y]
  refine mark_terminal (Inc := Inc) hinj hL hU hd he ha hr Finset.sdiff_disjoint
    (fun p h => hp p (hR h)) ?_ ?_ hM htR
  · intro p h y hy z hz hiy hiz
    exact hdiv p (hr p h).1 (hr p h).2.1 hiy.2 y hy z hz hiy.1 hiz.1
  · intro y hy
    have hm := hty y hy
    refine ⟨?_, ?_, ?_⟩
    · exact (Finset.sum_le_sum_of_subset_of_nonneg hR
        (fun p _ _ => sq_nonneg _)).trans hm.energy
    · have h1 : 0 < (markOmega 3 (center f y) : ℝ) := by exact_mod_cast hpos y hy
      linarith only [h1, hm.cubic]
    · have heq : R.filter (fun p => Inc p y) = allocSet S f 3 y \ U := by
        ext p
        simp only [R, Inc, allocSet, Finset.mem_filter, Finset.mem_sdiff]
        tauto
      rw [← Finset.sum_filter, heq]
      exact allocHalf_le ht hs hk hq hf (hY hy) hm (Or.inl rfl) (hpos y hy) U hc

private theorem alloc_finish (ht : TypicalFamily D k S C G ν b)
    (hs : Screened D k N S) (hk : 2 ≤ k) (hq : 10 ^ 40 * k ≤ Fintype.card F)
    (hf : f ∈ G) (hY : Y ⊆ S) (hty : ∀ y ∈ Y, TypicalNeighbor D k S C ν b f y)
    (he : 3 * h + 4 * t ≤ e) (hek : e < k)
    (hpos : 0 < h → ∀ y ∈ Y, 0 < markOmega 3 (center f y))
    (hinj : Set.InjOn L (Y : Set F[X])) (hL : ∀ y ∈ Y, (L y).natDegree ≤ e)
    (hdiv : ∀ p : F[X], p.Monic → Irreducible p → ¬ p ∣ f →
      ∀ y ∈ Y, ∀ z ∈ Y, p ∣ y → p ∣ z → p ∣ L y - L z)
    (hM : 0 ≤ M) (hT : (markTotal S C ν 3) ^ 2 ≤ M ^ 3)
    (A : Finset F[X]) (ha : A ⊆ markPrimes S 3) (hac : A.card = h - 1)
    (B : Finset F[X]) (hb : B ⊆ markPrimes S 4) (hbc : B.card = t)
    (hv : ∀ y ∈ Y, A ⊆ allocSet S f 3 y ∧ B ⊆ allocSet S f 4 y) :
    (∑ y ∈ Y, if h = 0 then (1 : ℝ) else markMoment S C ν 3 y / 2) ≤
      10 ^ 10 * (Fintype.card F : ℝ) ^ (e + 1 - (3 * h + 4 * t)) *
        (if h = 0 then 1 else M) := by
  classical
  have hn (p) (hp : p ∈ S) := (hs.near.degree p hp).1
  have hA (p) (hp : p ∈ A) := markPrimes_spec hn (ha hp)
  have hB (p) (hp : p ∈ B) := markPrimes_spec hn (hb hp)
  have hab : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun p h₁ h₂ => ?_
    have h₃ := (hA p h₁).2.2
    have h₄ := (hB p h₂).2.2
    omega
  have hU (p) (hp : p ∈ A ∪ B) : p.Monic ∧ Irreducible p := by
    rcases Finset.mem_union.mp hp with h | h
    · exact ⟨(hA p h).1, (hA p h).2.1⟩
    · exact ⟨(hB p h).1, (hB p h).2.1⟩
  have hdeg : 3 * (h - 1) + 4 * t ≤ ∑ p ∈ A ∪ B, p.natDegree := by
    rw [Finset.sum_union hab, ← hac, ← hbc]
    have aux {i : ℕ} {W : Finset F[X]} (hW : W ⊆ markPrimes S i) :
        i * W.card ≤ ∑ p ∈ W, p.natDegree := by
      rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun p hp =>
        (markPrimes_spec hn (hW hp)).2.2.symm.le.trans (min_le_left _ _)
    exact Nat.add_le_add (aux ha) (aux hb)
  have hpv (p) (hp : p ∈ A ∪ B) (y) (hy : y ∈ Y) : p ∣ y ∧ ¬ p ∣ f := by
    rcases Finset.mem_union.mp hp with h | h
    · exact (Finset.mem_filter.mp ((hv y hy).1 h)).2
    · exact (Finset.mem_filter.mp ((hv y hy).2 h)).2
  have hd (p) (hp : p ∈ A ∪ B) (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) : p ∣ L y - L z :=
    hdiv p (hU p hp).1 (hU p hp).2 (hpv p hp y hy).2 y hy z hz
      (hpv p hp y hy).1 (hpv p hp z hz).1
  by_cases hh : h = 0
  · simp only [hh, if_true, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard := mark_fiber_card hinj hL hU hd hdeg
    rw [hh, Nat.zero_sub] at hcard
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num))
    exact_mod_cast hcard
  · simp only [if_neg hh]
    have hcard := Finset.card_union_le A B
    rw [show e + 1 - (3 * h + 4 * t) = e - 2 - (3 * (h - 1) + 4 * t) by omega]
    exact alloc_terminal ht hs hk hq hf hY hty (hpos (by omega)) hinj hL hdiv hU hd
      (by omega) (by omega) hdeg hM hT

theorem TypicalFamily.mark_weighted_allocation (ht : TypicalFamily D k S C G ν b)
    (hs : Screened D k N S) (hk : 2 ≤ k) (hq : 10 ^ 40 * k ≤ Fintype.card F)
    (hf : f ∈ G) (hY : Y ⊆ S) (hty : ∀ y ∈ Y, TypicalNeighbor D k S C ν b f y)
    (he : 3 * h + 4 * t ≤ e) (hek : e < k)
    (h₃ : 0 < h → ∀ y ∈ Y, 0 < markOmega 3 (center f y))
    (h₄ : 0 < t → ∀ y ∈ Y, 0 < markOmega 4 (center f y))
    (hinj : Set.InjOn L (Y : Set F[X])) (hL : ∀ y ∈ Y, (L y).natDegree ≤ e)
    (hdiv : ∀ p : F[X], p.Monic → Irreducible p → ¬ p ∣ f →
      ∀ y ∈ Y, ∀ z ∈ Y, p ∣ y → p ∣ z → p ∣ L y - L z)
    (hM : 0 ≤ M) (hT : (markTotal S C ν 3) ^ 2 ≤ M ^ 3) :
    (∑ y ∈ Y, (markMoment S C ν 3 y / 2) ^ h * (markMoment S C ν 4 y / 2) ^ t) ≤
      10 ^ 10 * (Fintype.card F : ℝ) ^ (e + 1 - (3 * h + 4 * t)) *
        (if h = 0 then 1 else M * markTotal S C ν 3 ^ (h - 1)) * (D : ℝ) ^ t := by
  classical
  let m (i : ℕ) (y : F[X]) := markMoment S C ν i y / 2
  let w (y : F[X]) := if h = 0 then (1 : ℝ) else m 3 y
  let K := (10 : ℝ) ^ 10 * (Fintype.card F : ℝ) ^ (e + 1 - (3 * h + 4 * t)) *
    (if h = 0 then 1 else M)
  have hK : 0 ≤ K := by unfold K; split <;> positivity
  have hw (y : F[X]) : 0 ≤ w y := by
    unfold w
    split
    · exact zero_le_one
    · exact allocHalf_nonneg ht 3 y
  have hp := markPrimeProb_nonneg C ht.nonneg
  have htotal (i : ℕ) : 0 ≤ markTotal S C ν i := Finset.sum_nonneg fun p _ => hp p
  have hmain : (∑ y ∈ Y, w y * m 3 y ^ (h - 1) * m 4 y ^ t) ≤
      K * markTotal S C ν 3 ^ (h - 1) * markTotal S C ν 4 ^ t := by
    refine mark_allocation_two Y (markPrimes S 3) (markPrimes S 4)
      (allocSet S f 3) (allocSet S f 4) (markPrimeProb C ν) (markPrimeProb C ν)
      (m 3) (m 4) w (h - 1) t (fun _ _ => Finset.filter_subset _ _)
      (fun _ _ => Finset.filter_subset _ _) (fun p _ => hp p) (fun p _ => hp p)
      (fun y _ => allocHalf_nonneg ht 3 y) (fun y _ => allocHalf_nonneg ht 4 y)
      (fun y _ => hw y) hK ?_ ?_ ?_
    · intro y hy U hu
      exact allocHalf_le ht hs hk hq hf (hY hy) (hty y hy) (Or.inl rfl)
        (h₃ (by omega) y hy) U (by omega)
    · intro y hy U hu
      exact allocHalf_le ht hs hk hq hf (hY hy) (hty y hy) (Or.inr rfl)
        (h₄ (by omega) y hy) U (by omega)
    · intro A ha hac B hb hbc
      let Z := Y.filter (fun y => A ⊆ allocSet S f 3 y ∧ B ⊆ allocSet S f 4 y)
      have hz : Z ⊆ Y := Finset.filter_subset _ _
      exact alloc_finish ht hs hk hq hf (hz.trans hY) (fun y hy => hty y (hz hy))
        he hek (fun hh y hy => h₃ hh y (hz hy)) (hinj.mono hz)
        (fun y hy => hL y (hz hy))
        (fun p hm hi hpf y hy z hz' => hdiv p hm hi hpf y (hz hy) z (hz hz'))
        hM hT A ha hac B hb hbc (fun _ hy => (Finset.mem_filter.mp hy).2)
  have hw' (y : F[X]) : w y * m 3 y ^ (h - 1) = m 3 y ^ h := by
    by_cases hh : h = 0
    · simp [w, hh]
    rw [show w y = m 3 y from if_neg hh, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
  simp_rw [hw'] at hmain
  refine hmain.trans ?_
  rw [show K * markTotal S C ν 3 ^ (h - 1) =
      10 ^ 10 * (Fintype.card F : ℝ) ^ (e + 1 - (3 * h + 4 * t)) *
        (if h = 0 then 1 else M * markTotal S C ν 3 ^ (h - 1)) by
      by_cases hh : h = 0 <;> simp [K, hh, mul_assoc]]
  have h₀ := htotal 3
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (htotal 4) (ht.markTotal_le hs 4) t) ?_
  split <;> positivity

end
end FunctionFieldLRC.Quadratic.LinearRange
