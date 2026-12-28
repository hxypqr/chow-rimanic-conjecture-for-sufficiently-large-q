import FunctionFieldLRC.Quadratic.MarkClass
import FunctionFieldLRC.Quadratic.MarkWeightedAllocation

/-! # The contribution of a fixed type of opposite label -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Removal Transition
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J N e h r t : ℕ}
    {S C G Y : Finset F[X]} {ν : F[X] → ℝ} {b : ℝ} {f x y z a : F[X]}

theorem choose_cubic_weight {T D q : ℝ} (ht : 0 ≤ T) (hd : 0 ≤ D) (hq : 0 ≤ q)
    (htd : T ≤ D) (he : 0 < h → T ^ 2 ≤ 16 * e * q ^ 3) :
    ∃ M : ℝ, 0 ≤ M ∧ T ^ 2 ≤ M ^ 3 ∧ (0 < h → M * T ≤ 16 * e * q * D) := by
  let M := T ^ ((2 : ℝ) / 3)
  have hM : 0 ≤ M := Real.rpow_nonneg ht _
  have hh : T ^ 2 = M ^ 3 := by
    unfold M
    rw [← Real.rpow_mul_natCast ht]
    norm_num
  refine ⟨M,hM,hh.le,fun hpos => ?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← hh]
  calc
    _ ≤ 16 * e * q ^ 3 * D ^ 3 :=
      mul_le_mul (he hpos) (pow_le_pow_left₀ ht htd _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,mul_pow]
      by_cases e0 : e = 0
      · simp [e0]
      have he' : 1 ≤ (16 : ℝ) * e := by
        have : (1 : ℝ) ≤ e := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e0
        linarith
      gcongr
      exact le_self_pow₀ he' (by decide)

theorem LabelRow.allocate (row : LabelRow D k J S C ν b f x a Y)
    (ht : TypicalFamily D k S C G ν b) (hs : Screened D k N S)
    (hk : 2 ≤ k) (hq : 10 ^ 40 * k ≤ Fintype.card F)
    (hf : f ∈ G) (ha : a.natDegree = e) (hek : e < k) (he : 3 * h + 4 * t ≤ e)
    (hop : ∀ y ∈ Y, pairLabel k f y x ∈ labelType (center f y) e h r)
    {M : ℝ} (hM : 0 ≤ M) (hT : (markTotal S C ν 3) ^ 2 ≤ M ^ 3) :
    (∑ y ∈ Y, (markMoment S C ν 3 y / 2) ^ h * (markMoment S C ν 4 y / 2) ^ t) ≤
      ((labelType f e h r).card : ℝ) *
        (10 ^ 10 * (Fintype.card F : ℝ) ^ (e + 1 - (3 * h + 4 * t)) *
          (if h = 0 then 1 else M * markTotal S C ν 3 ^ (h - 1)) * (D : ℝ) ^ t) := by
  classical
  have hd := hs.near.degree
  have hf0 := (hd f row.center_mem).1
  let A := fun y => pairLabel k f y x
  have him (y) (hy : y ∈ Y) : A y ∈ labelType f e h r := by
    obtain ⟨hm,he,hd,hh,hr,hp⟩ := mem_labelType.mp (hop y hy)
    exact mem_labelType.mpr ⟨hm,he,hd.trans (center_left ..),hh,hr,hp⟩
  rw [← Finset.sum_fiberwise_of_maps_to him, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro u _
  let Z := Y.filter fun y => A y = u
  have hz : Z ⊆ Y := Finset.filter_subset ..
  have heq (y) (hy : y ∈ Z) : A y = u := (Finset.mem_filter.mp hy).2
  refine ht.mark_weighted_allocation (L := labelNumerator k f x) hs hk hq hf
    (hz.trans row.sub) (fun y hy => row.typical _ (hz hy)) he hek ?_ ?_ ?_ ?_ ?_ hM hT
  · intro hh y hy
    exact (labelType_spec (center_ne hf0 y) (hop _ (hz hy))).2.2.2.2 hh
  · intro hh y hy
    exact ((labelType_spec (center_ne hf0 y) (hop _ (hz hy))).2.2.2.1 (by omega)).2
  · intro y hy z hz' hL
    exact row.same hd hs.distinct (hz hy) (hz hz') ((heq y hy).trans (heq z hz').symm) hL
  · intro y hy
    exact (row.output hd (hz hy)).2.2.1.trans_eq ha
  · intro p _ hi hp y hy z hz' hpy hpz
    exact row.congruence hd hi hp (hz hy) (hz hz') hpy hpz ((heq y hy).trans (heq z hz').symm)

end
end FunctionFieldLRC.Quadratic.LinearRange
