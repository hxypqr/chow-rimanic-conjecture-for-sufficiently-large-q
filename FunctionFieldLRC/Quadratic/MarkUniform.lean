import FunctionFieldLRC.Quadratic.MarkDecay
import FunctionFieldLRC.Quadratic.MarkProduct
import FunctionFieldLRC.Quadratic.MarkLargeBound

/-!
# Uniform estimate for every type

All primes of degree at least four can be counted in a single class.
For h cubic factors in a label of degree e we draw h cubic auxiliary
primes and floor((e - 3h) / 4) higher auxiliary primes. At most three
degrees remain unpaid. The factorial for the distinct cubic support
occurs in both the label cost and the count of possible labels.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Removal Transition
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J N e h r t : ℕ}
    {S C G Y : Finset F[X]} {ν : F[X] → ℝ} {b : ℝ} {f x y z a : F[X]}

theorem uniform_label_bound (row : LabelRow D k J S C ν b f x a Y)
    (ht : TypicalFamily D k S C G ν b) (hs : Screened D k N S)
    (hD : 10 ^ 1000 * D ≤ Fintype.card F ^ 2)
    (hq : 10 ^ 1000 * k ≤ Fintype.card F)
    (hk : 2 ≤ k) (hf : f ∈ G) (ha : a.natDegree = e)
    (he : 3 ≤ e) (hek : e < k) (hne : Y.Nonempty)
    (hop : ∀ y ∈ Y, pairLabel k f y x ∈ labelType (center f y) e h r) :
    ((e : ℝ) + 1) ^ 2 * (∑ y ∈ Y, labelCost (center f y) (pairLabel k f y x)) /
      (Fintype.card F : ℝ) ^ e ≤
      Real.exp (10 ^ 1000) * (1 + (D : ℝ) / Fintype.card F) := by
  classical
  by_cases hl : 0 < h ∧ 16 * (e : ℝ) ≤ markSquare S C ν 3
  · exact large_label_bound row ht hs (by omega) hq hk hf ha he hek hl.1 hop hl.2
  let T := markTotal S C ν 3
  have hT : 0 ≤ T := Finset.sum_nonneg fun p _ => markPrimeProb_nonneg C ht.nonneg p
  have hTD : T ≤ (D : ℝ) := ht.markTotal_le hs 3
  have hsq (hh : 0 < h) : T ^ 2 ≤ 16 * (e : ℝ) * (Fintype.card F : ℝ) ^ 3 := by
    rw [mul_comm]
    exact ht.energy.trans (mul_le_mul_of_nonneg_left
      (le_of_not_ge fun h' => hl ⟨hh,h'⟩) (by positivity))
  obtain ⟨M,hM,hMT,hmul⟩ := choose_cubic_weight hT (by positivity) (by positivity) hTD hsq
  obtain ⟨y,hy⟩ := hne
  have hf0 := (hs.near.degree f row.center_mem).1
  obtain ⟨hr,hh,hz,hhigh,_⟩ := labelType_spec (center_ne hf0 y) (hop y hy)
  let t := (e - 3 * h) / 4
  have hlt : 3 * h + 4 * t ≤ e := by unfold t; omega
  have hut : e ≤ 3 * h + 4 * t + 3 := by unfold t; omega
  have hpos : 1 ≤ h + t := by
    by_cases hh' : h = 0
    · have := (hhigh (by omega)).1
      unfold t
      omega
    · omega
  have hp := row.product_bound ht hs hk (by omega) hf ha hek he (rfl : t = _) ⟨y,hy⟩ hop hM hMT
  have hq' : (10 : ℝ) ^ 1000 ≤ Fintype.card F := by
    exact_mod_cast (show 10 ^ 1000 ≤ Fintype.card F by omega)
  have hd' : (10 : ℝ) ^ 1000 * D ≤ (Fintype.card F : ℝ) ^ 2 := by exact_mod_cast hD
  have hg := mark_decay hq' (by positivity) hd' hT hTD hM hsq hmul he hlt hut hr hz hpos
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ ((e : ℝ) + 1) ^ 2)) (by positivity)).trans ?_
  simpa only [T, mul_assoc, mul_div_assoc] using hg

end
end FunctionFieldLRC.Quadratic.LinearRange
