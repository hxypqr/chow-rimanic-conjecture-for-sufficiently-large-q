import FunctionFieldLRC.Quadratic.KakeyaRich
import FunctionFieldLRC.Quadratic.MarkKakeya

/-!
# Weighted Kakeya estimate in dimensions four and five
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Classical in
/-- Distinct directions and a lower bound for weighted incidences at every
point force a lower bound for the second moment of the line weights. -/
theorem kakeya_weighted {F β : Type*} [Field F] [Fintype F] {d : ℕ}
    (Y : Finset (F × (Fin d → F))) (L : Finset β) (a v : β → Fin d → F)
    (p : β → ℝ) {m : ℝ} (hd : d = 3 ∨ d = 4) (hv : Set.InjOn v (L : Set β))
    (hp : ∀ i ∈ L, 0 ≤ p i) (hm : 0 < m)
    (hy : ∀ x ∈ Y, m ≤ ∑ i ∈ L, if x.2 = (fun j => a i j + x.1 * v i j) then p i else 0) :
    (m * Y.card) ^ d * m ≤ 10 ^ 20 * (Fintype.card F : ℝ) ^ d *
      (∑ i ∈ L, p i) ^ (d - 1) * (∑ i ∈ L, (p i) ^ 2) := by
  classical
  have hq : 1 ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)
  rw [show (10 : ℝ) ^ 20 = 10 ^ 10 * 10 ^ 10 by norm_num]
  refine mark_kakeya Y L (fun i x => x.2 = (fun j => a i j + x.1 * v i j))
    p hd hq (by norm_num) hp hm hy ?_
  intro t
  have h := kakeya_rich hd hv Y a t
  unfold kakCount at h
  exact_mod_cast h

end FunctionFieldLRC.Quadratic.LinearRange
