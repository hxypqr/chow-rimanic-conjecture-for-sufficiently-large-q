import FunctionFieldLRC.Quadratic.Budget
import FunctionFieldLRC.Quadratic.FirstProbability

/-!
# Conditional counting by lists of pairs

The deletion list is deduplicated inside each subfamily. Its representatives
can change as the subfamily changes. The following comparison keeps track
of the event label, which suffices for a pointwise upper bound.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

open Classical in
def squareRows (k : ℕ) (I : Finset F[X]) (u : F[X]) : Finset F[X] :=
  I.filter fun v => u = v ∨ k < pairHeight u v

theorem squareRows_mem : v ∈ squareRows k I u ↔ v ∈ I ∧ (u = v ∨ k < pairHeight u v) := by
  classical
  exact Finset.mem_filter

def bill (D k : ℕ) (I : Finset F[X]) (R : F[X] → Finset F[X])
    (x : CoeffSpace F (D + k)) : ℕ := by
  classical
  exact ∑ u ∈ I, ∑ v ∈ R u, if InKernel D k u x ∧ InKernel D k v x then 1 else 0

theorem bill_mono {R T : F[X] → Finset F[X]} (h : I ⊆ J) (hr : ∀ u ∈ I, R u ⊆ T u) :
    bill D k I R x ≤ bill D k J T x := by
  classical
  unfold bill
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg h (by intros; omega))
  exact Finset.sum_le_sum fun u hu =>
    Finset.sum_le_sum_of_subset_of_nonneg (hr u hu) (by intros; omega)

theorem square_bill_mono (h : I ⊆ J) :
    bill D k I (squareRows k I) x ≤ bill D k J (squareRows k J) x :=
  bill_mono h fun _ _ _ hv =>
    squareRows_mem.mpr ⟨h (squareRows_mem.mp hv).1, (squareRows_mem.mp hv).2⟩

theorem bill_diag (D k : ℕ) (I : Finset F[X]) (x : CoeffSpace F (D + k)) :
    bill D k I (fun u => {u}) x = coveringMultiplicity D k I x := by
  classical
  rw [← card_hits]
  unfold bill hits
  simp only [Finset.sum_singleton, and_self]
  rw [← Finset.card_filter]

end
end FunctionFieldLRC.Quadratic.LinearRange
