import FunctionFieldLRC.LinearQuadratic

/-!
# Projected directions of bounded numerators
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

variable {A : F[X] → F[X]} {b : F[X] → ℕ}

/-- We work with nonzero field elements as directions. Thus the
projective count carries a factor of q-1. -/
def lit (k : ℕ) (t α : K) (A : F[X]) (b : ℕ) : Prop :=
  b < k ∧ ∃ U ∈ degreeLT F (b + 1), aeval t U = α * aeval t A

open Classical in
def pick (k : ℕ) (t α : K) (A : F[X]) (b : ℕ) : F[X] :=
  if h : lit k t α A b then h.2.choose else 0

open Classical in
def litSet (k : ℕ) (t α : K) (A : F[X] → F[X]) (b : F[X] → ℕ) (S : Finset F[X]) :=
  S.filter fun g => lit k t α (A g) (b g)

theorem mem_lit :
    g ∈ litSet k t α A b S ↔ g ∈ S ∧ lit k t α (A g) (b g) := by
  classical
  exact Finset.mem_filter

def splitRatio (k : ℕ) (t α : K) (A : F[X] → F[X]) (b : F[X] → ℕ) (g h : F[X]) :=
  pick k t α (A g) (b g) * A h ≠ A g * pick k t α (A h) (b h)

theorem pick_spec {a : F[X]} {j : ℕ} (h : lit k t α a j) :
    pick k t α a j ∈ degreeLT F (j+1) ∧
      aeval t (pick k t α a j) = α * aeval t a := by
  classical
  unfold pick
  rw [dif_pos h]
  exact h.2.choose_spec

theorem pick_degree {a : F[X]} {j : ℕ} (h : lit k t α a j) :
    (pick k t α a j).natDegree ≤ j := by
  have hh := (pick_spec h).1
  rwa [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le] at hh

theorem pick_ne {a : F[X]} {j : ℕ} (h : lit k t α a j) (ha : aeval t a ≠ 0) (hα : α ≠ 0) :
    pick k t α a j ≠ 0 := by
  intro he
  have hh := (pick_spec h).2
  rw [he, map_zero] at hh
  exact mul_ne_zero hα ha hh.symm


end
end FunctionFieldLRC.Quadratic.LinearRange
