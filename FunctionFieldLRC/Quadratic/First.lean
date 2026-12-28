import FunctionFieldLRC.Quadratic.BlockIntersection
import FunctionFieldLRC.Quadratic.RemovalEvents
import FunctionFieldLRC.Quadratic.Cleaning

/-!
# First hits and restrictions to a polynomial subspace

For a uniform extension of the restriction, select only the first hit in J.
This choice depends on J. In particular, selections for two different
subfamilies need not agree. The letter b below is the codimension of the
intersection in the speed block, including any loss at infinity.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Module Rank Compression Cleaning Removal BlockIntersection
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {J S : Finset F[X]} {idx : F[X] → ℕ}
    {W : Submodule F F[X]} {g h : F[X]} {x : CoeffSpace F (D + k)}

def first (D k : ℕ) (J : Finset F[X]) (idx : F[X] → ℕ) (g : F[X])
    (x : CoeffSpace F (D + k)) : Prop :=
  g ∈ survivors D k J idx (fun _ _ => True) x

theorem first_hit (h : first D k J idx g x) : InKernel D k g x :=
  (mem_hits.mp (survivors_subset h)).2

theorem first_disjoint (hi : Set.InjOn idx (J : Set F[X]))
    (hne : g ≠ h) (hg : first D k J idx g x) (hh : first D k J idx h x) : False :=
  survivors_separated (near := fun _ _ => True) hi (by intros; trivial) hg hh hne trivial

def hitSome (D k : ℕ) (J : Finset F[X]) (x : CoeffSpace F (D + k)) : Prop :=
  ∃ f ∈ J, InKernel D k f x

theorem hitSome_iff (idx : F[X] → ℕ) :
    hitSome D k J x ↔ ∃ g ∈ J, first D k J idx g x := by
  constructor
  · rintro ⟨g, hg, hx⟩
    have hh : (hits D k J x).Nonempty := ⟨g, mem_hits.mpr ⟨hg, hx⟩⟩
    obtain ⟨f, hf⟩ := (survivors_nonempty_iff (idx := idx) (near := fun _ _ => True)).mpr hh
    exact ⟨f, (mem_hits.mp (survivors_subset hf)).1, hf⟩
  · rintro ⟨g, hg, hx⟩
    exact ⟨g, hg, first_hit hx⟩

def Outside (k : ℕ) (W : Submodule F F[X]) (g : F[X]) : Prop :=
  W ⊓ polynomialBlock k g = ⊥ ∨ ∃ (b : ℕ) (B : F[X]),
    0 < b ∧ b < k ∧ B ≠ 0 ∧ B.natDegree ≤ b ∧
    W ⊓ polynomialBlock k g = polynomialBlock (k - b) (g * B)

theorem Outside.dim_lt (hw : Outside k W g) (hg : g ≠ 0) (hk : 0 < k) :
    finrank F ↥(W ⊓ polynomialBlock k g) < k := by
  rcases hw with he | ⟨b, B, hb, _, hB, _, he⟩
  · rw [he, finrank_bot]
    exact hk
  · rw [he, finrank_polynomialBlock (mul_ne_zero hg hB)]
    omega

def meets (k : ℕ) (W : Submodule F F[X]) (g h : F[X]) : Prop :=
  W ⊓ polynomialBlock k g ⊓ polynomialBlock k h ≠ ⊥

theorem meets_symm (hh : meets k W g h) : meets k W h g := by
  unfold meets at *
  rwa [inf_right_comm]

def before (k : ℕ) (W : Submodule F F[X]) (J : Finset F[X])
    (idx : F[X] → ℕ) (g : F[X]) : Finset F[X] := by
  classical
  exact J.filter (fun h => idx h < idx g ∧ meets k W g h)

theorem mem_before : h ∈ before k W J idx g ↔ h ∈ J ∧ idx h < idx g ∧ meets k W g h := by
  classical
  exact Finset.mem_filter

theorem independent_of_not_meets (hg : g ≠ 0) (hdg : g.natDegree ≤ D)
    (hh : h ≠ 0) (hdh : h.natDegree ≤ D) (h0 : ¬ meets k W g h) :
    coeffSubspace (D + k) W ⊓ shiftBlock D k g ⊓ shiftBlock D k h = ⊥ := by
  apply Submodule.map_injective_of_injective (coefficientPolynomialLinear_injective (D + k))
  rw [Submodule.map_inf _ (coefficientPolynomialLinear_injective _),
    map_inf_block hg hdg, map_shiftBlock hh hdh, Submodule.map_bot]
  exact not_not.mp h0

theorem base_event {B : F[X]} {b : ℕ} (hg : g ≠ 0) (hdg : g.natDegree ≤ D)
    (he : W ⊓ polynomialBlock k g = polynomialBlock (k - b) (g * B)) :
    kills (coeffSubspace (D + k) W ⊓ shiftBlock D k g) x ↔ event (g * B) (k - b) x := by
  have hcomp : (coeffVectorLinear (F := F) (D + k)).comp
      (coefficientPolynomialLinear (D + k)) = LinearMap.id :=
    LinearMap.ext fun z => coeffVector_coefficientPolynomialLinear (D + k) z
  rw [event, ← he, ← map_inf_block hg hdg, ← Submodule.map_comp, hcomp, Submodule.map_id]

theorem block_rank (hg : g ≠ 0) (hdg : g.natDegree ≤ D) (k : ℕ) (W : Submodule F F[X]) :
    finrank F ↥(coeffSubspace (D + k) W ⊓ shiftBlock D k g) =
      finrank F ↥(W ⊓ polynomialBlock k g) := by
  rw [(Submodule.equivMapOfInjective _ (coefficientPolynomialLinear_injective (D + k))
      (coeffSubspace (D + k) W ⊓ shiftBlock D k g)).finrank_eq, map_inf_block hg hdg]

theorem outside_space {ι : Type*} [Fintype ι] {f : ι → F[X]} {w : ι → ℕ}
    {s L : ℕ} (hg : g ≠ 0) (hL : s + 2 * k ≤ L + 2)
    (hi : Function.Injective (blocks f w (L + 1)))
    (hout : ¬ polynomialBlock k g ≤ space f w (s + k)) :
    Outside k (space f w (s + k)) g := by
  by_cases h : space f w (s + k) ⊓ polynomialBlock k g = ⊥
  · exact .inl h
  obtain ⟨b, hb, B, A, hr, he, hdim⟩ := decompose_intersection hg hL hi h
  refine .inr ⟨b, B, ?_, hb, hr.ne, hr.den, he⟩
  by_contra! h0
  have hu := Submodule.eq_of_le_of_finrank_le
    (show space f w (s + k) ⊓ polynomialBlock k g ≤ polynomialBlock k g from inf_le_right)
    (by rw [hdim, finrank_polynomialBlock hg]; omega)
  exact hout (inf_eq_right.mp hu)

end
end FunctionFieldLRC.Quadratic.LinearRange
