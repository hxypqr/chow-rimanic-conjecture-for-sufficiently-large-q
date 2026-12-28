import FunctionFieldLRC.Quadratic.Trim
import FunctionFieldLRC.Quadratic.PrimeChoice
import FunctionFieldLRC.Quadratic.Dedup

/-!
# Disjointness of the retained events

A joint hit determines a common smaller centre. A sample retained at
the original centre forces equality of the two widths, since otherwise
one prime refinement is already forbidden. We apply this on both sides.
-/

namespace FunctionFieldLRC.Quadratic.Removal

open Polynomial Transition Cleaning

variable {F : Type*} [Field F] [Fintype F] {D n r s k : ℕ} {a d f g u : F[X]}

theorem trim_rigid (ha : a ≠ 0) (hd : d ∣ a)
    (hadd : a.natDegree + r ≤ d.natDegree + s)
    (hsize : d.natDegree + s ≤ n) (hle : s ≤ r + k)
    {x : CoeffSpace F n} (hx : x ∈ trim n r k a) (hy : event d s x) :
    Associated d a ∧ r = s := by
  have hdeg := natDegree_le_of_dvd hd ha
  have hs : s ≤ r := by
    by_contra! hlt
    obtain ⟨p, hp, he⟩ := event_subset_refinement ha hd hadd hsize hlt hle
    exact (trim_spec.mp hx).2 p hp (he x hy)
  exact ⟨associated_of_dvd_of_natDegree_le hd ha (by omega), by omega⟩

noncomputable def piece (D k : ℕ) (f g : F[X]) : Finset (CoeffSpace F (D + k)) :=
  trim (D + k) (k + pairHeight f g) k (center f g)

theorem same_piece_label (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hgk : pairHeight f g ≤ k) (huk : pairHeight f u ≤ k)
    {x : CoeffSpace F (D + k)} (hx : x ∈ piece D k f g) (hy : x ∈ piece D k f u) :
    Associated (center f g) (center f u) ∧ pairHeight f g = pairHeight f u := by
  have hz := (two_removals hf hDf hg hDg hu hDu hgk huk x).mp
    ⟨(removed_iff hf hDf hg hDg hgk x).mpr (trim_spec.mp hx).1,
     (removed_iff hf hDf hu hDu huk x).mpr (trim_spec.mp hy).1⟩
  change event (center (center f g) (center f u)) (k + jointHeight f g u) x at hz
  obtain ⟨h₁, h₂, h₃, h₄⟩ := joint_bounds hf hDf hg hDg hu hDu
  obtain ⟨h₅, h₆⟩ := trim_rigid (center_ne hf g) (center_left (center f g) (center f u))
    (s := k + jointHeight f g u) (by omega) (by omega) (by omega) hx hz
  obtain ⟨h₇, h₈⟩ := trim_rigid (center_ne hf u) (center_right (center f g) (center f u))
    (s := k + jointHeight f g u) (by omega) (by omega) (by omega) hy hz
  exact ⟨h₅.symm.trans h₇, Nat.add_left_cancel (h₆.trans h₈.symm)⟩

variable {S : Finset F[X]} {idx : F[X] → ℕ}

/-- The sum is taken over actual witnesses with no repetitions of labels. -/
theorem pieces_le (hd : FamilyInDegree D S) (hf : f ∈ S) :
    ∑ g ∈ dedup k S idx f, (piece D k f g).card ≤
      (deletionEvent D k S idx (closePair k) f).card := by
  classical
  have hD := hd f hf
  have hw := (witnesses_dedup hd k idx).near hd hf
  have hdis : (dedup k S idx f : Set F[X]).PairwiseDisjoint (piece D k f) := by
    intro g hg u hu hne
    refine Finset.disjoint_left.mpr fun x hx hy => hne ?_
    obtain ⟨hg0, hgD, hgk⟩ := hw g hg
    obtain ⟨hu0, huD, huk⟩ := hw u hu
    obtain ⟨has, he⟩ := same_piece_label hD.1 hD.2 hg0 hgD hu0 huD hgk huk hx hy
    exact dedup_unique hg hu has he
  rw [← Finset.card_biUnion hdis]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨g, hg, hx⟩ := Finset.mem_biUnion.mp hx
  exact (deletionEvent_iff_dedup hd hf x).mpr ⟨g, hg, (trim_spec.mp hx).1⟩

end FunctionFieldLRC.Quadratic.Removal
