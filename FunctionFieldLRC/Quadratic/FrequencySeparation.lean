import FunctionFieldLRC.Quadratic.ProjectBall

/-!
# Separation for sieved pairs

A model of a monic family has no distinct points at height zero.
On such a family the trimmed events of all pairs of height at most r
are disjoint at order r.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

variable [Fintype F] {n r : ℕ} {τ : F[X] → F[X]} {f : F[X]}

def Separated (E : Finset F[X]) : Prop :=
  ∀ f ∈ E, ∀ g ∈ E, f ≠ g → 0 < pairHeight f g

theorem monic_separated (h : S ⊆ standardCover F D) : Separated S := by
  intro f hf g hg hne
  have hmf := ((mem_standardCover F).mp (h hf)).1
  have hmg := ((mem_standardCover F).mp (h hg)).1
  by_contra! hz
  have he := height_add_center hmf.ne_zero hmg.ne_zero
  have h1 := associated_of_dvd_of_natDegree_le (center_left f g) hmf.ne_zero (by omega)
  have h2 := associated_of_dvd_of_natDegree_le (center_right f g) hmg.ne_zero (by omega)
  exact hne (eq_of_monic_of_associated hmf hmg (h1.symm.trans h2))

omit [Fintype F] in
open Classical in
theorem Preserves.separated (hp : Preserves n I τ) (hn : 0 < n)
    (hI : I ⊆ S) (hd : FamilyInDegree D S) (hs : Separated S)
    (ht : ∀ g ∈ I, τ g ≠ 0) : Separated (I.image τ) := by
  intro u hu v hv hne
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
  by_contra! hz
  apply (hs _ (hI hf) _ (hI hg) (ne_of_apply_ne τ hne)).not_ge
  apply height_of_singleton (hd _ (hI hf)).1 (hd _ (hI hg)).1
  exact (hp.inDirections_iff (u := [f]) hn (by simpa using hf) hg).mp
    (inDirections_singleton_of_height (ht _ hf) hz)

theorem sieve_separation (hf : f ≠ 0) (hdf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hdg : g.natDegree ≤ D)
    (hpos : 0 < pairHeight f g) (hh : pairHeight f g ≤ r)
    (x : CoeffSpace F (D + r)) (hx : x ∈ trim (D + r) r r f) (hy : event g r x) :
    False := by
  have he := height_add_center hf hg
  have hn := (event_sum (near_block_sum hf hg hh) x).mp ⟨(trim_spec.mp hx).1, hy⟩
  have h := (trim_rigid (s := r + pairHeight f g) hf (center_left f g)
    (by omega) (by omega) (by omega) hx hn).2
  omega

end
end FunctionFieldLRC.Quadratic.LinearRange
