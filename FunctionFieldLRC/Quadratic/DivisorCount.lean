import FunctionFieldLRC.Quadratic.Upper

/-!
# Binomial bounds for projective divisors

Over the algebraic closure a monic divisor is determined by a submultiset
of roots, with repetitions retained. For a homogeneous form we add the
missing degree as copies of the point at infinity. This gives the divisor
factor in the weighted count in Section 2, even for inseparable polynomials.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial

variable {F : Type*} [Field F] {f p q : F[X]} {S : Finset F[X]} {N d j : ℕ}

noncomputable section

/-- A homogeneous form of assigned degree N, in the chart where its
dehomogenization is f, has N - natDegree f roots at infinity. -/
def projectiveRoots (N : ℕ) (f : F[X]) : Multiset (Option (AlgebraicClosure F)) :=
  (f.map (algebraMap F (AlgebraicClosure F))).roots.map some +
    Multiset.replicate (N - f.natDegree) none

theorem card_projectiveRoots (hN : f.natDegree ≤ N) :
    (projectiveRoots N f).card = N := by
  rw [projectiveRoots, Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
    IsAlgClosed.card_roots_map_eq_natDegree_of_injective f (algebraMap F _).injective,
    Nat.add_sub_of_le hN]

/-- Removing the points at infinity recovers all affine roots. -/
theorem projectiveRoots_affine (n : ℕ) (p : F[X]) :
    (projectiveRoots n p).filterMap id = (p.map (algebraMap F (AlgebraicClosure F))).roots := by
  have hnone (k : ℕ) :
      (Multiset.replicate k (none : Option (AlgebraicClosure F))).filterMap id = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Multiset.replicate_succ, Multiset.filterMap_cons_none _ _ rfl, ih]
  rw [projectiveRoots, Multiset.filterMap_add, Multiset.filterMap_map, hnone,
    add_zero, Function.id_comp, Multiset.filterMap_some]

/-- Multiplicities recover a monic polynomial without separability assumptions. -/
theorem eq_of_projectiveRoots_eq (hp : p.Monic) (hq : q.Monic)
    (heq : projectiveRoots d p = projectiveRoots d q) : p = q := by
  let a := algebraMap F (AlgebraicClosure F)
  have hr := congrArg (Multiset.filterMap id) heq
  rw [projectiveRoots_affine, projectiveRoots_affine] at hr
  apply Polynomial.map_injective a a.injective
  calc
    p.map a = ((p.map a).roots.map (fun x => X - C x)).prod :=
      (IsAlgClosed.splits _).eq_prod_roots_of_monic (hp.map a)
    _ = ((q.map a).roots.map (fun x => X - C x)).prod := by
      change (p.map a).roots = (q.map a).roots at hr
      rw [hr]
    _ = q.map a := ((IsAlgClosed.splits _).eq_prod_roots_of_monic (hq.map a)).symm

theorem projectiveRoots_le (hf : f ≠ 0) (hp : p ∣ f)
    (hinf : d - p.natDegree ≤ N - f.natDegree) :
    projectiveRoots d p ≤ projectiveRoots N f :=
  add_le_add (Multiset.map_le_map (Polynomial.roots.le_of_dvd
    (Polynomial.map_ne_zero hf) (Polynomial.map_dvd _ hp)))
    ((Multiset.replicate_le_replicate _).mpr hinf)

/-- Bound a family of distinct projective divisors of assigned degree d.
The final hypothesis is divisibility at the point at infinity. -/
theorem card_homogeneous_divisors_le (hf : f ≠ 0) (hN : f.natDegree ≤ N)
    (hS : ∀ p ∈ S, p.Monic ∧ p ∣ f ∧ p.natDegree ≤ d ∧
      d - p.natDegree ≤ N - f.natDegree) :
    S.card ≤ N.choose d := by
  classical
  let M := Multiset.powersetCard d (projectiveRoots N f)
  calc
    S.card ≤ M.toFinset.card := by
      apply Finset.card_le_card_of_injOn (projectiveRoots d)
      · intro p hp
        obtain ⟨_, hdvd, hd, hi⟩ := hS p hp
        exact Multiset.mem_toFinset.mpr (Multiset.mem_powersetCard.mpr
          ⟨projectiveRoots_le hf hdvd hi, card_projectiveRoots hd⟩)
      · intro p hp q hq heq
        exact eq_of_projectiveRoots_eq (hS p hp).1 (hS q hq).1 heq
    _ ≤ M.card := Multiset.toFinset_card_le M
    _ = N.choose d := by
      unfold M
      rw [Multiset.card_powersetCard, card_projectiveRoots hN]

/-- A degree-n polynomial has at most n choose d monic divisors of degree d. -/
theorem card_monic_divisors_le (hf : f ≠ 0)
    (hS : ∀ p ∈ S, p.Monic ∧ p ∣ f ∧ p.natDegree = d) :
    S.card ≤ f.natDegree.choose d := by
  apply card_homogeneous_divisors_le hf le_rfl
  intro p hp
  obtain ⟨hm, hd, hdeg⟩ := hS p hp
  exact ⟨hm, hd, hdeg.le, by omega⟩

variable [Fintype F]

/-- Count the possible projective denominators of assigned degree j which
have a common homogeneous divisor of degree d with the prescribed form f.
The remaining factor is an arbitrary projective form of degree j - d. -/
theorem card_denominators_with_divisor_le (hf : f ≠ 0) (hN : f.natDegree ≤ N)
    (hS : ∀ C ∈ S, C.Monic ∧ C.natDegree ≤ j ∧
      ∃ p : F[X], p.Monic ∧ p ∣ f ∧ p.natDegree ≤ d ∧
        d - p.natDegree ≤ N - f.natDegree ∧ p ∣ C ∧ d - p.natDegree ≤ j - C.natDegree) :
    S.card ≤ N.choose d * projectiveThreshold (Fintype.card F) (j - d) := by
  classical
  let D := (standardCover F d).filter (fun p => p ∣ f ∧ d - p.natDegree ≤ N - f.natDegree)
  have hD : D.card ≤ N.choose d := by
    apply card_homogeneous_divisors_le hf hN
    intro p hp
    obtain ⟨hs, hdvd, hi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm, hd⟩ := (mem_standardCover F).mp hs
    exact ⟨hm, hdvd, hd, hi⟩
  let T := D ×ˢ standardCover F (j - d)
  have hsub : S ⊆ T.image (fun z => z.1 * z.2) := by
    intro C hC
    obtain ⟨hm, hj, p, hp, hpf, hpd, hpi, ⟨r, hr⟩, hinf⟩ := hS C hC
    have hpD : p ∈ D :=
      Finset.mem_filter.mpr ⟨(mem_standardCover F).mpr ⟨hp, hpd⟩, hpf, hpi⟩
    have hrm : r.Monic := hp.of_mul_monic_left (hr ▸ hm)
    have hdeg : C.natDegree = p.natDegree + r.natDegree := by
      rw [hr, natDegree_mul hp.ne_zero hrm.ne_zero]
    have hrS : r ∈ standardCover F (j - d) :=
      (mem_standardCover F).mpr ⟨hrm, by omega⟩
    exact Finset.mem_image.mpr ⟨(p, r), Finset.mem_product.mpr ⟨hpD, hrS⟩, hr.symm⟩
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_image_le.trans
  unfold T
  rw [Finset.card_product, card_standardCover]
  exact Nat.mul_le_mul_right _ hD

/-- The same denominator bound summed over a set of allowed common degrees.
A denominator with several choices of d is counted at least once. -/
theorem card_denominators_with_divisor_degrees_le (hf : f ≠ 0) (hN : f.natDegree ≤ N)
    (R : Finset ℕ)
    (hS : ∀ C ∈ S, C.Monic ∧ C.natDegree ≤ j ∧ ∃ d ∈ R,
      ∃ p : F[X], p.Monic ∧ p ∣ f ∧ p.natDegree ≤ d ∧
        d - p.natDegree ≤ N - f.natDegree ∧ p ∣ C ∧ d - p.natDegree ≤ j - C.natDegree) :
    S.card ≤ ∑ d ∈ R, N.choose d * projectiveThreshold (Fintype.card F) (j - d) := by
  classical
  let T (d : ℕ) := S.filter (fun C => ∃ p : F[X], p.Monic ∧ p ∣ f ∧ p.natDegree ≤ d ∧
    d - p.natDegree ≤ N - f.natDegree ∧ p ∣ C ∧ d - p.natDegree ≤ j - C.natDegree)
  have hsub : S ⊆ R.biUnion T := by
    intro C hC
    obtain ⟨_, _, d, hd, hp⟩ := hS C hC
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hC, hp⟩⟩
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_biUnion_le.trans
  refine Finset.sum_le_sum fun d _ => card_denominators_with_divisor_le hf hN ?_
  intro C hC
  obtain ⟨hCS, hp⟩ := Finset.mem_filter.mp hC
  exact ⟨(hS C hCS).1, (hS C hCS).2.1, hp⟩

end

end FunctionFieldLRC.Quadratic
