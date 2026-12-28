import FunctionFieldLRC.Quadratic.MarkNumerator

/-!
# Uniform numerator fibres

Over any subset of the image, the domain is in bijection with the product
of the kernel and that subset. For the reduced numerator, rank-nullity
identifies the kernel dimension with the degree of the common factor.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal Module

variable {F : Type*} [Field F]

private theorem mark_linear_preimage {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (L : V →ₗ[F] W) (U : Set W)
    (hU : U ⊆ (LinearMap.range L : Set W)) :
    Nat.card {z : V // L z ∈ U} = Nat.card (LinearMap.ker L) * Nat.card U := by
  classical
  choose lift hl using fun u : U => LinearMap.mem_range.mp (hU u.property)
  have hsum (t : LinearMap.ker L × U) : L (t.1.val + lift t.2) = t.2.val := by
    rw [map_add, LinearMap.mem_ker.mp t.1.property, hl, zero_add]
  let g : LinearMap.ker L × U → {z : V // L z ∈ U} :=
    fun t => ⟨t.1.val + lift t.2, by rw [hsum]; exact t.2.property⟩
  have hi : Function.Injective g := by
    rintro ⟨z, p⟩ ⟨u, q⟩ he
    have he' : z.val + lift p = u.val + lift q := congrArg Subtype.val he
    have hp : p = q := Subtype.ext ((hsum (z, p)).symm.trans
      ((congrArg L he').trans (hsum (u, q))))
    subst q
    exact Prod.ext (Subtype.ext (add_right_cancel he')) rfl
  have hs : Function.Surjective g := by
    rintro ⟨z, hz⟩
    let p : U := ⟨L z, hz⟩
    have hk : z - lift p ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker, map_sub, hl]
      exact sub_self _
    exact ⟨(⟨_, hk⟩, p), Subtype.ext (sub_add_cancel _ _)⟩
  exact (Nat.card_congr (Equiv.ofBijective g ⟨hi, hs⟩).symm).trans (Nat.card_prod _ _)

variable {f x : F[X]} {D k : ℕ}

theorem numerator_ker_finrank (hf : f ≠ 0) (hx : x ≠ 0) (hfD : f.natDegree = D)
    (hxD : x.natDegree ≤ D) :
    finrank F (LinearMap.ker ((numerator f x).domRestrict (degreeLT F D))) =
      (center f x).natDegree := by
  have hd := center_add_pairHeight hf hx (hxD.trans_eq hfD.symm)
  have h := ((numerator f x).domRestrict (degreeLT F D)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, numerator_map_degreeLT hf hx hfD hxD,
    finrank_eq_card_basis (degreeLT.basis F (pairHeight f x)),
    finrank_eq_card_basis (degreeLT.basis F D), Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- This version allows an arbitrary subset of all numerator values. -/
theorem numerator_preimage_card [Fintype F] (hf : f ≠ 0) (hx : x ≠ 0)
    (hfD : f.natDegree = D) (hxD : x.natDegree ≤ D)
    {U : Set F[X]} (hU : U ⊆ (degreeLT F (pairHeight f x) : Set F[X])) :
    Nat.card {z : degreeLT F D // numerator f x z.val ∈ U} =
      Fintype.card F ^ (center f x).natDegree * Nat.card U := by
  have hr : LinearMap.range ((numerator f x).domRestrict (degreeLT F D)) =
      degreeLT F (pairHeight f x) := by
    rw [LinearMap.range_domRestrict, numerator_map_degreeLT hf hx hfD hxD]
  refine (mark_linear_preimage ((numerator f x).domRestrict (degreeLT F D)) U
    (by rw [hr]; exact hU)).trans ?_
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    numerator_ker_finrank hf hx hfD hxD]

/-- Cardinality of the inverse image of a finite set of short numerators. -/
theorem numerator_count [Fintype F] (hf : f ≠ 0) (hx : x ≠ 0) (hfD : f.natDegree = D)
    (hxD : x.natDegree ≤ D) {U : Finset F[X]}
    (hU : ∀ p ∈ U, p ∈ degreeLT F (pairHeight f x - k)) :
    Nat.card {z : degreeLT F D // numerator f x z.val ∈ U} =
      Fintype.card F ^ (center f x).natDegree * U.card := by
  have hs : (U : Set F[X]) ⊆ (degreeLT F (pairHeight f x) : Set F[X]) :=
    fun p hp => degreeLT_mono (Nat.sub_le _ k) (hU p hp)
  refine (numerator_preimage_card hf hx hfD hxD hs).trans ?_
  change Fintype.card F ^ (center f x).natDegree * Nat.card U = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end FunctionFieldLRC.Quadratic.LinearRange
