import FunctionFieldLRC.Basic

/-!
# The homogeneous least common multiple of frequent factors

A factor is frequent if it divides at least half of the family.
For q ≥ 4R + 1 the dichotomy raises this frequency to at least three
quarters, so the intersection of two frequent fibres is frequent.
Maximizing total degree therefore yields a common multiple of all
frequent factors, including their multiplicities at infinity.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F]

/-- Divisibility by P in the affine chart and by the r-th power of the
factor at infinity in the degree-D homogenization. -/
noncomputable def homogeneousFibre (D : ℕ) (S : Finset F[X]) (P : F[X]) (r : ℕ) :
    Finset F[X] := by
  classical
  exact S.filter fun g => P ∣ g ∧ g.natDegree + r ≤ D

variable {D : ℕ} {S : Finset F[X]} {P Q g : F[X]} {r s : ℕ}

@[simp] theorem mem_homogeneousFibre :
    g ∈ homogeneousFibre D S P r ↔ g ∈ S ∧ P ∣ g ∧ g.natDegree + r ≤ D := by
  classical
  exact Finset.mem_filter

theorem homogeneousFibre_subset : homogeneousFibre D S P r ⊆ S :=
  fun _ hg => (mem_homogeneousFibre.mp hg).1

open Classical in
theorem homogeneousFibre_lcm :
    homogeneousFibre D S (GCDMonoid.lcm P Q) (max r s) =
      homogeneousFibre D S P r ∩ homogeneousFibre D S Q s := by
  ext g
  have hmax : g.natDegree + max r s ≤ D ↔ g.natDegree + r ≤ D ∧ g.natDegree + s ≤ D := by omega
  simp only [mem_homogeneousFibre, Finset.mem_inter, lcm_dvd_iff, hmax]
  tauto

theorem frequent_degree (hD : FamilyInDegree D S) (hpos : 0 < S.card)
    (hi : S.card ≤ 2 * (homogeneousFibre D S P r).card) :
    P ≠ 0 ∧ P.natDegree + r ≤ D := by
  obtain ⟨g, hg⟩ := Finset.card_pos.mp (show 0 < (homogeneousFibre D S P r).card from by omega)
  obtain ⟨hS, hp, hr⟩ := mem_homogeneousFibre.mp hg
  have hg0 := (hD g hS).1
  exact ⟨ne_zero_of_dvd_ne_zero hg0 hp,
    (Nat.add_le_add_right (natDegree_le_of_dvd hp hg0) r).trans hr⟩

theorem fourth_bound {q R n N : ℕ} (hr : 0 < R) (hq : 4 * R + 1 ≤ q)
    (h : n * (q - 1) ≤ R * N) : 4 * n ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    R * (4 * n) = n * (4 * R) := by ring
    _ ≤ n * (q - 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := h

private theorem frequent_estimates {q N n R : ℕ} (hpos : 0 < N) (hr : 0 < R)
    (hq : 4 * R + 1 ≤ q)
    (hd : n * (q - 1) ≤ R * N ∨ (N - n) * (q - 1) ≤ R * N)
    (hi : N ≤ 2 * n) : (N - n) * (q - 1) ≤ R * N ∧ 3 * N ≤ 4 * n := by
  rcases hd with h | h
  · have := fourth_bound hr hq h
    omega
  · have := fourth_bound hr hq h
    exact ⟨h, by omega⟩

variable [Fintype F]

/-- A frequent homogeneous factor containing every other frequent factor,
with the explicit bound on the number of exceptional speeds. -/
theorem exists_frequent_lcm {R : ℕ} (hD : FamilyInDegree D S) (hpos : 0 < S.card)
    (hr : 0 < R) (hq : 4 * R + 1 ≤ Fintype.card F)
    (hd : ∀ P : F[X], P ≠ 0 → ∀ r : ℕ,
      (homogeneousFibre D S P r).card * (Fintype.card F - 1) ≤ R * S.card ∨
      (S.card - (homogeneousFibre D S P r).card) * (Fintype.card F - 1) ≤ R * S.card) :
    ∃ (P : F[X]) (r : ℕ), P ≠ 0 ∧
      (S.card - (homogeneousFibre D S P r).card) * (Fintype.card F - 1) ≤ R * S.card ∧
      ∀ Q : F[X], Q ≠ 0 → ∀ s : ℕ, S.card ≤ 2 * (homogeneousFibre D S Q s).card →
        Q ∣ P ∧ s ≤ r := by
  classical
  let attainable (d : ℕ) := ∃ (P : F[X]) (r : ℕ), P.natDegree + r = d ∧
    S.card ≤ 2 * (homogeneousFibre D S P r).card
  have h₀ : attainable 0 := by
    have hfull : homogeneousFibre D S 1 0 = S := by
      ext g
      simp only [mem_homogeneousFibre, one_dvd, Nat.add_zero, true_and]
      exact ⟨And.left, fun hg => ⟨hg, (hD g hg).2⟩⟩
    exact ⟨1, 0, by simp, by rw [hfull]; omega⟩
  obtain ⟨P, r, hmax, hi⟩ := Nat.findGreatest_spec (Nat.zero_le D) h₀
  have hp := (frequent_degree hD hpos hi).1
  obtain ⟨hb, hI⟩ := frequent_estimates hpos hr hq (hd P hp r) hi
  refine ⟨P, r, hp, hb, ?_⟩
  intro Q hQ s hj
  have hJ := (frequent_estimates hpos hr hq (hd Q hQ s) hj).2
  let L := GCDMonoid.lcm P Q
  have hL : S.card ≤ 2 * (homogeneousFibre D S L (max r s)).card := by
    dsimp only [L]
    rw [homogeneousFibre_lcm]
    have hu : (homogeneousFibre D S P r ∪ homogeneousFibre D S Q s).card ≤ S.card :=
      Finset.card_le_card (Finset.union_subset homogeneousFibre_subset homogeneousFibre_subset)
    have := Finset.card_union_add_card_inter (homogeneousFibre D S P r) (homogeneousFibre D S Q s)
    omega
  obtain ⟨hL₀, hLD⟩ := frequent_degree hD hpos hL
  have hle : L.natDegree + max r s ≤ P.natDegree + r := by
    rw [hmax]
    exact Nat.le_findGreatest hLD (show attainable _ from ⟨L, max r s, rfl, hL⟩)
  have hPL : P ∣ L := dvd_lcm_left _ _
  have hdeg := natDegree_le_of_dvd hPL hL₀
  have ha := associated_of_dvd_of_natDegree_le hPL hL₀ (by omega)
  exact ⟨(dvd_lcm_right P Q).trans ha.symm.dvd, by omega⟩

end FunctionFieldLRC.Quadratic.LinearRange

