import FunctionFieldLRC.Quadratic.PrimitiveThin

/-!
# Clearing separated prime-power frequencies

After clearing every prime power present on at least one hundredth
of the indices, a prime in the remaining denominator occurs exactly
on the first uncleared power layer. The frequency gap makes all these
layers sparse. Assigning a further a degrees at infinity clears that
place completely, for a total cost of at most 101 a.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial BlockIntersection

variable {F ι : Type*} [Field F] [Fintype ι] {U : Finset F[X]} {E : F[X] → F[X]}
    {a R D : ℕ} {b : ι → F[X]} {w : ι → ℕ}

theorem residual_power_layer [DecidableEq F] (U : Finset F[X]) (E : F[X] → F[X])
    {M P : F[X]} (hm : M ≠ 0) (hp : Irreducible P) :
    ∃ e : ℕ, denomIndices U (reducedDenom E M) P = denomIndices U E (P ^ (e + 1)) := by
  classical
  let test := fun e : ℕ => P ^ e ∣ M
  let e := Nat.findGreatest test M.natDegree
  have he : P ^ e ∣ M :=
    Nat.findGreatest_spec (P := test) (Nat.zero_le _) (by simp [test])
  have hmiss : ¬ P ^ (e + 1) ∣ M := by
    intro hs
    have hbound := natDegree_le_of_dvd hs hm
    rw [natDegree_pow] at hbound
    have hb := (Nat.le_mul_of_pos_right _ hp.natDegree_pos).trans hbound
    exact Nat.findGreatest_is_greatest (P := test) (Nat.lt_succ_self e) hb hs
  refine ⟨e, Finset.Subset.antisymm ?_ (denomIndices_subset_of_missing_power U E hm hp hmiss)⟩
  intro g hg
  obtain ⟨hg, hd⟩ := mem_denomIndices.mp hg
  exact mem_denomIndices.mpr ⟨hg, new_power_dvd hm hp
    (by rw [pow_succ]; exact mul_dvd_mul he (dvd_refl P)) hmiss hd⟩

open Classical in
theorem label_clearing (hU : U.Nonempty) (_ha : 0 < a) (hR : 1000 * a ≤ R)
    (hdeg : ∀ g ∈ U, E g ≠ 0 ∧ (E g).natDegree ≤ a)
    (hgap : ∀ P : F[X], Irreducible P → ∀ e : ℕ,
      let t := (denomIndices U E (P ^ (e + 1))).card
      R * t < U.card ∨ U.card ≤ 100 * t) :
    ∃ M : F[X], M ≠ 0 ∧ M.natDegree ≤ 100 * a ∧
      ∀ P : F[X], Irreducible P →
        1000 * a * (denomIndices U (reducedDenom E M) P).card < U.card := by
  classical
  obtain ⟨M, hm, hcost, hs⟩ := clear_denominators_reciprocal hU
    (fun g hg => (hdeg g hg).1) (fun g hg => (hdeg g hg).2) (by decide : 0 < 100)
  refine ⟨M, hm, hcost, ?_⟩
  intro P hp
  obtain ⟨e, he⟩ := residual_power_layer U E hm hp
  have h := hs P hp
  rw [he] at h ⊢
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hR) ((hgap P hp e).resolve_right h.not_ge)

theorem label_rational_blocks {e : F[X] → ℕ} {A : F[X] → ι → F[X]}
    (h : ∀ g ∈ U, e g ≤ a ∧ Reduced b w 0 g (e g) (E g) (A g)) :
    RationalBlocks U b w E a := by
  intro g hg
  obtain ⟨he, hr⟩ := h g hg
  refine ⟨hr.ne, hr.den.trans he, A g, fun i => ?_, (mul_comm _ _).trans hr.eqn.symm⟩
  have := hr.num i
  omega

/-- All reduced denominators attain their assigned degree after clearing infinity. -/
theorem label_primitive (h : RationalBlocks U b w E a) (hU : U.Nonempty)
    (ha : 0 < a) (hR : 1000 * a ≤ R)
    (hgap : ∀ P : F[X], Irreducible P → ∀ e : ℕ,
      let t := (denomIndices U E (P ^ (e + 1))).card
      R * t < U.card ∨ U.card ≤ 100 * t) :
    ∃ (M : F[X]) (s : ℕ) (B : F[X] → F[X]) (A : F[X] → ι → F[X]),
      M ≠ 0 ∧ M.natDegree ≤ s ∧ s ≤ 101 * a ∧
      (∀ g ∈ U, (B g).natDegree ≤ a ∧
        Reduced b w s (M * g) (B g).natDegree (B g) (A g)) ∧
      (∀ P : F[X], Irreducible P → 1000 * a * (denomIndices U B P).card < U.card) := by
  classical
  obtain ⟨M, hm, hcost, hp⟩ := label_clearing hU ha hR
    (fun g hg => ⟨(h g hg).1, (h g hg).2.1⟩) hgap
  let s := M.natDegree + a
  let T := reducedDenom E M
  have hred (g : F[X]) (hg : g ∈ U) :
      ∃ (C : F[X]) (V : ι → F[X]), C ∣ T g ∧ C.natDegree ≤ a ∧
        Reduced b w s (M * g) C.natDegree C V := by
    obtain ⟨hn, hd, A, hA, he⟩ := h g hg
    have hta : (T g).natDegree ≤ a := by
      have hdeg := homogeneous_degree_after_clearing hn hd M a
      unfold T reducedDenom
      omega
    have hr : BlockIntersection.Rep b w s (M * g) (T g).natDegree (T g)
        (fun i => A i * (M / gcd (E g) M)) := by
      refine ⟨left_div_gcd_ne_zero hn, le_rfl, ?_, ?_⟩
      · intro i
        have hnum := (homogeneous_numerator_after_clearing hn hm hd (hA i) a).2.2
        simpa [s, T, reducedDenom, Nat.sub_eq_zero_of_le (Nat.sub_le a (E g).natDegree)]
          using hnum
      · simp only [← mul_assoc, ← Finset.sum_mul, ← he]
        have hh := (homogeneous_numerator_after_clearing (A := 1) (s := 0) hn hm hd
          (by simp) a).2.1
        simp only [one_mul] at hh
        change E g * g * (M / gcd (E g) M) = M * g * (E g / gcd (E g) M)
        calc
          _ = (M / gcd (E g) M * E g) * g := by ac_rfl
          _ = _ := by rw [hh]; ac_rfl
    obtain ⟨c, C, V, hle, hdiv, hdeg, hr'⟩ := reduce_divisor hr
    have heq : c = C.natDegree := by have := hr'.den; omega
    subst c
    exact ⟨C, V, hdiv, hle.trans hta, hr'⟩
  choose! B A hB using hred
  refine ⟨M, s, B, A, hm, Nat.le_add_right _ _, by unfold s; omega, ?_, ?_⟩
  · exact fun g hg => (hB g hg).2
  · intro P hP
    apply lt_of_le_of_lt _ (hp P hP)
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro g hg
    obtain ⟨hg, hd⟩ := mem_denomIndices.mp hg
    exact mem_denomIndices.mpr ⟨hg, hd.trans (hB g hg).1⟩

theorem label_thin (h : RationalBlocks U b w E a) (hU : U.Nonempty)
    (ha : 0 < a) (hR : 1000 * a ≤ R)
    (hgap : ∀ P : F[X], Irreducible P → ∀ e : ℕ,
      let t := (denomIndices U E (P ^ (e + 1))).card
      R * t < U.card ∨ U.card ≤ 100 * t) :
    ThinDenominators U b w a (1000 * a) := by
  obtain ⟨M, s, B, A, hm, hms, hs, hr, hp⟩ := label_primitive h hU ha hR hgap
  refine ⟨M, s, B, fun g => (B g).natDegree, hm, hms,
    hs.trans (Nat.mul_le_mul_right _ (by omega)), ?_, hp, ?_⟩
  · intro g hg
    obtain ⟨hd, hrep⟩ := hr g hg
    exact ⟨hrep.ne, le_rfl, hd, A g, hrep.num, (mul_comm _ _).trans hrep.eqn.symm⟩
  · simp [Finset.card_pos.mpr hU]

open Classical in
theorem label_primitive_image (h : RationalBlocks U b w E a) (hU : U.Nonempty)
    (ha : 0 < a) (hR : 1000 * a ≤ R)
    (hgap : ∀ P : F[X], Irreducible P → ∀ e : ℕ,
      let t := (denomIndices U E (P ^ (e + 1))).card
      R * t < U.card ∨ U.card ≤ 100 * t) (hd : FamilyInDegree D U) :
    ∃ (M : F[X]) (s : ℕ) (B : F[X] → F[X]) (e : F[X] → ℕ) (A : F[X] → ι → F[X]),
      let V := U.image (fun g => M * g)
      M ≠ 0 ∧ M.natDegree ≤ s ∧ s ≤ 101 * a ∧ FamilyInDegree (D + s) V ∧
      (∀ g ∈ V, e g ≤ a ∧ Reduced b w s g (e g) (B g) (A g)) ∧
      (∀ P : F[X], Irreducible P → 1000 * a * (denomIndices V B P).card < V.card) ∧
      1000 * a * (V.filter (fun g => (B g).natDegree < e g)).card < V.card := by
  classical
  obtain ⟨M, s, B, A, hm, hms, hs, hr, hp⟩ := label_primitive h hU ha hR hgap
  let j : F[X] → F[X] := fun g => M * g
  have hj : Function.Injective j := mul_right_injective₀ hm
  let r := Function.invFun j
  have hleft (g : F[X]) : r (j g) = g := Function.leftInverse_invFun hj g
  have hcard := Finset.card_image_of_injective U hj
  refine ⟨M, s, B ∘ r, fun g => (B (r g)).natDegree, A ∘ r, hm, hms, hs, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hg0, hdg⟩ := hd g hg
    exact ⟨mul_ne_zero hm hg0, natDegree_mul_le.trans (by omega)⟩
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    simp only [Function.comp_apply, show r (M * g) = g from hleft g]
    exact hr g hg
  · intro P hP
    change 1000 * a * (denomIndices (U.image j) (B ∘ r) P).card < (U.image j).card
    have hsub : denomIndices (U.image j) (B ∘ r) P ⊆ (denomIndices U B P).image j := by
      intro x hx
      obtain ⟨hx, hpx⟩ := mem_denomIndices.mp hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      rw [Function.comp_apply, hleft] at hpx
      exact Finset.mem_image_of_mem _ (mem_denomIndices.mpr ⟨hg, hpx⟩)
    rw [hcard]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans
      Finset.card_image_le)) (hp P hP)
  · have hpos : 0 < (U.image j).card := hcard.symm ▸ Finset.card_pos.mpr hU
    simpa [Function.comp_apply, j] using hpos

end FunctionFieldLRC.Quadratic.LinearRange
