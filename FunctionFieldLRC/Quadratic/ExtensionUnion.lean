import FunctionFieldLRC.Quadratic.CommonNumerator

/-!
# Comparing unions of extension events

Condition on the shorter numerator block obtained by multiplying g by
B. Every family of extension tests has the same intersection probability
as the corresponding family of near hits conditioned on hitting g.
Finite inclusion-exclusion transfers the assertion to a union.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal Numerator

private theorem union_split {Ω ι : Type*} [Finite Ω] (X : Ω → Prop)
    (E : ι → Ω → Prop) (J : Finset ι) (i : ι) [DecidableEq ι] :
    Nat.card {x // X x ∧ ∃ j ∈ insert i J, E j x} +
        Nat.card {x // (X x ∧ E i x) ∧ ∃ j ∈ J, E j x} =
      Nat.card {x // X x ∧ E i x} + Nat.card {x // X x ∧ ∃ j ∈ J, E j x} := by
  classical
  letI := Fintype.ofFinite Ω
  let A := Finset.univ.filter (fun x => X x ∧ E i x)
  let B := Finset.univ.filter (fun x => X x ∧ ∃ j ∈ J, E j x)
  have hu : Finset.univ.filter (fun x => X x ∧ ∃ j ∈ insert i J, E j x) = A ∪ B := by
    ext x
    simp [A, B, and_or_left]
  have hi : Finset.univ.filter (fun x => (X x ∧ E i x) ∧ ∃ j ∈ J, E j x) = A ∩ B := by
    ext x
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, hu, hi]
  exact Finset.card_union_add_card_inter A B

/-- Comparing simultaneous intersections also compares the unions.
The integer n is the ratio of the sizes of the two conditioning events. -/
theorem scale_union {Ω ι : Type*} [Finite Ω] {X Y : Ω → Prop}
    {E H : ι → Ω → Prop} {J : Finset ι} {n : ℕ}
    (hc : ∀ S ⊆ J, Nat.card {x // X x ∧ ∀ j ∈ S, E j x} =
      n * Nat.card {x // Y x ∧ ∀ j ∈ S, H j x}) :
    Nat.card {x // X x ∧ ∃ j ∈ J, E j x} =
      n * Nat.card {x // Y x ∧ ∃ j ∈ J, H j x} := by
  classical
  induction J using Finset.induction_on generalizing X Y with
  | empty => simp
  | @insert i J _ ih =>
    have hs := hc {i} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    simp only [Finset.mem_singleton, forall_eq] at hs
    have ht := ih (X := X) (Y := Y) fun S hS => hc S
      (hS.trans (Finset.subset_insert _ _))
    have hi := ih (X := fun x => X x ∧ E i x) (Y := fun x => Y x ∧ H i x) (by
      intro S hS
      simpa only [Finset.forall_mem_insert, and_assoc] using
        hc (insert i S) (Finset.insert_subset_insert i hS))
    apply Nat.add_right_cancel (m := Nat.card {x // (X x ∧ E i x) ∧ ∃ j ∈ J, E j x})
    rw [union_split X E, hs, ht, hi, ← Nat.mul_add, ← Nat.mul_add, union_split Y H]

variable {F : Type*} [Field F] {D k b : ℕ} {g B : F[X]} {J : Finset F[X]}

private theorem base_data (hg : g ≠ 0) (hdg : g.natDegree ≤ D)
    {h : F[X]} (hh : h ≠ 0) (hdh : h.natDegree ≤ D) :
    let a := g / center g h
    a ≠ 0 ∧ a ∣ g ∧ a.natDegree ≤ pairHeight g h ∧
      g.natDegree + (pairHeight g h - a.natDegree) ≤ D := by
  let a := g / center g h
  have he : center g h * a = g :=
    EuclideanDomain.mul_div_cancel' (center_ne hg _) (center_left _ _)
  have ha : a ≠ 0 := fun hz => hg (by rw [← he, hz, mul_zero])
  have had : a ∣ g := ⟨center g h, he.symm.trans (mul_comm _ _)⟩
  have ht := congrArg Polynomial.natDegree he
  rw [natDegree_mul (center_ne hg _) ha] at ht
  have hp := height_add_center hg hh
  refine ⟨ha, had, ?_, ?_⟩
  · change a.natDegree ≤ _
    omega
  · change g.natDegree + (pairHeight g h - a.natDegree) ≤ D
    omega

variable [Fintype F]

private theorem extension_tests (hg : g ≠ 0) (hdg : g.natDegree ≤ D)
    (hB : B ≠ 0) (hd : B.natDegree ≤ b) (hb : b ≤ k)
    (hJ : ∀ h ∈ J, h ≠ 0 ∧ h.natDegree ≤ D) :
    Nat.card {x : CoeffSpace F (D + k) // event (g * B) (k - b) x ∧
        ∀ h ∈ J, event (center g h * B) (k - b + pairHeight g h) x} *
      Fintype.card F ^ spanDegree g (fun h => g / center g h) (pairHeight g) J =
        Fintype.card F ^ (D + b) := by
  let A := fun h => g / center g h
  have hM := mul_ne_zero hg hB
  have hdeg := natDegree_mul hg hB
  have hn : (g * B).natDegree + (k - b) ≤ D + k := by omega
  have hp (h : F[X]) (hh : h ∈ J) := base_data hg hdg (hJ h hh).1 (hJ h hh).2
  have hA (h : F[X]) (hh : h ∈ J) : A h ≠ 0 ∧ A h ∣ g * B ∧ (A h).natDegree ≤ pairHeight g h := by
    obtain ⟨ha, had, hle, _⟩ := hp h hh
    exact ⟨ha, dvd_mul_of_dvd_left had _, hle⟩
  have hs (h : F[X]) (hh : h ∈ J) :
      (g * B).natDegree + (k - b) + (pairHeight g h - (A h).natDegree) ≤ D + k := by
    have ht : g.natDegree + (pairHeight g h - (A h).natDegree) ≤ D := (hp h hh).2.2.2
    omega
  have hc := group_count (b := pairHeight g) hM hA hs hn
  rw [event_card hM hn, show D + k - (k - b) = D + b by omega] at hc
  refine Eq.trans ?_ hc
  apply congrArg (· * Fintype.card F ^ spanDegree g A (pairHeight g) J)
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  refine and_congr_right fun _ => forall_congr' fun h => forall_congr' fun hh => ?_
  have ha := (hA h hh).1
  have he : (g * B) / A h = center g h * B := by
    apply mul_left_cancel₀ ha
    rw [EuclideanDomain.mul_div_cancel' ha (hA h hh).2.1, ← mul_assoc, mul_comm (A h)]
    exact congrArg (· * B) (EuclideanDomain.mul_div_cancel' (center_ne hg h)
      (center_left g h)).symm
  rw [he]

/-- A near neighbour corresponds to an extension with denominator
g / gcd(g,h), including the missing degree at infinity. Multiplication
by B changes the size of the ambient conditioning event by q^b and leaves
all the conditional intersection probabilities unchanged. -/
theorem extension_intersection (hg : g ≠ 0) (hdg : g.natDegree ≤ D)
    (hB : B ≠ 0) (hd : B.natDegree ≤ b) (hb : b ≤ k)
    (hJ : ∀ h ∈ J, h ≠ 0 ∧ h.natDegree ≤ D ∧ pairHeight g h ≤ k) :
    Nat.card {x : CoeffSpace F (D + k) // event (g * B) (k - b) x ∧
        ∀ h ∈ J, event (center g h * B) (k - b + pairHeight g h) x} =
      Fintype.card F ^ b *
        Nat.card {x : CoeffSpace F (D + k) // InKernel D k g x ∧ ∀ h ∈ J, InKernel D k h x} := by
  have hv (h : F[X]) (hh : h ∈ J) : h ≠ 0 ∧ h.natDegree ≤ D :=
    ⟨(hJ h hh).1, (hJ h hh).2.1⟩
  have hc := extension_tests hg hdg hB hd hb hv
  have hi := extension_tests hg hdg (B := 1) one_ne_zero (b := 0) (by simp) (Nat.zero_le k) hv
  simp only [mul_one, Nat.sub_zero, Nat.add_zero] at hi
  have he : Nat.card {x : CoeffSpace F (D + k) // InKernel D k g x ∧ ∀ h ∈ J, InKernel D k h x} =
      Nat.card {x : CoeffSpace F (D + k) // event g k x ∧
        ∀ h ∈ J, event (center g h) (k + pairHeight g h) x} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    rw [event_iff_inKernel hg hdg]
    refine and_congr_right fun hx => forall_congr' fun h => forall_congr' fun hh => ?_
    obtain ⟨hh0, hdH, hnear⟩ := hJ h hh
    rw [← removed_iff hg hdg hh0 hdH hnear, and_iff_right hx]
  apply mul_right_cancel₀
    (show Fintype.card F ^ spanDegree g (fun h => g / center g h) (pairHeight g) J ≠ 0 by
      positivity)
  rw [hc, he, mul_assoc, hi, pow_add, mul_comm]

/-- The comparison for the union of all earlier conflicting tests. -/
theorem extension_union (hg : g ≠ 0) (hdg : g.natDegree ≤ D)
    (hB : B ≠ 0) (hd : B.natDegree ≤ b) (hb : b < k)
    (hJ : ∀ h ∈ J, h ≠ 0 ∧ h.natDegree ≤ D ∧ pairHeight g h < k) :
    Nat.card {x : CoeffSpace F (D + k) // event (g * B) (k - b) x ∧
        ∃ h ∈ J, event (center g h * B) (k - b + pairHeight g h) x} =
      Fintype.card F ^ b *
        Nat.card {x : CoeffSpace F (D + k) // InKernel D k g x ∧ ∃ h ∈ J, InKernel D k h x} := by
  refine scale_union (E := fun h x => event (center g h * B) (k - b + pairHeight g h) x)
    (H := fun h x => InKernel D k h x) fun S hS =>
      extension_intersection hg hdg hB hd hb.le fun h hh => ?_
  obtain ⟨hh0, hdH, hnear⟩ := hJ h (hS hh)
  exact ⟨hh0, hdH, hnear.le⟩

end FunctionFieldLRC.Quadratic.LinearRange
