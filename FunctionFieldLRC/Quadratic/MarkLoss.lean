import FunctionFieldLRC.Quadratic.MarkNumeratorCount
import FunctionFieldLRC.Quadratic.MarkTag

/-!
# Losses from divisibility of the chart coordinate or the quotient

Cancelling P from z and f shortens the modulus. Cancelling P from x and
the quotient keeps the modulus and lowers the degree bound on the remainder.
Both counts follow from the same uniform preimage bound for reduced numerators.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal

variable {F : Type*} [Field F] {f x P z B T Q R : F[X]} {k : ℕ}

/-- Cancel a common multiplier from a division identity with a short error. -/
private theorem mark_cancel_residue (hp : P ≠ 0) (hb : B ≠ 0)
    (he : P * T = P * B * Q + R)
    (hr : R ∈ degreeLT F (B.natDegree + P.natDegree - k)) :
    T % B ∈ degreeLT F (B.natDegree - k) := by
  have he' : R = P * (T - B * Q) := by linear_combination -he
  have hs : T - B * Q ∈ degreeLT F (B.natDegree - k) := by
    by_cases hz : T - B * Q = 0
    · rw [hz]; exact Submodule.zero_mem _
    rw [he', mark_short (mul_ne_zero hp hz), natDegree_mul hp hz] at hr
    rw [mark_short hz]
    omega
  have hm : (T - B * Q) % B = T - B * Q := by
    rw [Polynomial.mod_eq_self_iff hb, degree_eq_natDegree hb]
    exact mem_degreeLT.mp (degreeLT_mono (Nat.sub_le _ k) hs)
  have h : T % B = (T - B * Q) % B := by
    apply Polynomial.mod_eq_of_dvd_sub
    rw [sub_sub_cancel]
    exact dvd_mul_right _ _
  rwa [h, hm]

private theorem mark_center_mod (f x : F[X]) : center f (x % f) ∣ center f x := by
  apply dvd_center.mpr
  refine ⟨center_left _ _, ?_⟩
  exact (dvd_add (center_right f (x % f))
    (dvd_mul_of_dvd_left (center_left f (x % f)) (x / f))).trans
      (dvd_of_eq (EuclideanDomain.mod_add_div x f))

variable [Fintype F]

private theorem mark_short_card (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (degreeLT F n) = Fintype.card F ^ n := by
  rw [Nat.card_congr (degreeLTEquiv F n).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The tested polynomial can have degree higher than the modulus. -/
theorem mark_hit_count (hf : f ≠ 0) (hk : 0 < k)
    (h : (center f x).natDegree + k ≤ f.natDegree) :
    Nat.card {z : degreeLT F f.natDegree //
      (z.val * x) % f ∈ degreeLT F (f.natDegree - k)} =
      Fintype.card F ^ (f.natDegree - k) := by
  let y := x % f
  have hD : 0 < f.natDegree := by omega
  have hy : y ≠ 0 := by
    intro h0
    have hd : f ∣ center f x := dvd_center.mpr ⟨dvd_refl _, EuclideanDomain.mod_eq_zero.mp h0⟩
    have hd' := natDegree_le_of_dvd hd (center_ne hf x)
    omega
  have hyD : y.natDegree ≤ f.natDegree := (natDegree_mod_lt x hD.ne').le
  have hh := center_add_pairHeight hf hy hyD
  have he : (center f y).natDegree ≤ (center f x).natDegree :=
    natDegree_le_of_dvd (mark_center_mod f x) (center_ne hf x)
  let U := degreeLT F (pairHeight f y - k)
  have hu : (U : Set F[X]) ⊆ (degreeLT F (pairHeight f y) : Set F[X]) :=
    degreeLT_mono (Nat.sub_le _ _)
  have hi (z : F[X]) : (z * x) % f ∈ degreeLT F (f.natDegree - k) ↔ numerator f y z ∈ U := by
    have hmod : (z * x) % f = (z * y) % f := by
      apply Polynomial.mod_eq_of_dvd_sub
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right
        (show f ∣ x - y from ⟨x / f, sub_eq_iff_eq_add'.mpr
          (EuclideanDomain.mod_add_div x f).symm⟩) _
    rw [hmod, ← chartPoint_inKernel_iff rfl hD hyD, chartPoint_numerator_iff rfl hD hy hyD]
  trans Nat.card {z : degreeLT F f.natDegree // numerator f y z.val ∈ (U : Set F[X])}
  · exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun z => hi z.val))
  refine (numerator_preimage_card hf hy rfl hyD hu).trans ?_
  change Fintype.card F ^ (center f y).natDegree * Nat.card (degreeLT F (pairHeight f y - k)) = _
  rw [mark_short_card, ← pow_add, show (center f y).natDegree + (pairHeight f y - k) =
    f.natDegree - k by omega]

/-- Removing a divisor P from z and f costs at least min(3,deg P)
powers of q. No primality assumption is needed. -/
theorem mark_loss_f (hf : f ≠ 0) (hx : x ≠ 0) (hxD : x.natDegree ≤ f.natDegree)
    (hk : 2 ≤ k) (h : 3 * k < pairHeight f x) (hp : P ≠ 0) (hd : P ∣ f) :
    Nat.card {z : degreeLT F f.natDegree //
      (z.val * x) % f ∈ degreeLT F (f.natDegree - k) ∧ P ∣ z.val} ≤
      Fintype.card F ^ (f.natDegree - k - min 3 P.natDegree) := by
  obtain ⟨B, hB⟩ := hd
  have hb : B ≠ 0 := (mul_ne_zero_iff.mp (hB ▸ hf : P * B ≠ 0)).2
  have hdeg : f.natDegree = P.natDegree + B.natDegree :=
    (congrArg natDegree hB).trans (natDegree_mul hp hb)
  let U := {z : degreeLT F f.natDegree //
    (z.val * x) % f ∈ degreeLT F (f.natDegree - k) ∧ P ∣ z.val}
  let V := {u : degreeLT F B.natDegree // (u.val * x) % B ∈ degreeLT F (B.natDegree - k)}
  have hmul (z : U) : P * (z.val.val / P) = z.val.val :=
    EuclideanDomain.mul_div_cancel' hp z.property.2
  have hs (z : U) : z.val.val / P ∈ degreeLT F B.natDegree := by
    by_cases hz : z.val.val / P = 0
    · rw [hz]; exact Submodule.zero_mem _
    have he := z.val.property
    rw [← hmul z, mark_short (mul_ne_zero hp hz), natDegree_mul hp hz] at he
    rw [mark_short hz]
    omega
  have hr (z : U) : (z.val.val / P * x) % B ∈ degreeLT F (B.natDegree - k) := by
    apply mark_cancel_residue (Q := z.val.val * x / f) (R := z.val.val * x % f) hp hb
    · rw [← mul_assoc, hmul, ← hB, add_comm, EuclideanDomain.mod_add_div]
    · rw [Nat.add_comm B.natDegree, ← hdeg]
      exact z.property.1
  let g : U → V := fun z => ⟨⟨z.val.val / P, hs z⟩, hr z⟩
  have hi : Function.Injective g := by
    intro z u he
    have hv : z.val.val / P = u.val.val / P :=
      congrArg (fun v : V => v.val.val) he
    exact Subtype.ext (Subtype.ext (by rw [← hmul z, ← hmul u, hv]))
  letI : Finite (degreeLT F B.natDegree) :=
    Finite.of_injective _ (degreeLTEquiv F B.natDegree).injective
  refine (Nat.card_le_card_of_injective g hi).trans ?_
  by_cases hsmall : P.natDegree < k + 3
  · have hh := center_add_pairHeight hf hx hxD
    have hc : center B x ∣ center f x :=
      dvd_center.mpr ⟨(center_left _ _).trans (hB ▸ dvd_mul_left _ _), center_right _ _⟩
    have hl := natDegree_le_of_dvd hc (center_ne hf x)
    refine (mark_hit_count hb (by omega : 0 < k)
      (by omega : (center B x).natDegree + k ≤ B.natDegree)).le.trans ?_
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · refine (Nat.card_le_card_of_injective (fun z : V => z.val) Subtype.val_injective).trans ?_
    rw [mark_short_card]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

/-- If P divides x and its quotient by f after multiplication by z, cancelling
P leaves an extra deg P vanishing conditions on the remainder. -/
theorem mark_loss_x (hf : f ≠ 0) (hx : x ≠ 0) (hxD : x.natDegree ≤ f.natDegree)
    (hk : 2 ≤ k) (h : 3 * k < pairHeight f x) (hp : P ≠ 0) (hd : P ∣ x)
    (hpD : P.natDegree ≤ k) :
    Nat.card {z : degreeLT F f.natDegree //
      (z.val * x) % f ∈ degreeLT F (f.natDegree - k) ∧ P ∣ (z.val * x / f)} ≤
      Fintype.card F ^ (f.natDegree - k - P.natDegree) := by
  obtain ⟨b, hb⟩ := hd
  have hh := center_add_pairHeight hf hx hxD
  have hc : center f b ∣ center f x :=
    dvd_center.mpr ⟨center_left _ _, (center_right _ _).trans (hb ▸ dvd_mul_left _ _)⟩
  have hl := natDegree_le_of_dvd hc (center_ne hf x)
  have hn : (center f b).natDegree + (k + P.natDegree) ≤ f.natDegree := by omega
  rw [Nat.sub_sub, ← mark_hit_count hf (by omega : 0 < k + P.natDegree) hn]
  have hr (z : F[X]) (hz : (z * x) % f ∈ degreeLT F (f.natDegree - k) ∧ P ∣ (z * x / f)) :
      (z * b) % f ∈ degreeLT F (f.natDegree - (k + P.natDegree)) := by
    obtain ⟨Q, hQ⟩ := hz.2
    apply mark_cancel_residue (Q := Q) (R := z * x % f) hp hf
    · rw [mul_left_comm P z, ← hb, mul_comm P f, mul_assoc f, ← hQ, add_comm,
        EuclideanDomain.mod_add_div]
    · rw [show f.natDegree + P.natDegree - (k + P.natDegree) = f.natDegree - k by omega]
      exact hz.1
  letI : Finite (degreeLT F f.natDegree) :=
    Finite.of_injective _ (degreeLTEquiv F f.natDegree).injective
  refine Nat.card_le_card_of_injective (fun z => ⟨z.val, hr z.val.val z.property⟩) ?_
  intro z u he
  have hev := congrArg Subtype.val he
  exact Subtype.ext hev

end FunctionFieldLRC.Quadratic.LinearRange
