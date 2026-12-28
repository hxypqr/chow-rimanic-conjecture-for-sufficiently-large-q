import FunctionFieldLRC.Quadratic.MarkSingleBase
import FunctionFieldLRC.Quadratic.MarkLoss
import FunctionFieldLRC.Quadratic.MarkTypicalCount

/-!
# First moment of a single mark

For a typical pair, the numerator count supplies the main term. The union
bound over degree-one and degree-two primes uses the two typicality bounds.
At larger primes the saving of three powers absorbs the full degree bound.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal

variable {F : Type*} [Field F] [Fintype F] {D k J n : ℕ} {f x : F[X]}

private theorem mark_prime_sum (hf : f ≠ 0) (hD : f.natDegree ≤ Fintype.card F ^ 2)
    (hl : markOmega 1 f ≤ 10 ^ 14) (hq : markOmega 2 f ≤ 10 ^ 14 * Fintype.card F)
    (hn : 3 ≤ n) :
    (∑ p ∈ primeSupport f, Fintype.card F ^ (n - min 3 p.natDegree)) ≤
      10 ^ 15 * Fintype.card F ^ (n - 1) := by
  let q := Fintype.card F
  calc
    _ ≤ ∑ p ∈ primeSupport f,
        ((if min p.natDegree 4 = 1 then q ^ (n - 1) else 0) +
        (if min p.natDegree 4 = 2 then q ^ (n - 2) else 0) + q ^ (n - 3)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hd := ((mem_primeSupport hf).mp hp).2.1.natDegree_pos
      by_cases h1 : p.natDegree = 1
      · simp [h1, q]
      by_cases h2 : p.natDegree = 2
      · simp [h2, q]
      rw [min_eq_left (by omega : 3 ≤ p.natDegree)]
      exact Nat.le_add_left _ _
    _ = markOmega 1 f * q ^ (n - 1) + markOmega 2 f * q ^ (n - 2) +
        (primeSupport f).card * q ^ (n - 3) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.sum_const]
      simp only [smul_eq_mul, markOmega]
    _ ≤ 10 ^ 14 * q ^ (n - 1) + 10 ^ 14 * q * q ^ (n - 2) + q ^ 2 * q ^ (n - 3) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_right _ hq))
        (Nat.mul_le_mul_right _ ((primeSupport_le hf).trans hD))
    _ ≤ 10 ^ 15 * q ^ (n - 1) := by
      rw [mul_assoc (10 ^ 14) q, ← pow_succ', ← pow_add, show n - 2 + 1 = n - 1 by omega,
        show 2 + (n - 3) = n - 1 by omega]
      omega

private theorem single_union {α β : Type*} [Finite α]
    (A M : α → Prop) (S T : Finset β) (U V : β → α → Prop)
    (h : ∀ z, A z → (∀ p ∈ S, ¬ U p z) → (∀ p ∈ T, ¬ V p z) → M z) :
    Nat.card {z // A z} ≤ Nat.card {z // M z} +
      (∑ p ∈ S, Nat.card {z // U p z}) + ∑ p ∈ T, Nat.card {z // V p z} := by
  classical
  letI := Fintype.ofFinite α
  let events (P : α → Prop) := Finset.univ.filter P
  have he (P : α → Prop) : Nat.card {z // P z} = (events P).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let B := S.biUnion (fun p => events (U p))
  let C := T.biUnion (fun p => events (V p))
  have hs : events A ⊆ events M ∪ B ∪ C := by
    intro z hz
    by_cases hb : z ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
    by_cases hc : z ∈ C
    · exact Finset.mem_union_right _ hc
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    obtain ⟨hu, ha⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hu, h z ha
      (fun p hp hz => hb (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hu, hz⟩⟩))
      (fun p hp hz => hc (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hu, hz⟩⟩))⟩
  simp only [he]
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans ?_)
  exact Nat.add_le_add ((Finset.card_union_le ..).trans
    (Nat.add_le_add le_rfl Finset.card_biUnion_le)) Finset.card_biUnion_le

private theorem single_gap {q N M : ℕ} (hn : 1 ≤ n) (hq : 10 ^ 20 * J ≤ q)
    (hN : q ^ n ≤ 8 * J * N)
    (hM : N ≤ M + 10 ^ 15 * q ^ (n - 1) + 10 ^ 15 * q ^ (n - 1)) :
    q ^ n ≤ 32 * J * M := by
  have h : 32 * 10 ^ 15 * J * q ^ (n - 1) ≤ q ^ n := by
    calc
      _ ≤ q * q ^ (n - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have he := hN.trans (Nat.mul_le_mul_left (8 * J) hM)
  rw [mul_add, mul_add] at he
  have hu : 4 * (8 * J * (10 ^ 15 * q ^ (n - 1))) ≤ q ^ n := by
    refine le_trans (le_of_eq ?_) h
    ring
  rw [show 32 * J * M = 4 * (8 * J * M) by ring]
  omega

/-- A typical full-degree pair at distance greater than 3k has the required
number of marks, with constants independent of the degree and of J. -/
theorem mark_single (hf : f ≠ 0) (hx : x ≠ 0) (hfD : f.natDegree = D)
    (hxD : x.natDegree = D) (hfar : 3 * k < pairHeight f x)
    (hJ : 2 ≤ J) (hjk : J ≤ k)
    (hf1 : markOmega 1 f ≤ 10 ^ 14) (hf2 : markOmega 2 f ≤ 10 ^ 14 * Fintype.card F)
    (hx1 : markOmega 1 x ≤ 10 ^ 14) (hx2 : markOmega 2 x ≤ 10 ^ 14 * Fintype.card F)
    (hD : D ≤ Fintype.card F ^ 2) (hq : 10 ^ 20 * k ≤ Fintype.card F) :
    Fintype.card F ^ (D - k) ≤
      32 * J * Nat.card {z : degreeLT F D // chartMark k J f x z.val} ∧
      J * Nat.card {z : degreeLT F D // chartMark k J f x z.val} ≤
        Fintype.card F ^ (D - k) := by
  classical
  subst D
  have hq' : 16 ≤ Fintype.card F := by omega
  refine ⟨?_, single_upper hf hx hxD.le hJ hjk hfar hq'⟩
  have ht := center_add_pairHeight hf hx hxD.le
  have hn : 3 ≤ f.natDegree - k := by omega
  refine single_gap (by omega) (by omega)
    (single_supply hf hx hxD.le hJ hjk hfar hq') ?_
  letI : Finite (degreeLT F f.natDegree) :=
    Finite.of_injective _ (degreeLTEquiv F f.natDegree).injective
  let U := fun (p : F[X]) (z : degreeLT F f.natDegree) =>
    (z.val * x) % f ∈ degreeLT F (f.natDegree - k) ∧ p ∣ z.val
  let V := fun (p : F[X]) (z : degreeLT F f.natDegree) =>
    (z.val * x) % f ∈ degreeLT F (f.natDegree - k) ∧
      p.natDegree ≤ k ∧ p ∣ (z.val * x / f)
  refine (single_union _ (fun z : degreeLT F f.natDegree => chartMark k J f x z.val)
    (primeSupport f) (primeSupport x) U V ?_).trans ?_
  · intro z hz hu hv
    have hhit := scaledRough_hit hf hx hxD.le hfar hz
    exact scaledRough_mark hf hx hxD.le hfar hz
      (fun p hp hd => hu p hp ⟨hhit, hd⟩)
      (fun p hp hpk hd => hv p hp ⟨hhit, hpk, hd⟩)
  refine Nat.add_le_add (Nat.add_le_add le_rfl ?_) ?_
  · refine le_trans ?_ (mark_prime_sum hf hD hf1 hf2 hn)
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hm, _, hd⟩ := (mem_primeSupport hf).mp hp
    exact mark_loss_f hf hx hxD.le (by omega) hfar hm.ne_zero hd
  · refine le_trans ?_ (mark_prime_sum hx (hxD.le.trans hD) hx1 hx2 hn)
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hm, _, hd⟩ := (mem_primeSupport hx).mp hp
    by_cases hk : p.natDegree ≤ k
    · refine le_trans ?_ ((mark_loss_x hf hx hxD.le (by omega) hfar hm.ne_zero hd hk).trans
        (Nat.pow_le_pow_right Fintype.card_pos (by omega)))
      refine Nat.card_le_card_of_injective (fun z => ⟨z.val, z.property.1, z.property.2.2⟩) ?_
      intro z u he
      have he' := congrArg Subtype.val he
      exact Subtype.ext he'
    · haveI : IsEmpty {z // V p z} := ⟨fun z => hk z.property.2.1⟩
      simp

end FunctionFieldLRC.Quadratic.LinearRange
