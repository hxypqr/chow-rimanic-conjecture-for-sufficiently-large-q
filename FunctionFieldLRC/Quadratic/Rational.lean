import FunctionFieldLRC.Quadratic.Denominators
import FunctionFieldLRC.Quadratic.Target

/-!
# Rational representations with frequent prime powers

A common denominator need not be given in advance. We build one when
every prime power used in any denominator has the required frequency.
All multiplicities in this argument are actual polynomial multiplicities.
The coefficient degree bounds here are absolute and allow denominators
of smaller degree than their homogeneous upper bound.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial

variable {F : Type*} [Field F] {ι : Type*}

/-- A missing divisibility relation is detected by a single prime power. -/
theorem missing_power {B L : F[X]} (hb : B ≠ 0) (hl : L ≠ 0) (h : ¬B ∣ L) :
    ∃ (P : F[X]) (e : ℕ), Irreducible P ∧ 0 < e ∧ P ^ e ∣ B ∧ ¬P ^ e ∣ L := by
  classical
  have hg : gcd B L ≠ 0 := gcd_ne_zero_of_left hb
  have hq := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left B L)
  have hnu : ¬IsUnit (B / gcd B L) := by
    intro hu
    apply h
    have hx : B ∣ gcd B L := hu.dvd_mul_right.mp (by rw [hq])
    exact hx.trans (gcd_dvd_right B L)
  have hn : B / gcd B L ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hq
    exact hb hq.symm
  obtain ⟨P, hp, hd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hn
  let test := fun e : ℕ => P ^ e ∣ L
  let n := Nat.findGreatest test L.natDegree
  have he : P ^ n ∣ L :=
    Nat.findGreatest_spec (P := test) (Nat.zero_le _) (by simp [test])
  have hh : ¬P ^ (n + 1) ∣ L := by
    intro hs
    have hbound := natDegree_le_of_dvd hs hl
    rw [natDegree_pow] at hbound
    have hb' := (Nat.le_mul_of_pos_right _ hp.natDegree_pos).trans hbound
    exact Nat.findGreatest_is_greatest (P := test) (Nat.lt_succ_self n) hb' hs
  refine ⟨P, n + 1, hp, Nat.succ_pos _, ?_, hh⟩
  exact new_power_dvd hl hp (by rw [pow_succ]; exact mul_dvd_mul he (dvd_refl P)) hh hd

/-- All occurrences of a prime power are counted, including repeated denominators. -/
def FrequentPowers (U : Finset ι) (B : ι → F[X]) (R : ℕ) : Prop :=
  ∀ u ∈ U, ∀ (P : F[X]) (e : ℕ), Irreducible P → 0 < e → P ^ e ∣ B u →
    U.card ≤ R * (denomIndices U B (P ^ e)).card

theorem FrequentPowers.common {U : Finset ι} {B : ι → F[X]} {R b : ℕ}
    (h : FrequentPowers U B R) (hU : U.Nonempty) (hr : 0 < R)
    (hne : ∀ i ∈ U, B i ≠ 0) (hb : ∀ i ∈ U, (B i).natDegree ≤ b) :
    ∃ L : F[X], L ≠ 0 ∧ L.natDegree ≤ R * b ∧ ∀ i ∈ U, B i ∣ L := by
  classical
  obtain ⟨L, hl, hc, hf⟩ := clear_denominators_reciprocal hU hne hb hr
  refine ⟨L, hl, hc, ?_⟩
  intro i hi
  by_contra hn
  obtain ⟨P, e, hp, he, hd, hmiss⟩ := missing_power (hne i hi) hl hn
  have hsub := denomIndices_subset_of_missing_power U B hl hp hmiss
  exact (hf P hp).not_ge ((h i hi P e hp he hd).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)))

variable [Fintype ι] {S : Finset F[X]} {v : ι → F[X]} {B : F[X] → F[X]}

/-- Explicit rational representations with fixed generators and varying denominators. -/
def RationalFamily (S : Finset F[X]) (v : ι → F[X]) (B : F[X] → F[X]) (b : ℕ) : Prop :=
  ∀ f ∈ S, B f ≠ 0 ∧ (B f).natDegree ≤ b ∧
    ∃ A : ι → F[X], (∀ i, (A i).natDegree ≤ b) ∧ B f * f = ∑ i, v i * A i

theorem RationalFamily.clear {b m : ℕ} (h : RationalFamily S v B b)
    {L : F[X]} (hl : L ≠ 0) (hd : L.natDegree ≤ m) (hc : ∀ f ∈ S, B f ∣ L) :
    Represented S v (fun _ => b + m) := by
  refine ⟨L, hl, ?_⟩
  intro f hf
  obtain ⟨_, _, A, ha, he⟩ := h f hf
  obtain ⟨g, hg⟩ := hc f hf
  have hgd : g.natDegree ≤ m :=
    (natDegree_le_of_dvd (show g ∣ L by rw [hg]; exact dvd_mul_left _ _) hl).trans hd
  refine ⟨fun i => A i * g, fun i => natDegree_mul_le.trans (Nat.add_le_add (ha i) hgd), ?_⟩
  rw [show L * f = B f * f * g by rw [hg]; ac_rfl, he, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

variable [Fintype F] {k D R : ℕ}

/-- An unconditional exclusion of a class of candidate small covers.
The number and degrees of the generators do not enter the denominator count. -/
theorem lower_of_frequent_powers (hc : IsCoveringFamily D k S) (hk : 2 ≤ k)
    (hnum : Fintype.card ι ≤ 2 * k) (hr : 0 < R)
    (hrep : RationalFamily S v B (12 * k)) (hf : FrequentPowers S B R)
    (hq : (2 * (12 * (R + 1) + 1) + 1) * (k + 1) ^ 2 ≤ Fintype.card F) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  have hu : S.Nonempty := by
    obtain ⟨f, he, _⟩ := hc.2 0
    exact ⟨f, he⟩
  obtain ⟨L, hl, hd, hh⟩ := hf.common hu hr (fun f he => (hrep f he).1)
    (fun f he => (hrep f he).2.1)
  exact lower_of_blocks (a := 2) (c := 12 * (R + 1)) hc hk (hrep.clear hl hd hh)
    (by omega) (fun _ => by nlinarith) hq

/-- If the rational representation is global, some prime power must be rare. -/
theorem Obstruction.rare_power (h : Obstruction k D S) (hk : 2 ≤ k)
    (hnum : Fintype.card ι ≤ 2 * k) (hr : 0 < R)
    (hrep : RationalFamily S v B (12 * k))
    (hq : (2 * (12 * (R + 1) + 1) + 1) * (k + 1) ^ 2 ≤ Fintype.card F) :
    ∃ f ∈ S, ∃ (P : F[X]) (e : ℕ), Irreducible P ∧ 0 < e ∧ P ^ e ∣ B f ∧
      R * (denomIndices S B (P ^ e)).card < S.card := by
  by_contra! hn
  exact h.small.not_ge (lower_of_frequent_powers h.cover hk hnum hr hrep hn hq)

end FunctionFieldLRC.Quadratic
