import FunctionFieldLRC.Rank.CoveringMultiplicity

/-!
# Joint hit counts in the finite coefficient model

A hit means that the dual coefficient functional annihilates the span of
the shifts of a speed. We count simultaneous hits by taking annihilators
of sums. Conditional probabilities are stated after clearing denominators,
so that all cardinalities and powers remain natural numbers.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Module Rank

variable {F : Type*} [Field F] {n D k : ℕ} {f g u : F[X]}

/-- The coefficient vectors of multiples of f by polynomials of degree below k. -/
noncomputable def shiftBlock (D k : ℕ) (f : F[X]) :
    Submodule F (CoeffSpace F (D + k)) :=
  LinearMap.range (speedBlockLinear D k f)

theorem finrank_shiftBlock (hf : f ≠ 0) (hD : f.natDegree ≤ D) :
    finrank F (shiftBlock D k f) = k := by
  rw [shiftBlock, LinearMap.finrank_range_of_inj (speedBlockLinear_injective hf hD),
    finrank_coeffSpace]

/-- The event that the coefficient functional x kills the subspace W. -/
def kills (W : Submodule F (CoeffSpace F n)) (x : CoeffSpace F n) : Prop :=
  coefficientPairingDualEquiv n x ∈ W.dualAnnihilator

theorem kills_sup (A B : Submodule F (CoeffSpace F n)) (x : CoeffSpace F n) :
    kills (A ⊔ B) x ↔ kills A x ∧ kills B x := by
  simp only [kills, Submodule.dualAnnihilator_sup_eq, Submodule.mem_inf]

theorem inKernel_iff_kills (x : CoeffSpace F (D + k)) :
    InKernel D k f x ↔ kills (shiftBlock D k f) x := by
  rw [inKernel_iff_mem_ker, LinearMap.mem_ker,
    ← (coefficientPairingDualEquiv (F := F) k).map_eq_zero_iff,
    kernelEquationMap_dual_identity, kills, Submodule.mem_dualAnnihilator]
  constructor
  · rintro h _ ⟨a, rfl⟩
    exact LinearMap.congr_fun h a
  · intro h
    exact LinearMap.ext fun a ↦ h _ ⟨a, rfl⟩

section Counts

variable [Fintype F]

theorem kills_card (W : Submodule F (CoeffSpace F n)) :
    Nat.card {x // kills W x} = Fintype.card F ^ (n - finrank F W) := by
  let e : {x // kills W x} ≃ W.dualAnnihilator :=
    Equiv.subtypeEquiv (coefficientPairingDualEquiv n).toEquiv (fun _ ↦ Iff.rfl)
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [finrank_coeffSpace] at hd
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    show finrank F W.dualAnnihilator = n - finrank F W by omega]

theorem kills_card_mul (W : Submodule F (CoeffSpace F n)) :
    Nat.card {x // kills W x} * Fintype.card F ^ finrank F W = Fintype.card F ^ n := by
  have h := Submodule.finrank_le W
  rw [finrank_coeffSpace] at h
  rw [kills_card, ← pow_add, Nat.sub_add_cancel h]

/-- Exactly the additional rank of B modulo A enters the conditional count. -/
theorem kills_sup_conditional (A B : Submodule F (CoeffSpace F n)) :
    Nat.card {x // kills (A ⊔ B) x} *
        Fintype.card F ^ (finrank F B - finrank F ↥(A ⊓ B)) =
      Nat.card {x // kills A x} := by
  have hs := Submodule.finrank_le (A ⊔ B)
  rw [finrank_coeffSpace] at hs
  have hd := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hi : finrank F A ≤ finrank F ↥(A ⊔ B) := Submodule.finrank_mono le_sup_left
  rw [kills_card, kills_card, ← pow_add]
  congr 1
  omega

theorem kills_sup_independent (A B : Submodule F (CoeffSpace F n)) (h : A ⊓ B = ⊥) :
    Nat.card {x // kills (A ⊔ B) x} * Fintype.card F ^ finrank F B =
      Nat.card {x // kills A x} := by
  have hcount := kills_sup_conditional A B
  rw [h, finrank_bot, Nat.sub_zero] at hcount
  exact hcount

/-- The number of coefficient vectors hitting both speeds. -/
noncomputable def pairHits (D k : ℕ) (f g : F[X]) : ℕ :=
  Nat.card {x : CoeffSpace F (D + k) // InKernel D k f x ∧ InKernel D k g x}

/-- The number of coefficient vectors hitting all three speeds. -/
noncomputable def tripleHits (D k : ℕ) (f g u : F[X]) : ℕ :=
  Nat.card {x : CoeffSpace F (D + k) //
    (InKernel D k f x ∧ InKernel D k g x) ∧ InKernel D k u x}

omit [Fintype F] in
theorem pairHits_eq (D k : ℕ) (f g : F[X]) :
    pairHits D k f g = Nat.card {x // kills (shiftBlock D k f ⊔ shiftBlock D k g) x} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun x ↦ by rw [kills_sup, inKernel_iff_kills, inKernel_iff_kills]

omit [Fintype F] in
theorem tripleHits_eq (D k : ℕ) (f g u : F[X]) :
    tripleHits D k f g u =
      Nat.card {x // kills (shiftBlock D k f ⊔ shiftBlock D k g ⊔ shiftBlock D k u) x} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun x ↦ by
    simp only [kills_sup, inKernel_iff_kills]

/-- Equation (4) in terms of the dimension of the sum of the shift blocks. -/
theorem pairHits_rank (D k : ℕ) (f g : F[X]) :
    pairHits D k f g = Fintype.card F ^
      (D + k - finrank F ↥(shiftBlock D k f ⊔ shiftBlock D k g)) := by
  rw [pairHits_eq, kills_card]

theorem tripleHits_rank (D k : ℕ) (f g u : F[X]) :
    tripleHits D k f g u = Fintype.card F ^
      (D + k - finrank F ↥(shiftBlock D k f ⊔ shiftBlock D k g ⊔ shiftBlock D k u)) := by
  rw [tripleHits_eq, kills_card]

theorem pairHits_mul_of_disjoint (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D)
    (hd : shiftBlock D k f ⊓ shiftBlock D k g = ⊥) :
    pairHits D k f g * Fintype.card F ^ (2 * k) = Fintype.card F ^ (D + k) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (shiftBlock D k f) (shiftBlock D k g)
  rw [hd, finrank_bot, Nat.add_zero, finrank_shiftBlock hf hDf, finrank_shiftBlock hg hDg,
    ← two_mul] at h
  rw [pairHits_eq, ← h, kills_card_mul]

/-- The linear algebra behind (8), also for related triples. -/
theorem tripleHits_conditional (f g : F[X]) (hu : u ≠ 0) (hDu : u.natDegree ≤ D) (k : ℕ) :
    tripleHits D k f g u * Fintype.card F ^
        (k - finrank F ↥((shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k u)) =
      pairHits D k f g := by
  have h := kills_sup_conditional (shiftBlock D k f ⊔ shiftBlock D k g) (shiftBlock D k u)
  rw [finrank_shiftBlock hu hDu] at h
  rw [tripleHits_eq, pairHits_eq, h]

theorem tripleHits_mul_of_disjoint (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hd : (shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k u = ⊥) :
    tripleHits D k f g u * Fintype.card F ^ k = pairHits D k f g := by
  rw [← tripleHits_conditional f g hu hDu k, hd, finrank_bot, Nat.sub_zero]

end Counts

/-- Polynomial realization of a shift block, with no truncation. -/
noncomputable def polynomialBlock (k : ℕ) (f : F[X]) : Submodule F F[X] :=
  (degreeLT F k).map (LinearMap.mulLeft F f)

theorem mem_polynomialBlock {p : F[X]} :
    p ∈ polynomialBlock k f ↔ ∃ a ∈ degreeLT F k, f * a = p := Iff.rfl

theorem finrank_polynomialBlock (hf : f ≠ 0) (k : ℕ) :
    finrank F (polynomialBlock k f) = k := by
  have hi : Function.Injective (LinearMap.mulLeft F f) :=
    fun _ _ h ↦ mul_left_cancel₀ hf h
  unfold polynomialBlock
  rw [← (Submodule.equivMapOfInjective _ hi (degreeLT F k)).finrank_eq]
  simpa using finrank_eq_card_basis (degreeLT.basis F k)

private theorem reconstruct_coeffVector {p : F[X]} (hp : p ∈ degreeLT F n) :
    coefficientPolynomialLinear n (coeffVector n p) = p := by
  have h : (⟨coefficientPolynomialLinear n (coeffVector n p),
      coefficientPolynomialLinear_mem_degreeLT n _⟩ : degreeLT F n) = ⟨p, hp⟩ := by
    apply (degreeLTEquiv F n).injective
    exact coeffVector_coefficientPolynomialLinear n _
  exact congrArg Subtype.val h

private theorem mem_short_of_ne_zero {p : F[X]} (hp : p ≠ 0) :
    p ∈ degreeLT F k ↔ p.natDegree < k := by
  rw [mem_degreeLT, degree_eq_natDegree hp]
  exact WithBot.coe_lt_coe

private theorem short_product {p : F[X]} (hf : f ≠ 0) (hp : p ∈ degreeLT F k)
    (hD : f.natDegree ≤ D) : p * f ∈ degreeLT F (D + k) := by
  by_cases h0 : p = 0
  · simp [h0]
  rw [mem_short_of_ne_zero (mul_ne_zero h0 hf), natDegree_mul h0 hf]
  rw [mem_short_of_ne_zero h0] at hp
  omega

theorem map_shiftBlock (hf : f ≠ 0) (hD : f.natDegree ≤ D) (k : ℕ) :
    (shiftBlock D k f).map (coefficientPolynomialLinear (D + k)) = polynomialBlock k f := by
  ext p
  rw [mem_polynomialBlock]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    have ha := coefficientPolynomialLinear_mem_degreeLT k a
    refine ⟨_, ha, ?_⟩
    rw [speedBlockLinear_eq_coeffVector, reconstruct_coeffVector (short_product hf ha hD), mul_comm]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨_, ⟨coeffVector k a, rfl⟩, ?_⟩
    rw [speedBlockLinear_eq_coeffVector, reconstruct_coeffVector ha,
      reconstruct_coeffVector (short_product hf ha hD), mul_comm]

/-- Clearing a common factor in the intersection of the two polynomial spaces. -/
theorem polynomialBlock_inf {d a b : F[X]} (hd : d ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : IsCoprime a b) (k : ℕ) :
    polynomialBlock k (d * a) ⊓ polynomialBlock k (d * b) =
      polynomialBlock (k - max a.natDegree b.natDegree) (d * a * b) := by
  ext p
  rw [Submodule.mem_inf, mem_polynomialBlock, mem_polynomialBlock, mem_polynomialBlock]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, ⟨s, hs, he⟩⟩
    have h : b * s = a * r := by
      apply mul_left_cancel₀ hd
      rwa [← mul_assoc, ← mul_assoc]
    have hbr : b ∣ r := hab.symm.dvd_of_dvd_mul_right
      (show b ∣ r * a by rw [mul_comm, ← h]; exact dvd_mul_right _ _)
    obtain ⟨t, rfl⟩ := hbr
    have heq : s = a * t := mul_left_cancel₀ hb (h.trans (mul_left_comm a b t))
    subst s
    refine ⟨t, ?_, mul_assoc _ _ _⟩
    by_cases ht : t = 0
    · simp [ht]
    rw [mem_short_of_ne_zero (mul_ne_zero hb ht), natDegree_mul hb ht] at hr
    rw [mem_short_of_ne_zero (mul_ne_zero ha ht), natDegree_mul ha ht] at hs
    rw [mem_short_of_ne_zero ht]
    omega
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨b * t, ?_, (mul_assoc _ _ _).symm⟩, ⟨a * t, ?_, by ring⟩⟩
    · by_cases ht0 : t = 0
      · simp [ht0]
      rw [mem_short_of_ne_zero (mul_ne_zero hb ht0), natDegree_mul hb ht0]
      rw [mem_short_of_ne_zero ht0] at ht
      omega
    · by_cases ht0 : t = 0
      · simp [ht0]
      rw [mem_short_of_ne_zero (mul_ne_zero ha ht0), natDegree_mul ha ht0]
      rw [mem_short_of_ne_zero ht0] at ht
      omega

noncomputable local instance coeffPolyGCD (F : Type*) [Field F] : GCDMonoid F[X] := by
  classical
  exact EuclideanDomain.gcdMonoid F[X]

/-- The homogeneous height after dehomogenization. Taking the larger
cofactor degree accounts for the possible common factor at infinity. -/
noncomputable def pairHeight (f g : F[X]) : ℕ :=
  max (f / GCDMonoid.gcd f g).natDegree (g / GCDMonoid.gcd f g).natDegree

set_option maxHeartbeats 600000 in
-- Unfolding the Euclidean gcd instance and the coefficient map can be expensive.
theorem finrank_pair_inf (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (k : ℕ) :
    finrank F ↥(shiftBlock D k f ⊓ shiftBlock D k g) = k - pairHeight f g := by
  rw [(Submodule.equivMapOfInjective _ (coefficientPolynomialLinear_injective (D + k))
      (shiftBlock D k f ⊓ shiftBlock D k g)).finrank_eq,
    Submodule.map_inf _ (coefficientPolynomialLinear_injective _),
    map_shiftBlock hf hDf, map_shiftBlock hg hDg]
  have hd : GCDMonoid.gcd f g ≠ 0 := gcd_ne_zero_of_right hg
  have ha : f / GCDMonoid.gcd f g ≠ 0 := left_div_gcd_ne_zero hf
  have hb : g / GCDMonoid.gcd f g ≠ 0 := right_div_gcd_ne_zero hg
  have he := polynomialBlock_inf hd ha hb (isCoprime_div_gcd_div_gcd hg) k
  rw [EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left f g),
    EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right f g)] at he
  rw [he, finrank_polynomialBlock (mul_ne_zero hf hb)]
  rfl

/-- Equation (4), with the exact height and no loss from rounding. -/
theorem pairHits_mul_height [Fintype F] (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (k : ℕ) :
    pairHits D k f g * Fintype.card F ^ (k + min k (pairHeight f g)) =
      Fintype.card F ^ (D + k) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (shiftBlock D k f) (shiftBlock D k g)
  rw [finrank_pair_inf hf hDf hg hDg, finrank_shiftBlock hf hDf, finrank_shiftBlock hg hDg] at h
  have hdim : finrank F ↥(shiftBlock D k f ⊔ shiftBlock D k g) = k + min k (pairHeight f g) := by
    omega
  rw [pairHits_eq, ← hdim, kills_card_mul]

theorem shiftBlock_inf_eq_bot (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (hh : k ≤ pairHeight f g) :
    shiftBlock D k f ⊓ shiftBlock D k g = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  rw [finrank_pair_inf hf hDf hg hDg, Nat.sub_eq_zero_of_le hh]

/-- A relation of length less than the height must be trivial. -/
theorem short_relation_zero (hf : f ≠ 0) (hg : g ≠ 0) (hh : k ≤ pairHeight f g)
    {a b : F[X]} (ha : a ∈ degreeLT F k) (hb : b ∈ degreeLT F k)
    (he : f * a = g * b) : a = 0 ∧ b = 0 := by
  let d := max f.natDegree g.natDegree
  have hdf : f.natDegree ≤ d := le_max_left _ _
  have hdg : g.natDegree ≤ d := le_max_right _ _
  have h := shiftBlock_inf_eq_bot hf hdf hg hdg hh
  have hz : polynomialBlock k f ⊓ polynomialBlock k g = ⊥ := by
    rw [← map_shiftBlock hf hdf, ← map_shiftBlock hg hdg,
      ← Submodule.map_inf _ (coefficientPolynomialLinear_injective _), h, Submodule.map_bot]
  have hz' : f * a = 0 := by
    have hm : f * a ∈ polynomialBlock k f ⊓ polynomialBlock k g :=
      ⟨⟨a, ha, rfl⟩, ⟨b, hb, he.symm⟩⟩
    rwa [hz, Submodule.mem_bot] at hm
  exact ⟨(mul_eq_zero.mp hz').resolve_left hf, (mul_eq_zero.mp (he.symm.trans hz')).resolve_left hg⟩

/-- A Bézout certificate for a primitive polynomial triple. -/
def PrimitiveRelation (a b c : F[X]) : Prop :=
  ∃ r s t : F[X], r * a + s * b + t * c = 1

private theorem short_mul_shift {a r : F[X]} (ha : a ∈ degreeLT F k)
    (hr : r ∈ degreeLT F k) : a * r ∈ degreeLT F (2 * k) := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hr0 : r = 0
  · simp [hr0]
  rw [mem_short_of_ne_zero (mul_ne_zero ha0 hr0), natDegree_mul ha0 hr0]
  rw [mem_short_of_ne_zero ha0] at ha
  rw [mem_short_of_ne_zero hr0] at hr
  omega

/-- The elimination step in (7). Every other short relation is a multiple
of the primitive triple. The degree bound also accounts for infinity. -/
theorem short_relation_multiple {a b c r s t : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (hh : 2 * k ≤ pairHeight f g)
    (ha : a ∈ degreeLT F k) (hb : b ∈ degreeLT F k) (hc : c ∈ degreeLT F k)
    (hc0 : c ≠ 0) (hp : PrimitiveRelation a b c) (he : f * a + g * b = u * c)
    (hr : r ∈ degreeLT F k) (hs : s ∈ degreeLT F k) (ht : t ∈ degreeLT F k)
    (he' : f * r + g * s = u * t) :
    ∃ z : F[X], r = a * z ∧ s = b * z ∧ t = c * z := by
  have hcross : f * (a * t - c * r) = g * (c * s - b * t) := by
    linear_combination t * he - c * he'
  obtain ⟨hra, hsb⟩ := short_relation_zero hf hg hh
    ((degreeLT F _).sub_mem (short_mul_shift ha ht) (short_mul_shift hc hr))
    ((degreeLT F _).sub_mem (short_mul_shift hc hs) (short_mul_shift hb ht)) hcross
  rw [sub_eq_zero] at hra hsb
  obtain ⟨p, q, v, hpq⟩ := hp
  have htc : c ∣ t := by
    refine ⟨p * r + q * s + v * t, ?_⟩
    linear_combination -t * hpq + p * hra - q * hsb
  obtain ⟨z, rfl⟩ := htc
  exact ⟨z, mul_left_cancel₀ hc0 (hra.symm.trans (mul_left_comm _ _ _)),
    mul_left_cancel₀ hc0 (hsb.trans (mul_left_comm _ _ _)), rfl⟩

private theorem short_mul_of_bound {a z : F[X]} {j : ℕ} (ha : a.natDegree ≤ j)
    (hz : z ∈ degreeLT F (k - j)) : a * z ∈ degreeLT F k := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hz0 : z = 0
  · simp [hz0]
  rw [mem_short_of_ne_zero (mul_ne_zero ha0 hz0), natDegree_mul ha0 hz0]
  rw [mem_short_of_ne_zero hz0] at hz
  omega

theorem polynomialBlock_triple {a b c : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (hh : 2 * k ≤ pairHeight f g) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : PrimitiveRelation a b c) (he : f * a + g * b = u * c)
    {j : ℕ} (hj : max a.natDegree (max b.natDegree c.natDegree) = j) (hjk : j < k) :
    (polynomialBlock k f ⊔ polynomialBlock k g) ⊓ polynomialBlock k u =
      polynomialBlock (k - j) (u * c) := by
  ext p
  rw [Submodule.mem_inf, Submodule.mem_sup, mem_polynomialBlock, mem_polynomialBlock]
  constructor
  · rintro ⟨⟨_, ⟨r, hr, rfl⟩, _, ⟨s, hs, rfl⟩, he'⟩, ⟨t, ht, rfl⟩⟩
    obtain ⟨z, rfl, rfl, rfl⟩ := short_relation_multiple hf hg hh
      ((mem_short_of_ne_zero ha).mpr (by omega))
      ((mem_short_of_ne_zero hb).mpr (by omega))
      ((mem_short_of_ne_zero hc).mpr (by omega)) hc hp he hr hs ht he'
    refine ⟨z, ?_, mul_assoc _ _ _⟩
    by_cases hz : z = 0
    · simp [hz]
    change a * z ∈ degreeLT F k at hr
    change b * z ∈ degreeLT F k at hs
    rw [mem_short_of_ne_zero (mul_ne_zero ha hz), natDegree_mul ha hz] at hr
    rw [mem_short_of_ne_zero (mul_ne_zero hb hz), natDegree_mul hb hz] at hs
    rw [mem_short_of_ne_zero (mul_ne_zero hc hz), natDegree_mul hc hz] at ht
    rw [mem_short_of_ne_zero hz]
    omega
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨f * (a * z), ⟨a * z, short_mul_of_bound (by omega) hz, rfl⟩,
      g * (b * z), ⟨b * z, short_mul_of_bound (by omega) hz, rfl⟩, ?_⟩,
      ⟨c * z, short_mul_of_bound (by omega) hz, (mul_assoc _ _ _).symm⟩⟩
    rw [← mul_assoc, ← mul_assoc g b z, ← add_mul, he]

/-- Exact conditional form (8) for a primitive triple satisfying (7). -/
theorem tripleHits_mul_of_primitive [Fintype F] {a b c : F[X]}
    (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0) (hDg : g.natDegree ≤ D)
    (hu : u ≠ 0) (hDu : u.natDegree ≤ D) (hh : 2 * k ≤ pairHeight f g)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hp : PrimitiveRelation a b c)
    (he : f * a + g * b = u * c)
    {j : ℕ} (hj : max a.natDegree (max b.natDegree c.natDegree) = j) (hjk : j < k) :
    tripleHits D k f g u * Fintype.card F ^ j = pairHits D k f g := by
  have hd : finrank F ↥((shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k u) = k - j := by
    rw [(Submodule.equivMapOfInjective _ (coefficientPolynomialLinear_injective (D + k))
      ((shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k u)).finrank_eq,
      Submodule.map_inf _ (coefficientPolynomialLinear_injective _), Submodule.map_sup,
      map_shiftBlock hf hDf, map_shiftBlock hg hDg, map_shiftBlock hu hDu,
      polynomialBlock_triple hf hg hh ha hb hc hp he hj hjk,
      finrank_polynomialBlock (mul_ne_zero hu hc)]
  have ht := tripleHits_conditional f g hu hDu k
  rwa [hd, Nat.sub_sub_self hjk.le] at ht

/-- For a neighbour u of f, a distant g adds k independent conditions
even after the simultaneous hit of f and u is imposed. -/
theorem far_block_disjoint (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hfar : 2 * k ≤ pairHeight f g) (hnear : pairHeight f u ≤ k) :
    (shiftBlock D k f ⊔ shiftBlock D k u) ⊓ shiftBlock D k g = ⊥ := by
  apply Submodule.map_injective_of_injective (coefficientPolynomialLinear_injective (D + k))
  rw [Submodule.map_inf _ (coefficientPolynomialLinear_injective _), Submodule.map_sup,
    map_shiftBlock hf hDf, map_shiftBlock hu hDu, map_shiftBlock hg hDg, Submodule.map_bot]
  apply le_bot_iff.mp
  intro p h
  rw [Submodule.mem_inf, Submodule.mem_sup, mem_polynomialBlock] at h
  obtain ⟨⟨_, ⟨r, hr, rfl⟩, _, ⟨s, hs, rfl⟩, he⟩, ⟨t, ht, rfl⟩⟩ := h
  change r ∈ degreeLT F k at hr
  change s ∈ degreeLT F k at hs
  change f * r + u * s = g * t at he
  let d := GCDMonoid.gcd f u
  let a := f / d
  let b := u / d
  have hd : d ≠ 0 := gcd_ne_zero_of_right hu
  have efa : d * a = f := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left f u)
  have eub : d * b = u := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right f u)
  have ha : a ≠ 0 := left_div_gcd_ne_zero hf
  have hcross : f * b = u * a := by rw [← efa, ← eub]; ring
  have hrel : f * (a * r + b * s) = g * (a * t) := by
    linear_combination a * he + s * hcross
  have h1 : a.natDegree ≤ k := (le_max_left _ _).trans hnear
  have h2 : b.natDegree ≤ k := (le_max_right _ _).trans hnear
  have h3 : 2 * k - k = k := by omega
  have h₁ : a * r ∈ degreeLT F (2 * k) := short_mul_of_bound h1 (h3.symm ▸ hr)
  have h₂ : b * s ∈ degreeLT F (2 * k) := short_mul_of_bound h2 (h3.symm ▸ hs)
  have h₃ : a * t ∈ degreeLT F (2 * k) := short_mul_of_bound h1 (h3.symm ▸ ht)
  have hz := (short_relation_zero hf hg hfar ((degreeLT F _).add_mem h₁ h₂) h₃ hrel).2
  change g * t = 0
  rw [(mul_eq_zero.mp hz).resolve_left ha, mul_zero]

/-- The contribution of a single deletion to the union bound in (6). -/
theorem tripleHits_mul_far [Fintype F] (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hfar : 2 * k ≤ pairHeight f g) (hnear : pairHeight f u ≤ k) :
    tripleHits D k f u g * Fintype.card F ^ pairHeight f u = pairHits D k f g := by
  have hd := far_block_disjoint hf hDf hg hDg hu hDu hfar hnear
  have ht := tripleHits_mul_of_disjoint hg hDg hd
  have hp := pairHits_mul_height hf hDf hu hDu k
  rw [min_eq_right hnear] at hp
  have hfg := pairHits_mul_of_disjoint hf hDf hg hDg
    (shiftBlock_inf_eq_bot hf hDf hg hDg (show k ≤ pairHeight f g by omega))
  apply mul_right_cancel₀ (show Fintype.card F ^ (2*k) ≠ 0 by positivity)
  rw [hfg, ← hp, ← ht, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  congr 2
  omega

theorem pairHeight_comm (hf : f ≠ 0) (hg : g ≠ 0) :
    pairHeight f g = pairHeight g f := by
  let n := max (pairHeight f g) (pairHeight g f)
  let d := max f.natDegree g.natDegree
  have hdf : f.natDegree ≤ d := le_max_left _ _
  have hdg : g.natDegree ≤ d := le_max_right _ _
  have h := finrank_pair_inf hf hdf hg hdg n
  rw [inf_comm, finrank_pair_inf hg hdg hf hdf] at h
  have h₁ : pairHeight f g ≤ n := le_max_left _ _
  have h₂ : pairHeight g f ≤ n := le_max_right _ _
  omega

section UnionBound

variable [Fintype F]

/-- The number of simultaneous hits left after both deletion lists have been tested.
A list may use one witness per distinct deletion event. -/
noncomputable def survivingPairHits (D k : ℕ) (f g : F[X]) (J K : Finset F[X]) : ℕ :=
  Nat.card {x : CoeffSpace F (D + k) //
    (InKernel D k f x ∧ InKernel D k g x) ∧
    (∀ h ∈ J, ¬ InKernel D k h x) ∧ (∀ h ∈ K, ¬ InKernel D k h x)}

omit [Fintype F] in
theorem pairHits_le_surviving_add [Finite F] (D k : ℕ) (f g : F[X]) (J K : Finset F[X]) :
    pairHits D k f g ≤ survivingPairHits D k f g J K +
      (∑ h ∈ J, tripleHits D k f h g) + ∑ h ∈ K, tripleHits D k g h f := by
  classical
  letI := Fintype.ofFinite F
  let A := Finset.univ.filter fun x : CoeffSpace F (D + k) ↦ InKernel D k f x ∧ InKernel D k g x
  let B (a b h : F[X]) := Finset.univ.filter fun x : CoeffSpace F (D + k) ↦
    (InKernel D k a x ∧ InKernel D k h x) ∧ InKernel D k b x
  let C := Finset.univ.filter fun x : CoeffSpace F (D + k) ↦
    (InKernel D k f x ∧ InKernel D k g x) ∧
    (∀ h ∈ J, ¬ InKernel D k h x) ∧ (∀ h ∈ K, ¬ InKernel D k h x)
  have hsub : A ⊆ (C ∪ J.biUnion (B f g)) ∪ K.biUnion (B g f) := by
    intro x hx
    obtain ⟨hfx, hgx⟩ := (Finset.mem_filter.mp hx).2
    by_cases hK : ∃ h ∈ K, InKernel D k h x
    · obtain ⟨h, hh, he⟩ := hK
      exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
        ⟨h, hh, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hgx, he⟩, hfx⟩⟩))
    by_cases hJ : ∃ h ∈ J, InKernel D k h x
    · obtain ⟨h, hh, he⟩ := hJ
      exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
        ⟨h, hh, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hfx, he⟩, hgx⟩⟩))))
    exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨hfx, hgx⟩, fun h hh he ↦ hJ ⟨h, hh, he⟩,
        fun h hh he ↦ hK ⟨h, hh, he⟩⟩))))
  have hcard (p : CoeffSpace F (D + k) → Prop) [DecidablePred p] :
      Nat.card {x // p x} = (Finset.univ.filter p).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [pairHits, tripleHits, survivingPairHits, hcard]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _)) Finset.card_biUnion_le))

/-- Integer numerator of the sum of conditional removal weights with common denominator q^k. -/
noncomputable def removalWeightNum (k : ℕ) (f : F[X]) (J : Finset F[X]) : ℕ :=
  ∑ h ∈ J, Fintype.card F ^ (k - pairHeight f h)

private theorem sum_near_triple_weight {J : Finset F[X]}
    (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0) (hDg : g.natDegree ≤ D)
    (hfar : 2 * k ≤ pairHeight f g)
    (hJ : ∀ h ∈ J, h ≠ 0 ∧ h.natDegree ≤ D ∧ pairHeight f h ≤ k) :
    (∑ h ∈ J, tripleHits D k f h g) * Fintype.card F ^ k =
      pairHits D k f g * removalWeightNum k f J := by
  rw [Finset.sum_mul, removalWeightNum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  obtain ⟨hh0, hhd, hh'⟩ := hJ h hh
  rw [← tripleHits_mul_far hf hDf hg hDg hh0 hhd hfar hh', mul_assoc,
    ← pow_add, Nat.add_sub_of_le hh']

/-- Equation (6) after multiplying by the size of the sample space and q^k.
The two lists consist of earlier neighbours, with repeated events optionally suppressed. -/
theorem survivingPairHits_lower {J K : Finset F[X]}
    (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0) (hDg : g.natDegree ≤ D)
    (hfar : 2 * k ≤ pairHeight f g)
    (hJ : ∀ h ∈ J, h ≠ 0 ∧ h.natDegree ≤ D ∧ pairHeight f h ≤ k)
    (hK : ∀ h ∈ K, h ≠ 0 ∧ h.natDegree ≤ D ∧ pairHeight g h ≤ k) :
    pairHits D k f g * Fintype.card F ^ k ≤
      survivingPairHits D k f g J K * Fintype.card F ^ k +
        pairHits D k f g * (removalWeightNum k f J + removalWeightNum k g K) := by
  have hfar' := hfar.trans_eq (pairHeight_comm hf hg)
  have hbound := Nat.mul_le_mul_right (Fintype.card F ^ k)
    (pairHits_le_surviving_add D k f g J K)
  have hsym : pairHits D k g f = pairHits D k f g := by
    rw [pairHits_eq, pairHits_eq, sup_comm]
  rwa [add_mul, add_mul, sum_near_triple_weight hf hDf hg hDg hfar hJ,
    sum_near_triple_weight hg hDg hf hDf hfar' hK, hsym, add_assoc, ← mul_add] at hbound

end UnionBound

end FunctionFieldLRC.Quadratic

