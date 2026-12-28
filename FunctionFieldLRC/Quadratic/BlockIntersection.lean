import FunctionFieldLRC.Quadratic.ShiftDecomposition
import FunctionFieldLRC.Quadratic.Pair

/-!
# Intersections with the direct sum of shifted blocks

In the affine chart, a form of assigned degree b can have polynomial
degree strictly less than b. For a reduced representation there is no
common polynomial factor and at least one coordinate attains its assigned
degree. These two facts control the finite places and infinity respectively.

The conditional law is stated for the uniform coefficient model. We condition
on agreement with a given sample on the whole subspace W.
-/

namespace FunctionFieldLRC.Quadratic.BlockIntersection

open Polynomial Module Rank

variable {F ι : Type*} [Field F] [Fintype ι] {f A V : ι → F[X]} {w : ι → ℕ}
  {D s k n b c L : ℕ} {g B u : F[X]}

noncomputable section

/-- The space spanned by the generators with multipliers of degree
strictly less than w i + n. -/
def space (f : ι → F[X]) (w : ι → ℕ) (n : ℕ) : Submodule F F[X] :=
  LinearMap.range (blocks f w n)

private theorem short {p : F[X]} (hp : p ≠ 0) :
    p ∈ degreeLT F n ↔ p.natDegree < n := by
  rw [mem_degreeLT, degree_eq_natDegree hp]
  exact WithBot.coe_lt_coe

private theorem bound {p : F[X]} :
    p ∈ degreeLT F (n + 1) ↔ p.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]

theorem mem_space {p : F[X]} : p ∈ space f w n ↔
    ∃ A : ι → F[X], (∀ i, A i ∈ degreeLT F (w i + n)) ∧ (∑ i, f i * A i) = p := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨fun i ↦ (v i).val, fun i ↦ (v i).property, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨fun i ↦ ⟨A i, hA i⟩, rfl⟩

/-- An arbitrary representation of assigned denominator degree b. -/
structure Rep (f : ι → F[X]) (w : ι → ℕ) (s : ℕ) (g : F[X]) (b : ℕ)
    (B : F[X]) (A : ι → F[X]) : Prop where
  ne : B ≠ 0
  den : B.natDegree ≤ b
  num : ∀ i, (A i).natDegree ≤ w i + s + b
  eqn : (∑ i, f i * A i) = g * B

/-- Equation (13), with primitivity also imposed at infinity. -/
structure Reduced (f : ι → F[X]) (w : ι → ℕ) (s : ℕ) (g : F[X]) (b : ℕ)
    (B : F[X]) (A : ι → F[X]) : Prop extends Rep f w s g b B A where
  primitive : ∀ d : F[X], d ∣ B → (∀ i, d ∣ A i) → IsUnit d
  tight : B.natDegree = b ∨ ∃ i, A i ≠ 0 ∧ (A i).natDegree = w i + s + b

theorem Rep.exists_ne (h : Rep f w s g b B A) (hg : g ≠ 0) : ∃ i, A i ≠ 0 := by
  by_contra! hz
  have he := h.eqn
  simp only [hz, mul_zero, Finset.sum_const_zero] at he
  exact mul_ne_zero hg h.ne he.symm

private theorem dot_mul (f A : ι → F[X]) (p : F[X]) :
    (∑ i, f i * (A i * p)) = (∑ i, f i * A i) * p := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm

/-- A common factor of positive degree can be cancelled, including
coordinates which are identically zero. -/
theorem Rep.cancel (h : Rep f w s g b B A) {d : F[X]} (hd : d ∣ B)
    (hdA : ∀ i, d ∣ A i) :
    ∃ B' A', Rep f w s g (b - d.natDegree) B' A' := by
  obtain ⟨B', rfl⟩ := hd
  have hd0 := (mul_ne_zero_iff.mp h.ne).1
  have hb0 := (mul_ne_zero_iff.mp h.ne).2
  choose A' hA using hdA
  refine ⟨B', A', hb0, ?_, ?_, ?_⟩
  · have hdeg := h.den
    rw [natDegree_mul hd0 hb0] at hdeg
    omega
  · intro i
    by_cases hz : A' i = 0
    · simp [hz]
    have hdeg := h.num i
    rw [hA i, natDegree_mul hd0 hz] at hdeg
    omega
  · apply mul_right_cancel₀ hd0
    rw [← dot_mul, mul_assoc, mul_comm B', ← h.eqn]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hA i, mul_comm (A' i)]

theorem Rep.reduce (h : Rep f w s g b B A) :
    ∃ c ≤ b, ∃ B' A', Reduced f w s g c B' A' := by
  classical
  let P := fun j ↦ ∃ B' A', Rep f w s g j B' A'
  have hex : ∃ j, P j := ⟨b, B, A, h⟩
  let j := Nat.find hex
  have hmin : ∀ i < j, ¬P i := fun _ hi ↦ Nat.find_min hex hi
  obtain ⟨C, T, ht⟩ := (show P j from Nat.find_spec hex)
  refine ⟨j, Nat.find_min' hex ⟨B, A, h⟩, C, T, ht, ?_, ?_⟩
  · intro d hd hdA
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero ht.ne hd
    have hdj := (natDegree_le_of_dvd hd ht.ne).trans ht.den
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hd0]
    suffices d.natDegree = 0 by simp [this]
    by_contra hn
    exact hmin (j - d.natDegree) (by omega) (ht.cancel hd hdA)
  · by_cases htight : C.natDegree = j
    · exact Or.inl htight
    right
    have hd := ht.den
    by_contra! hn
    apply hmin (j - 1) (by omega)
    refine ⟨C, T, ht.ne, by omega, ?_, ht.eqn⟩
    intro i
    by_cases hz : T i = 0
    · simp [hz]
    have hi := hn i hz
    have hu := ht.num i
    omega

/-- A nonzero intersection produces a reduced relation of degree below k.
This part needs no directness assumption. -/
theorem exists_reduced (hne : space f w (s + k) ⊓ polynomialBlock k g ≠ ⊥) :
    ∃ b < k, ∃ B A, Reduced f w s g b B A := by
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨u, hu, rfl⟩ := mem_polynomialBlock.mp hp.2
  have hu0 := (mul_ne_zero_iff.mp hp0).2
  have huk := (short hu0).mp hu
  obtain ⟨A, hA, he⟩ := mem_space.mp hp.1
  have h : Rep f w s g (k - 1) u A := by
    refine ⟨hu0, by omega, ?_, he⟩
    intro i
    have hi := hA i
    rw [show w i + (s + k) = w i + s + (k - 1) + 1 by omega, bound] at hi
    exact hi
  obtain ⟨b, hb, B, T, ht⟩ := h.reduce
  exact ⟨b, by omega, B, T, ht⟩

/-- Cross multiplication in the direct sum, with a separate bound on
each coefficient. The comparison costs the sum of the assigned degrees. -/
theorem Rep.cross (h : Rep f w s g b B A) (h' : Rep f w s g c u V)
    (hi : Function.Injective (blocks f w (s + b + c + 1))) (i : ι) :
    A i * u = B * V i := by
  let n := s + b + c + 1
  let P : (i : ι) → degreeLT F (w i + n) := fun j ↦ ⟨A j * u, by
    rw [show w j + n = w j + (s + b + c) + 1 by unfold n; omega, bound]
    apply natDegree_mul_le.trans
    have := h.num j
    have := h'.den
    omega⟩
  let Q : (i : ι) → degreeLT F (w i + n) := fun j ↦ ⟨V j * B, by
    rw [show w j + n = w j + (s + b + c) + 1 by unfold n; omega, bound]
    apply natDegree_mul_le.trans
    have := h'.num j
    have := h.den
    omega⟩
  have he : P = Q := by
    apply hi
    change (∑ j, f j * (A j * u)) = ∑ j, f j * (V j * B)
    rw [dot_mul, dot_mul, h.eqn, h'.eqn, mul_right_comm]
  rw [mul_comm B]
  exact congrArg Subtype.val (congrFun he i)

/-- Divisibility follows from polynomial primitivity, without requiring
any single numerator coordinate to be coprime to the denominator. -/
theorem Reduced.dvd (h : Reduced f w s g b B A) (hu : u ≠ 0)
    (he : ∀ i, A i * u = B * V i) : B ∣ u := by
  classical
  let d := gcd B u
  have hd : d ≠ 0 := gcd_ne_zero_of_right hu
  have hB : d * (B / d) = B := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left _ _)
  have hU : d * (u / d) = u := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right _ _)
  have hc : IsCoprime (B / d) (u / d) := isCoprime_div_gcd_div_gcd hu
  have ht : IsUnit (B / d) := by
    apply h.primitive _ ⟨d, by rw [mul_comm]; exact hB.symm⟩
    intro i
    apply hc.dvd_of_dvd_mul_right
    refine ⟨V i, ?_⟩
    apply mul_left_cancel₀ hd
    rw [mul_left_comm d, hU, ← mul_assoc d, hB, he i]
  have hBd : B ∣ d := ht.dvd_mul_right.mp (by rw [hB])
  exact hBd.trans (gcd_dvd_right _ _)

/-- Every relation is obtained by multiplying the reduced one. The degree
of the multiplier is bounded even when B has a zero at infinity. -/
theorem Reduced.factor (h : Reduced f w s g b B A) (h' : Rep f w s g c u V)
    (hi : Function.Injective (blocks f w (s + b + c + 1))) :
    ∃ z : F[X], z ≠ 0 ∧ b + z.natDegree ≤ c ∧ u = B * z ∧ ∀ i, V i = A i * z := by
  have hc := h.toRep.cross h' hi
  obtain ⟨z, he⟩ := h.dvd h'.ne hc
  have hz : z ≠ 0 := (mul_ne_zero_iff.mp (he ▸ h'.ne : B * z ≠ 0)).2
  have hV : ∀ i, V i = A i * z := by
    intro i
    apply mul_left_cancel₀ h.ne
    rw [← hc, he, mul_left_comm]
  refine ⟨z, hz, ?_, he, hV⟩
  rcases h.tight with hB | ⟨i, hA, hdeg⟩
  · have hd := h'.den
    rwa [he, natDegree_mul h.ne hz, hB] at hd
  · have hd := h'.num i
    rw [hV i, natDegree_mul hA hz, hdeg] at hd
    omega

/-- A reduced denominator and its numerator are unique up to a nonzero
scalar. In particular the assigned degree is unique. -/
theorem Reduced.unique (h : Reduced f w s g b B A) (h' : Reduced f w s g c u V)
    (hi : Function.Injective (blocks f w (s + b + c + 1))) :
    b = c ∧ ∃ a : F, a ≠ 0 ∧ u = B * C a ∧ ∀ i, V i = A i * C a := by
  obtain ⟨z, hz, hd, hu, hV⟩ := h.factor h'.toRep hi
  obtain ⟨_, _, hd', _⟩ := h'.factor h.toRep
    (by rw [show s + c + b = s + b + c by omega]; exact hi)
  obtain ⟨a, ha⟩ := natDegree_eq_zero.mp (show z.natDegree = 0 by omega)
  refine ⟨by omega, a, ?_, by rwa [ha], by simpa only [ha] using hV⟩
  intro ha0
  exact hz (by rw [← ha, ha0, map_zero])

private theorem short_product {p z : F[X]} (hp : p.natDegree ≤ n + b)
    (hz : z ∈ degreeLT F (k - b)) : p * z ∈ degreeLT F (n + k) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hz0 : z = 0
  · simp [hz0]
  rw [short (mul_ne_zero hp0 hz0), natDegree_mul hp0 hz0]
  rw [short hz0] at hz
  omega

theorem Rep.subset (h : Rep f w s g b B A) (k : ℕ) :
    polynomialBlock (k - b) (g * B) ≤ space f w (s + k) ⊓ polynomialBlock k g := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hp
  refine ⟨mem_space.mpr ⟨fun i ↦ A i * z, ?_, ?_⟩, mem_polynomialBlock.mpr
    ⟨B * z, ?_, (mul_assoc _ _ _).symm⟩⟩
  · intro i
    rw [← Nat.add_assoc]
    exact short_product (h.num i) hz
  · rw [dot_mul, h.eqn]
  · simpa only [zero_add] using short_product (n := 0) (by simpa using h.den) hz

/-- The intersection is precisely the block generated by f · A = g B.
The same statement for b ≥ k gives the zero subspace. -/
theorem Reduced.intersection (h : Reduced f w s g b B A)
    (hi : Function.Injective (blocks f w (s + b + k))) :
    space f w (s + k) ⊓ polynomialBlock k g = polynomialBlock (k - b) (g * B) := by
  refine le_antisymm ?_ (h.toRep.subset k)
  intro p hp
  obtain ⟨t, ht, rfl⟩ := mem_polynomialBlock.mp hp.2
  by_cases ht0 : t = 0
  · simp [ht0]
  obtain ⟨V, hV, he⟩ := mem_space.mp hp.1
  have htk := (short ht0).mp ht
  have h' : Rep f w s g (k - 1) t V := by
    refine ⟨ht0, by omega, ?_, he⟩
    intro i
    have hv := hV i
    rw [show w i + (s + k) = w i + s + (k - 1) + 1 by omega, bound] at hv
    exact hv
  obtain ⟨z, hz, hd, htz, _⟩ := h.factor h'
    (by rw [show s + b + (k - 1) + 1 = s + b + k by omega]; exact hi)
  exact mem_polynomialBlock.mpr ⟨z, (short hz).mpr (by omega), by rw [htz, mul_assoc]⟩

theorem Reduced.free (h : Reduced f w s g b B A) (hk : k ≤ b)
    (hi : Function.Injective (blocks f w (s + b + k))) :
    space f w (s + k) ⊓ polynomialBlock k g = ⊥ := by
  rw [h.intersection hi, Nat.sub_eq_zero_of_le hk]
  apply (Submodule.eq_bot_iff _).mpr
  intro p hp
  obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hp
  by_cases hz0 : z = 0
  · rw [hz0, mul_zero]
  exact (Nat.not_lt_zero _ ((short hz0).mp hz)).elim

theorem Reduced.dimension (h : Reduced f w s g b B A) (hg : g ≠ 0)
    (hi : Function.Injective (blocks f w (s + b + k))) :
    finrank F ↥(space f w (s + k) ⊓ polynomialBlock k g) = k - b := by
  rw [h.intersection hi, finrank_polynomialBlock (mul_ne_zero hg h.ne)]

/-- The assigned degree is zero exactly for the inner speeds. -/
theorem Reduced.inner_iff (h : Reduced f w s g b B A)
    (hi : Function.Injective (blocks f w (s + b + 1))) :
    g ∈ space f w (s + 1) ↔ b = 0 := by
  constructor
  · intro hm
    obtain ⟨V, hV, he⟩ := mem_space.mp hm
    have h' : Rep f w s g 0 1 V := by
      refine ⟨one_ne_zero, natDegree_one.le, ?_, by rwa [mul_one]⟩
      intro i
      rw [add_zero]
      exact bound.mp (by rw [Nat.add_assoc]; exact hV i)
    obtain ⟨_, _, hd, _⟩ := h.factor h' hi
    omega
  · intro hb
    subst b
    obtain ⟨a, ha⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h.den)
    have ha0 : a ≠ 0 := fun e ↦ h.ne (by rw [← ha, e, map_zero])
    have hm : g * B ∈ space f w (s + 1) := by
      refine mem_space.mpr ⟨A, ?_, h.eqn⟩
      intro i
      rw [← Nat.add_assoc, bound]
      exact h.num i
    have hz := (space f w (s + 1)).smul_mem a⁻¹ hm
    rwa [← ha, mul_comm g, ← smul_eq_C_mul, inv_smul_smul₀ ha0] at hz

/-- The intersection theorem using the single directness hypothesis
provided by the decomposition at level L. -/
theorem decompose_intersection (hg : g ≠ 0) (hL : s + 2 * k ≤ L + 2)
    (hi : Function.Injective (blocks f w (L + 1)))
    (hne : space f w (s + k) ⊓ polynomialBlock k g ≠ ⊥) :
    ∃ b < k, ∃ B A, Reduced f w s g b B A ∧
      space f w (s + k) ⊓ polynomialBlock k g = polynomialBlock (k - b) (g * B) ∧
      finrank F ↥(space f w (s + k) ⊓ polynomialBlock k g) = k - b := by
  obtain ⟨b, hb, B, A, h⟩ := exists_reduced hne
  have hi' := ShiftDecomposition.injective_mono (show s + b + k ≤ L + 1 by omega) hi
  exact ⟨b, hb, B, A, h, h.intersection hi', h.dimension hg hi'⟩

section Fibers

variable {U T : Submodule F (CoeffSpace F n)} {x y z : CoeffSpace F n}

/-- The coefficient functionals of x and y have identical restriction to U. -/
def agrees (U : Submodule F (CoeffSpace F n)) (y x : CoeffSpace F n) : Prop :=
  kills U (x - y)

theorem agrees_iff : agrees U y x ↔ ∀ p ∈ U, coeffPairing x p = coeffPairing y p := by
  rw [agrees, kills, map_sub, Submodule.mem_dualAnnihilator]
  simp only [LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- A prescribed restriction extends to a functional killing T exactly
when that restriction vanishes on the intersection. -/
theorem compatible_iff :
    kills (U ⊓ T) y ↔ ∃ x, agrees U y x ∧ kills T x := by
  unfold agrees kills
  rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, d, hd, he⟩
    obtain ⟨x, rfl⟩ := (coefficientPairingDualEquiv n).surjective d
    refine ⟨x, ?_, hd⟩
    rw [map_sub, ← he, show ∀ t : Dual F (CoeffSpace F n), t - (a + t) = -a from fun _ ↦ by abel]
    exact Submodule.neg_mem _ ha
  · rintro ⟨x, hx, hx'⟩
    refine ⟨_, Submodule.neg_mem _ hx, _, hx', ?_⟩
    rw [map_sub]
    abel

private theorem translate_iff (hz : kills U z) : kills U x ↔ kills U (x - z) := by
  unfold kills at hz ⊢
  rw [map_sub]
  exact ⟨fun hx ↦ Submodule.sub_mem _ hx hz, fun h ↦ by
    simpa only [sub_add_cancel] using Submodule.add_mem _ h hz⟩

theorem agrees_card (U : Submodule F (CoeffSpace F n)) (y : CoeffSpace F n) :
    Nat.card {x // agrees U y x} = Nat.card {x // kills U x} :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.subRight y) fun _ ↦ Iff.rfl)

theorem joint_card (hy : kills (U ⊓ T) y) :
    Nat.card {x // agrees U y x ∧ kills T x} = Nat.card {x // kills (U ⊔ T) x} := by
  obtain ⟨z, hz, hz'⟩ := compatible_iff.mp hy
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.subRight z)
  intro x
  rw [Equiv.subRight_apply, kills_sup, agrees, translate_iff hz, sub_sub_sub_cancel_right,
    translate_iff hz']

open Classical in
/-- The conditional law for a pair of arbitrary subspaces. The exponent
is the rank added by T modulo U. All sample counts are exact integers. -/
theorem conditional_count [Fintype F] (U T : Submodule F (CoeffSpace F n))
    (y : CoeffSpace F n) :
    Nat.card {x // agrees U y x ∧ kills T x} *
        Fintype.card F ^ (finrank F T - finrank F ↥(U ⊓ T)) =
      if kills (U ⊓ T) y then Nat.card {x // agrees U y x} else 0 := by
  classical
  split
  next h => rw [joint_card h, agrees_card, kills_sup_conditional]
  next h =>
    letI : IsEmpty {x // agrees U y x ∧ kills T x} :=
      ⟨fun x ↦ h (compatible_iff.mpr ⟨x.val, x.property⟩)⟩
    simp

end Fibers

section PolynomialFibers

variable {W : Submodule F F[X]}

/-- The coefficient subspace for the polynomials of W in the sample window. -/
def coeffSubspace (n : ℕ) (W : Submodule F F[X]) : Submodule F (CoeffSpace F n) :=
  W.comap (coefficientPolynomialLinear n)

private theorem reconstruct {p : F[X]} (hp : p ∈ degreeLT F n) :
    coefficientPolynomialLinear n (coeffVector n p) = p := by
  have h : (⟨coefficientPolynomialLinear n (coeffVector n p),
      coefficientPolynomialLinear_mem_degreeLT n _⟩ : degreeLT F n) = ⟨p, hp⟩ := by
    apply (degreeLTEquiv F n).injective
    exact coeffVector_coefficientPolynomialLinear n _
  exact congrArg Subtype.val h

theorem space_bound (hf : ∀ i, (f i).natDegree + w i ≤ D) (n : ℕ) :
    space f w n ≤ degreeLT F (D + n) := by
  intro p hp
  obtain ⟨A, hA, rfl⟩ := mem_space.mp hp
  apply Submodule.sum_mem
  intro i _
  by_cases h0 : f i * A i = 0
  · simp [h0]
  have ht := (short (mul_ne_zero_iff.mp h0).2).mp (hA i)
  rw [short h0]
  apply natDegree_mul_le.trans_lt
  have := hf i
  omega

theorem agrees_polynomial_iff (hW : W ≤ degreeLT F n) (y x : CoeffSpace F n) :
    agrees (coeffSubspace n W) y x ↔
      ∀ p ∈ W, coeffPairing x (coeffVector n p) = coeffPairing y (coeffVector n p) := by
  rw [agrees_iff]
  constructor
  · intro h p hp
    apply h
    exact Submodule.mem_comap.mpr (by rw [reconstruct (hW hp)]; exact hp)
  · intro h v hv
    have he := h _ (Submodule.mem_comap.mp hv)
    rwa [coeffVector_coefficientPolynomialLinear] at he

theorem agrees_space_iff (hf : ∀ i, (f i).natDegree + w i ≤ D)
    (y x : CoeffSpace F (D + s + k)) :
    agrees (coeffSubspace (D + s + k) (space f w (s + k))) y x ↔
      ∀ p ∈ space f w (s + k), coeffPairing x (coeffVector (D + s + k) p) =
        coeffPairing y (coeffVector (D + s + k) p) :=
  agrees_polynomial_iff (by rw [Nat.add_assoc]; exact space_bound hf (s + k)) y x

theorem map_inf_block (hg : g ≠ 0) (hd : g.natDegree ≤ D) (W : Submodule F F[X]) (k : ℕ) :
    (coeffSubspace (D + k) W ⊓ shiftBlock D k g).map (coefficientPolynomialLinear (D + k)) =
      W ⊓ polynomialBlock k g := by
  rw [← map_shiftBlock hg hd]
  ext p
  constructor
  · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
    exact ⟨hv, v, hv', rfl⟩
  · rintro ⟨hp, v, hv, rfl⟩
    exact ⟨v, ⟨hp, hv⟩, rfl⟩

private theorem kills_polynomial_iff (U : Submodule F (CoeffSpace F n)) (y : CoeffSpace F n) :
    kills U y ↔ ∀ p ∈ U.map (coefficientPolynomialLinear n),
      coeffPairing y (coeffVector n p) = 0 := by
  rw [kills, Submodule.mem_dualAnnihilator]
  constructor
  · rintro h _ ⟨v, hv, rfl⟩
    rw [coeffVector_coefficientPolynomialLinear]
    exact h v hv
  · intro h v hv
    have he := h _ (Submodule.mem_map_of_mem hv)
    rw [coeffVector_coefficientPolynomialLinear] at he
    exact he

open Classical in
/-- Agreement on W is the conditioning event. A hit of g imposes
exactly k minus the dimension of the polynomial intersection. -/
theorem conditional_polynomial [Fintype F] (hg : g ≠ 0) (hd : g.natDegree ≤ D)
    (W : Submodule F F[X]) (y : CoeffSpace F (D + k)) :
    Nat.card {x // agrees (coeffSubspace (D + k) W) y x ∧ InKernel D k g x} *
        Fintype.card F ^ (k - finrank F ↥(W ⊓ polynomialBlock k g)) =
      if ∀ p ∈ W ⊓ polynomialBlock k g, coeffPairing y (coeffVector (D + k) p) = 0
      then Nat.card {x // agrees (coeffSubspace (D + k) W) y x} else 0 := by
  classical
  have hc := conditional_count (coeffSubspace (D + k) W) (shiftBlock D k g) y
  rw [finrank_shiftBlock hg hd,
    (Submodule.equivMapOfInjective _ (coefficientPolynomialLinear_injective (D + k))
      (coeffSubspace (D + k) W ⊓ shiftBlock D k g)).finrank_eq, map_inf_block hg hd] at hc
  simp_rw [inKernel_iff_kills]
  simp_rw [kills_polynomial_iff (coeffSubspace (D + k) W ⊓ shiftBlock D k g) y,
    map_inf_block hg hd] at hc
  exact hc

theorem conditional_free [Fintype F] (hg : g ≠ 0) (hd : g.natDegree ≤ D)
    (hfree : W ⊓ polynomialBlock k g = ⊥) (y : CoeffSpace F (D + k)) :
    Nat.card {x // agrees (coeffSubspace (D + k) W) y x ∧ InKernel D k g x} *
        Fintype.card F ^ k =
      Nat.card {x // agrees (coeffSubspace (D + k) W) y x} := by
  have hc := conditional_polynomial hg hd W y
  rw [hfree, finrank_bot, Nat.sub_zero, if_pos] at hc
  · exact hc
  · intro p hp
    change p = 0 at hp
    rw [hp, show coeffVector (D + k) (0 : F[X]) = 0 by ext; simp [coeffVector]]
    exact (coefficientPairingDualEquiv _ y).map_zero

end PolynomialFibers

/-- The event C_A of equation (14). Only the polynomial numerator and
the residual window occur in the restriction test. -/
def numeratorEvent (f A : ι → F[X]) (r : ℕ) (y : CoeffSpace F n) : Prop :=
  ∀ z ∈ degreeLT F r,
    coeffPairing y (coeffVector n (∑ i, f i * (A i * z))) = 0

theorem Rep.event_iff (h : Rep f w s g b B A) (r : ℕ) (y : CoeffSpace F n) :
    (∀ p ∈ polynomialBlock r (g * B), coeffPairing y (coeffVector n p) = 0) ↔
      numeratorEvent f A r y := by
  constructor
  · intro hx z hz
    rw [dot_mul, h.eqn]
    exact hx _ (mem_polynomialBlock.mpr ⟨z, hz, rfl⟩)
  · intro hx p hp
    obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hp
    simpa only [dot_mul, h.eqn] using hx z hz

open Classical in
/-- Equation (14) with denominators cleared. For a sample y, the
conditioning event is the set of all x with the same restriction to W.
Every restriction represented this way has a nonempty fiber. -/
theorem Reduced.conditional [Fintype F] (h : Reduced f w s g b B A)
    (hg : g ≠ 0) (hd : g.natDegree ≤ D + s) (hb : b < k)
    (hi : Function.Injective (blocks f w (s + b + k))) (y : CoeffSpace F (D + s + k)) :
    Nat.card {x // agrees (coeffSubspace (D + s + k) (space f w (s + k))) y x ∧
        InKernel (D + s) k g x} * Fintype.card F ^ b =
      if numeratorEvent f A (k - b) y
      then Nat.card {x // agrees (coeffSubspace (D + s + k) (space f w (s + k))) y x}
      else 0 := by
  classical
  have hc := conditional_polynomial hg hd (space f w (s + k)) y
  rw [h.intersection hi, finrank_polynomialBlock (mul_ne_zero hg h.ne),
    Nat.sub_sub_self hb.le] at hc
  simpa only [h.toRep.event_iff] using hc

open Classical in
/-- Combining (13) and (14) for every nonfree speed, starting only from
the directness hypothesis at level L and a nontrivial intersection. -/
theorem nonfree_law [Fintype F] (hg : g ≠ 0) (hd : g.natDegree ≤ D + s)
    (hL : s + 2 * k ≤ L + 2) (hi : Function.Injective (blocks f w (L + 1)))
    (hne : space f w (s + k) ⊓ polynomialBlock k g ≠ ⊥) :
    ∃ b < k, ∃ B A, Reduced f w s g b B A ∧
      space f w (s + k) ⊓ polynomialBlock k g = polynomialBlock (k - b) (g * B) ∧
      finrank F ↥(space f w (s + k) ⊓ polynomialBlock k g) = k - b ∧
      ∀ y : CoeffSpace F (D + s + k),
        Nat.card {x // agrees (coeffSubspace (D + s + k) (space f w (s + k))) y x ∧
            InKernel (D + s) k g x} * Fintype.card F ^ b =
          if numeratorEvent f A (k - b) y
          then Nat.card {x // agrees (coeffSubspace (D + s + k) (space f w (s + k))) y x}
          else 0 := by
  obtain ⟨b, hb, B, A, h, he, hdim⟩ := decompose_intersection hg hL hi hne
  exact ⟨b, hb, B, A, h, he, hdim, h.conditional hg hd hb
    (ShiftDecomposition.injective_mono (by omega) hi)⟩

/-- Conditional probability as a ratio of finite sample counts. -/
def hitProbability (W : Submodule F F[X]) (g : F[X]) (D k : ℕ)
    (y : CoeffSpace F (D + k)) : ℝ :=
  (Nat.card {x // agrees (coeffSubspace (D + k) W) y x ∧ InKernel D k g x} : ℝ) /
    Nat.card {x // agrees (coeffSubspace (D + k) W) y x}

theorem agrees_card_pos [Finite F] (U : Submodule F (CoeffSpace F n)) (y : CoeffSpace F n) :
    0 < Nat.card {x // agrees U y x} := by
  letI := Fintype.ofFinite F
  rw [agrees_card, kills_card]
  positivity

private theorem probability_of_count [Fintype F] {W : Submodule F F[X]}
    {y : CoeffSpace F (D + k)}
    (hc : Nat.card {x // agrees (coeffSubspace (D + k) W) y x ∧ InKernel D k g x} *
      Fintype.card F ^ b = Nat.card {x // agrees (coeffSubspace (D + k) W) y x}) :
    hitProbability W g D k y = 1 / (Fintype.card F : ℝ) ^ b := by
  have hp := agrees_card_pos (coeffSubspace (D + k) W) y
  rw [hitProbability, div_eq_div_iff (by positivity) (by positivity), one_mul]
  exact_mod_cast hc

theorem probability_free [Fintype F] {W : Submodule F F[X]}
    (hg : g ≠ 0) (hd : g.natDegree ≤ D) (hfree : W ⊓ polynomialBlock k g = ⊥)
    (y : CoeffSpace F (D + k)) :
    hitProbability W g D k y = 1 / (Fintype.card F : ℝ) ^ k :=
  probability_of_count (conditional_free hg hd hfree y)

open Classical in
/-- The real-valued form of (14). -/
theorem Reduced.probability [Fintype F] (h : Reduced f w s g b B A)
    (hg : g ≠ 0) (hd : g.natDegree ≤ D + s) (hb : b < k)
    (hi : Function.Injective (blocks f w (s + b + k))) (y : CoeffSpace F (D + s + k)) :
    hitProbability (space f w (s + k)) g (D + s) k y =
      if numeratorEvent f A (k - b) y then 1 / (Fintype.card F : ℝ) ^ b else 0 := by
  classical
  have hc := h.conditional hg hd hb hi y
  split
  next hy =>
    rw [if_pos hy] at hc
    exact probability_of_count hc
  next hy =>
    rw [if_neg hy] at hc
    have hz := (mul_eq_zero.mp hc).resolve_right (by positivity)
    rw [hitProbability, hz, Nat.cast_zero, zero_div]

/-- The common event C_A alone imposes exactly k-b independent equations. -/
theorem Reduced.numerator_card [Fintype F] (h : Reduced f w s g b B A)
    (hg : g ≠ 0) (hd : g.natDegree ≤ D + s)
    (hi : Function.Injective (blocks f w (s + b + k))) :
    Nat.card {y : CoeffSpace F (D + s + k) // numeratorEvent f A (k - b) y} *
      Fintype.card F ^ (k - b) = Fintype.card F ^ (D + s + k) := by
  let U := coeffSubspace (D + s + k) (space f w (s + k)) ⊓ shiftBlock (D + s) k g
  have hm : U.map (coefficientPolynomialLinear (D + s + k)) =
      polynomialBlock (k - b) (g * B) := (map_inf_block hg hd _ _).trans (h.intersection hi)
  have hdU : finrank F U = k - b := by
    rw [(Submodule.equivMapOfInjective _ (coefficientPolynomialLinear_injective _) U).finrank_eq,
      hm, finrank_polynomialBlock (mul_ne_zero hg h.ne)]
  have he (y : CoeffSpace F (D + s + k)) : numeratorEvent f A (k - b) y ↔ kills U y := by
    rw [kills_polynomial_iff, hm, h.toRep.event_iff]
  rw [Nat.card_congr (Equiv.subtypeEquivRight he), ← hdU, kills_card_mul]

end

end FunctionFieldLRC.Quadratic.BlockIntersection
