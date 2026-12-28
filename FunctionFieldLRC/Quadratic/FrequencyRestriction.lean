import FunctionFieldLRC.Quadratic.ProjectSingle

/-!
# Restricting a coefficient functional to multiples of a quadratic

Restriction preserves the uniform law. On a kernel whose defining
polynomial is coprime to the quadratic it is bijective onto the
shorter event. On a kernel divisible by the quadratic it instead
removes the factor without shortening the block.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal Rank
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {R f g : F[X]} {S : Finset F[X]} {D r : ℕ}

omit [Fintype F] in
private theorem quadratic_ne (hR : R.natDegree = 2) : R ≠ 0 := by
  intro h
  simp [h] at hR

open Classical in
/-- Dual of multiplication by a quadratic on the shorter coefficient space. -/
def frequencyMap (D r : ℕ) (R : F[X]) :
    CoeffSpace F (D + (r + 2)) →ₗ[F] CoeffSpace F (D + r) :=
  if hR : R.natDegree = 2 then
    (uniform_restriction (m := D + (r + 2)) (n := D + r) (r := 2)
      (by omega) (quadratic_ne hR) hR.le).choose
  else 0

theorem frequencyMap_pair (hR : R.natDegree = 2) (x : CoeffSpace F (D + (r + 2)))
    (u : F[X]) (hu : u ∈ degreeLT F (D + r)) :
    coeffPairing (frequencyMap D r R x) (coeffVector (D + r) u) =
      coeffPairing x (coeffVector (D + (r + 2)) (R * u)) := by
  rw [frequencyMap, dif_pos hR]
  exact (uniform_restriction (m := D + (r + 2)) (n := D + r) (r := 2)
    (by omega) (quadratic_ne hR) hR.le).choose_spec.1 x u hu

theorem frequencyMap_sum_nat (D r : ℕ) (hR : R.natDegree = 2)
    (b : CoeffSpace F (D + r) → ℕ) :
    ∑ x, b (frequencyMap D r R x) = Fintype.card F ^ 2 * ∑ y, b y := by
  rw [frequencyMap, dif_pos hR]
  exact (uniform_restriction (m := D + (r + 2)) (n := D + r) (r := 2)
    (by omega) (quadratic_ne hR) hR.le).choose_spec.2 b

theorem frequencyMap_preimage (hR : R.natDegree = 2) (V : CoeffSpace F (D + r) → Prop) :
    Nat.card {x // V (frequencyMap D r R x)} =
      Fintype.card F ^ 2 * Nat.card {z // V z} := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  simpa [Finset.sum_boole] using frequencyMap_sum_nat D r hR (fun z => if V z then 1 else 0)

theorem frequencyMap_sum (D r : ℕ) (hR : R.natDegree = 2)
    (u : CoeffSpace F (D + r) → ℝ) :
    ∑ x, u (frequencyMap D r R x) = (Fintype.card F : ℝ) ^ 2 * ∑ y, u y := by
  classical
  let W := frequencyMap D r R
  rw [← Fintype.sum_fiberwise W (fun x => u (W x)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hc : Fintype.card {x // W x = y} = Fintype.card F ^ 2 := by
    rw [Fintype.card_subtype]
    simpa [Finset.sum_boole, W] using frequencyMap_sum_nat D r hR (fun z => if z = y then 1 else 0)
  have he (x : {x // W x = y}) : u (W x.val) = u y := congrArg u x.property
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, Nat.cast_pow]

omit [Fintype F] in
private theorem frequency_mul {p z : F[X]} {i n : ℕ}
    (h : p.natDegree + i ≤ n) (hz : z ∈ degreeLT F i) : p * z ∈ degreeLT F n := by
  by_cases he : p * z = 0
  · simp [he]
  have hlt := (natDegree_lt_iff_degree_lt (mul_ne_zero_iff.mp he).2).mpr
    (mem_degreeLT.mp hz)
  exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt he).mp
    (natDegree_mul_le.trans_lt (by omega)))

theorem frequencyMap_event (hR : R.natDegree = 2) (hf : f ≠ 0) (hd : f.natDegree ≤ D)
    {x : CoeffSpace F (D + (r + 2))} (hx : InKernel D (r + 2) f x) :
    event f r (frequencyMap D r R x) := by
  rw [← event_iff_inKernel hf hd, event_iff] at hx
  rw [event_iff]
  intro z hz
  rw [frequencyMap_pair hR x _ (frequency_mul (by omega) hz), mul_left_comm R]
  exact hx _ (frequency_mul (by omega) hz)

theorem frequencyMap_kernel_iff (hR : R.natDegree = 2) (hg : g ≠ 0)
    (hD : g.natDegree ≤ D) (hdvd : R ∣ g) (x : CoeffSpace F (D + (r + 2))) :
    InKernel D (r + 2) g x ↔ event (g / R) (r + 2) (frequencyMap D r R x) := by
  have he := EuclideanDomain.mul_div_cancel' (quadratic_ne hR) hdvd
  have hq : g / R ≠ 0 := fun h => hg (by rw [← he, h, mul_zero])
  have hdeg := congrArg natDegree he
  rw [natDegree_mul (quadratic_ne hR) hq] at hdeg
  rw [← event_iff_inKernel hg hD, event_iff, event_iff]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  rw [frequencyMap_pair hR x _ (frequency_mul (by omega) hz), ← mul_assoc, he]

theorem frequencyMap_fibre_iff (hR : R.natDegree = 2) (hg : g ≠ 0)
    (hmem : g ∈ homogeneousFibre D S R 0) (x : CoeffSpace F (D + (r + 2))) :
    InKernel D (r + 2) g x ↔ event (g / R) (r + 2) (frequencyMap D r R x) := by
  obtain ⟨_, hdvd, hD⟩ := mem_homogeneousFibre.mp hmem
  exact frequencyMap_kernel_iff hR hg hD hdvd x

private theorem frequencyMap_inj (hR : R.natDegree = 2)
    (hf : f ≠ 0) (hd : f.natDegree ≤ D) (hcop : IsCoprime f R)
    {x y : CoeffSpace F (D + (r + 2))}
    (hx : InKernel D (r + 2) f x) (hy : InKernel D (r + 2) f y)
    (he : frequencyMap D r R x = frequencyMap D r R y) : x = y := by
  have he' : frequencyMap D r R (x - y) = 0 := by rw [map_sub, he, sub_self]
  have h1 : event f (r + 2) (x - y) := by
    rw [event_iff_inKernel hf hd, inKernel_iff_mem_ker]
    rw [inKernel_iff_mem_ker] at hx hy
    exact Submodule.sub_mem _ hx hy
  have h2 : event R (D + r) (x - y) := by
    rw [event_iff]
    intro p hp
    rw [← frequencyMap_pair hR (x - y) p hp, he']
    simp [coeffPairing]
  have hb := block_sum (n := r + 2) (m := D + r) one_ne_zero hf (quadratic_ne hR)
    hcop (by omega) (by omega)
  rw [one_mul, one_mul,
    show max (r + 2 + f.natDegree) (D + r + R.natDegree) = D + (r + 2) by omega] at hb
  have hz := (event_sum hb _).mp ⟨h1, h2⟩
  rw [event_iff] at hz
  apply sub_eq_zero.mp
  apply (coefficientPairingDualEquiv _).injective
  rw [map_zero]
  apply LinearMap.ext
  intro v
  have h := hz _ (coefficientPolynomialLinear_mem_degreeLT _ v)
  rw [one_mul, coeffVector_coefficientPolynomialLinear] at h
  exact h

/-- Restriction induces a bijection between the long kernel and the short event. -/
theorem frequencyMap_bijective (r : ℕ) (hR : R.natDegree = 2)
    (hf : f ≠ 0) (hd : f.natDegree ≤ D) (hcop : IsCoprime f R) :
    Function.Bijective (fun x : {x // InKernel D (r + 2) f x} =>
      (⟨frequencyMap D r R x.val, frequencyMap_event hR hf hd x.property⟩ :
        {z : CoeffSpace F (D + r) // event f r z})) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y he
    exact Subtype.ext (frequencyMap_inj hR hf hd hcop x.property y.property
      (congrArg Subtype.val he))
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, inKernel_card hf hd,
      event_card hf (by omega), Nat.add_sub_cancel]

/-- Counting over any subevent of the restriction, with no loss of a fibre factor. -/
theorem frequencyMap_count (hR : R.natDegree = 2) (hf : f ≠ 0)
    (hd : f.natDegree ≤ D) (hcop : IsCoprime f R) (V : CoeffSpace F (D + r) → Prop) :
    Nat.card {x // V (frequencyMap D r R x) ∧ InKernel D (r + 2) f x} =
      Nat.card {z // V z ∧ event f r z} := by
  let e := Equiv.ofBijective _ (frequencyMap_bijective r hR hf hd hcop)
  apply Nat.card_congr
  refine (Equiv.subtypeEquivRight (fun _ => and_comm)).trans ?_
  refine (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans ?_
  refine (Equiv.subtypeEquiv e (q := fun z => V z.val) (fun _ => Iff.rfl)).trans ?_
  exact (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
    (Equiv.subtypeEquivRight (fun _ => and_comm))

end
end FunctionFieldLRC.Quadratic.LinearRange
