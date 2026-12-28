import FunctionFieldLRC.Basic

/-!
# Covering multiplicity of the partial-circulant kernels

For a speed family `family`, the covering multiplicity at `x` is the number
of blocks whose kernel contains `x`.  This file derives its elementary facts
from `Basic.IsCoveringFamily`: every nonzero speed of degree at most `D` has a
kernel of cardinality `q^D`, hence the total multiplicity and its uniform mean
are exact.  In particular a cover has strictly positive excess over `q^k`.
-/

namespace FunctionFieldLRC
namespace Rank

open Polynomial
open scoped BigOperators

noncomputable section

/-- The `k` kernel equations belonging to a speed, as a linear map. -/
def kernelEquationMap
    {F : Type*} [Field F] (D k : ℕ) (f : F[X]) :
    CoeffSpace F (D + k) →ₗ[F] CoeffSpace F k where
  toFun x j :=
    coeffPairing x (coeffVector (D + k) (X ^ (j : ℕ) * f))
  map_add' x y := by
    funext j
    unfold coeffPairing
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext j
    unfold coeffPairing
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

@[simp] theorem kernelEquationMap_apply
    {F : Type*} [Field F] (D k : ℕ) (f : F[X])
    (x : CoeffSpace F (D + k)) (j : Fin k) :
    kernelEquationMap D k f x j =
      coeffPairing x (coeffVector (D + k) (X ^ (j : ℕ) * f)) := rfl

theorem inKernel_iff_mem_ker
    {F : Type*} [Field F] {D k : ℕ} {f : F[X]}
    (x : CoeffSpace F (D + k)) :
    InKernel D k f x ↔ x ∈ LinearMap.ker (kernelEquationMap D k f) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    funext j
    exact h j
  · intro h j
    exact congrFun h j

/-- The polynomial represented by a finite coefficient vector. -/
def coefficientPolynomialLinear
    {F : Type*} [Field F] (n : ℕ) : CoeffSpace F n →ₗ[F] F[X] where
  toFun a := ∑ i : Fin n, C (a i) * X ^ (i : ℕ)
  map_add' a b := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [smul_eq_C_mul]
    ring

@[simp] theorem coefficientPolynomialLinear_apply
    {F : Type*} [Field F] (n : ℕ) (a : CoeffSpace F n) :
    coefficientPolynomialLinear n a =
      ∑ i : Fin n, C (a i) * X ^ (i : ℕ) := rfl

theorem coefficientPolynomialLinear_mem_degreeLT
    {F : Type*} [Field F] (n : ℕ) (a : CoeffSpace F n) :
    coefficientPolynomialLinear n a ∈ Polynomial.degreeLT F n := by
  change (∑ i : Fin n, C (a i) * X ^ (i : ℕ)) ∈
    Polynomial.degreeLT F n
  apply Submodule.sum_mem
  intro i hi
  apply Polynomial.mem_degreeLT.mpr
  exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
    (WithBot.coe_lt_coe.mpr i.is_lt)

@[simp] theorem coeffVector_coefficientPolynomialLinear
    {F : Type*} [Field F] (n : ℕ) (a : CoeffSpace F n) :
    coeffVector n (coefficientPolynomialLinear n a) = a := by
  classical
  funext i
  change (Polynomial.lcoeff F (i : ℕ))
    (∑ j : Fin n, C (a j) * X ^ (j : ℕ)) = a i
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    have hval : (i : ℕ) ≠ (j : ℕ) := fun hij ↦ hji (Fin.ext hij.symm)
    simp [hval]
  · simp

theorem coefficientPolynomialLinear_injective
    {F : Type*} [Field F] (n : ℕ) :
    Function.Injective (coefficientPolynomialLinear (F := F) n) := by
  intro a b hab
  have := congrArg (coeffVector n) hab
  calc
    a = coeffVector n (coefficientPolynomialLinear n a) :=
      (coeffVector_coefficientPolynomialLinear n a).symm
    _ = coeffVector n (coefficientPolynomialLinear n b) := this
    _ = b := coeffVector_coefficientPolynomialLinear n b

/-- The map sending coefficient labels `(a_j)` to the coefficient vector of
`(sum_j a_j T^j) f`.  It is the coefficient-pairing transpose of
`kernelEquationMap`. -/
def speedBlockLinear
    {F : Type*} [Field F] (D k : ℕ) (f : F[X]) :
    CoeffSpace F k →ₗ[F] CoeffSpace F (D + k) where
  toFun a i :=
    ∑ j : Fin k, a j * (X ^ (j : ℕ) * f).coeff i
  map_add' a b := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

@[simp] theorem speedBlockLinear_apply
    {F : Type*} [Field F] (D k : ℕ) (f : F[X])
    (a : CoeffSpace F k) (i : Fin (D + k)) :
    speedBlockLinear D k f a i =
      ∑ j : Fin k, a j * (X ^ (j : ℕ) * f).coeff i := rfl

theorem speedBlockLinear_eq_coeffVector
    {F : Type*} [Field F] (D k : ℕ) (f : F[X])
    (a : CoeffSpace F k) :
    speedBlockLinear D k f a =
      coeffVector (D + k) (coefficientPolynomialLinear k a * f) := by
  classical
  funext i
  rw [speedBlockLinear_apply]
  change (∑ j : Fin k, a j * (X ^ (j : ℕ) * f).coeff (i : ℕ)) =
    (Polynomial.lcoeff F (i : ℕ))
      ((∑ j : Fin k, C (a j) * X ^ (j : ℕ)) * f)
  rw [Finset.sum_mul]
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_assoc, Polynomial.coeff_C_mul]

/-- A nonzero speed of degree at most `D` gives an injective `k`-dimensional
speed block. -/
theorem speedBlockLinear_injective
    {F : Type*} [Field F] {D k : ℕ} {f : F[X]}
    (hf : f ≠ 0) (hdegree : f.natDegree ≤ D) :
    Function.Injective (speedBlockLinear D k f) := by
  intro a b hab
  rw [← sub_eq_zero]
  apply coefficientPolynomialLinear_injective k
  have hblock : speedBlockLinear D k f (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  rw [speedBlockLinear_eq_coeffVector] at hblock
  let p := coefficientPolynomialLinear k (a - b) * f
  have hpDegree : p ∈ Polynomial.degreeLT F (D + k) := by
    by_cases ha : coefficientPolynomialLinear k (a - b) = 0
    · simp [p, ha]
    · rw [Polynomial.mem_degreeLT,
        Polynomial.degree_eq_natDegree (mul_ne_zero ha hf),
        Polynomial.natDegree_mul ha hf]
      have haDegree : (coefficientPolynomialLinear k (a - b)).natDegree < k := by
        have hlt := Polynomial.mem_degreeLT.mp
          (coefficientPolynomialLinear_mem_degreeLT k (a - b))
        rw [Polynomial.degree_eq_natDegree ha] at hlt
        exact_mod_cast hlt
      exact_mod_cast (by omega)
  have hpZero : p = 0 := by
    have hpSubtype : (⟨p, hpDegree⟩ : Polynomial.degreeLT F (D + k)) = 0 := by
      apply (Polynomial.degreeLTEquiv F (D + k)).injective
      exact hblock
    exact congrArg Subtype.val hpSubtype
  have haZero : coefficientPolynomialLinear k (a - b) = 0 :=
    (mul_eq_zero.mp hpZero).resolve_right hf
  simpa using haZero

/-- The coefficient pairing identifies a finite coefficient space with its
linear dual. -/
def coefficientPairingDualLinear
    {F : Type*} [Field F] (n : ℕ) :
    CoeffSpace F n →ₗ[F] Module.Dual F (CoeffSpace F n) where
  toFun x :=
    { toFun := fun y ↦ coeffPairing x y
      map_add' := by
        intro y z
        unfold coeffPairing
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c y
        unfold coeffPairing
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring }
  map_add' x z := by
    apply LinearMap.ext
    intro y
    change coeffPairing (x + z) y = coeffPairing x y + coeffPairing z y
    unfold coeffPairing
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change coeffPairing (c • x) y = c • coeffPairing x y
    unfold coeffPairing
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem coeffPairing_single_right
    {F : Type*} [Field F] {n : ℕ}
    (x : CoeffSpace F n) (i : Fin n) :
    coeffPairing x (Pi.single i 1) = x i := by
  classical
  unfold coeffPairing
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

theorem coeffSpace_eq_sum_smul_single
    {F : Type*} [Field F] {n : ℕ} (y : CoeffSpace F n) :
    y = ∑ i : Fin n, y i • Pi.single i (1 : F) := by
  classical
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    simp [hij]
  · simp

theorem coefficientPairingDualLinear_bijective
    {F : Type*} [Field F] (n : ℕ) :
    Function.Bijective (coefficientPairingDualLinear (F := F) n) := by
  classical
  constructor
  · intro x y hxy
    funext i
    have hi := LinearMap.congr_fun hxy (Pi.single i (1 : F))
    simpa [coefficientPairingDualLinear, coeffPairing_single_right] using hi
  · intro phi
    let x : CoeffSpace F n := fun i ↦ phi (Pi.single i 1)
    refine ⟨x, ?_⟩
    apply LinearMap.ext
    intro y
    rw [coeffSpace_eq_sum_smul_single y]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i hi
    change y i • coeffPairing x (Pi.single i 1) =
      y i • phi (Pi.single i 1)
    rw [coeffPairing_single_right]

/-- Explicit self-duality of the standard coefficient pairing. -/
def coefficientPairingDualEquiv
    {F : Type*} [Field F] (n : ℕ) :
    CoeffSpace F n ≃ₗ[F] Module.Dual F (CoeffSpace F n) :=
  LinearEquiv.ofBijective (coefficientPairingDualLinear n)
    (coefficientPairingDualLinear_bijective n)

/-- Under coefficient self-duality, `kernelEquationMap` is exactly the dual
map of `speedBlockLinear`. -/
theorem kernelEquationMap_dual_identity
    {F : Type*} [Field F] (D k : ℕ) (f : F[X])
    (x : CoeffSpace F (D + k)) :
    coefficientPairingDualEquiv k (kernelEquationMap D k f x) =
      (speedBlockLinear D k f).dualMap
        (coefficientPairingDualEquiv (D + k) x) := by
  classical
  apply LinearMap.ext
  intro a
  change
    ∑ j : Fin k,
        (∑ i : Fin (D + k),
          x i * (X ^ (j : ℕ) * f).coeff (i : ℕ)) * a j =
      ∑ i : Fin (D + k), x i *
        (∑ j : Fin k, a j * (X ^ (j : ℕ) * f).coeff (i : ℕ))
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The `k` kernel equations are independent for every nonzero speed in the
degree window, hence the equation map is onto. -/
theorem kernelEquationMap_surjective
    {F : Type*} [Field F] {D k : ℕ} {f : F[X]}
    (hf : f ≠ 0) (hdegree : f.natDegree ≤ D) :
    Function.Surjective (kernelEquationMap D k f) := by
  let B := speedBlockLinear D k f
  have hB : Function.Injective B := speedBlockLinear_injective hf hdegree
  have hdual : Function.Surjective B.dualMap :=
    LinearMap.dualMap_surjective_of_injective hB
  intro y
  obtain ⟨phi, hphi⟩ := hdual (coefficientPairingDualEquiv k y)
  obtain ⟨x, hx⟩ :=
    (coefficientPairingDualEquiv (F := F) (D + k)).surjective phi
  refine ⟨x, ?_⟩
  apply (coefficientPairingDualEquiv (F := F) k).injective
  rw [kernelEquationMap_dual_identity, hx, hphi]

theorem finrank_coeffSpace
    {F : Type*} [Field F] (n : ℕ) :
    Module.finrank F (CoeffSpace F n) = n := by
  rw [Module.finrank_pi_fintype]
  simp

/-- Rank-nullity gives the expected kernel dimension `D`. -/
theorem finrank_kernelEquationMap_ker
    {F : Type*} [Field F] {D k : ℕ} {f : F[X]}
    (hf : f ≠ 0) (hdegree : f.natDegree ≤ D) :
    Module.finrank F (LinearMap.ker (kernelEquationMap D k f)) = D := by
  have hrange : LinearMap.range (kernelEquationMap D k f) = ⊤ :=
    LinearMap.range_eq_top.mpr (kernelEquationMap_surjective hf hdegree)
  have hrankNullity := (kernelEquationMap D k f).finrank_range_add_finrank_ker
  rw [hrange, finrank_top, finrank_coeffSpace,
    finrank_coeffSpace] at hrankNullity
  omega

/-- Canonical finite structure on a partial-circulant kernel subtype. -/
noncomputable instance inKernelFintype
    {F : Type*} [Field F] [Fintype F] (D k : ℕ) (f : F[X]) :
    Fintype {x : CoeffSpace F (D + k) // InKernel D k f x} :=
  Fintype.ofFinite _

/-- Each partial-circulant kernel has exactly `q^D` points. -/
theorem inKernel_card
    {F : Type*} [Field F] [Fintype F] {D k : ℕ} {f : F[X]}
    (hf : f ≠ 0) (hdegree : f.natDegree ≤ D) :
    Nat.card {x : CoeffSpace F (D + k) // InKernel D k f x} =
      Fintype.card F ^ D := by
  classical
  let e : {x : CoeffSpace F (D + k) // InKernel D k f x} ≃
      LinearMap.ker (kernelEquationMap D k f) :=
    Equiv.subtypeEquivRight fun x ↦ inKernel_iff_mem_ker x
  calc
    Nat.card {x : CoeffSpace F (D + k) // InKernel D k f x} =
        Nat.card (LinearMap.ker (kernelEquationMap D k f)) :=
      Nat.card_congr e
    _ = Nat.card F ^
        Module.finrank F (LinearMap.ker (kernelEquationMap D k f)) :=
      Module.natCard_eq_pow_finrank
    _ = Fintype.card F ^
        Module.finrank F (LinearMap.ker (kernelEquationMap D k f)) := by
      rw [Nat.card_eq_fintype_card]
    _ = Fintype.card F ^ D := by
      rw [finrank_kernelEquationMap_ker hf hdegree]

/-- `Fintype.card` form of the kernel-cardinality identity. -/
theorem inKernel_fintype_card
    {F : Type*} [Field F] [Fintype F] {D k : ℕ} {f : F[X]}
    (hf : f ≠ 0) (hdegree : f.natDegree ≤ D) :
    Fintype.card {x : CoeffSpace F (D + k) // InKernel D k f x} =
      Fintype.card F ^ D := by
  rw [← Nat.card_eq_fintype_card]
  exact inKernel_card hf hdegree

/-- The kernel as a finset of ambient coefficient vectors. -/
noncomputable def inKernelFinset
    {F : Type*} [Field F] [Fintype F] (D k : ℕ) (f : F[X]) :
    Finset (CoeffSpace F (D + k)) := by
  classical
  exact Finset.univ.filter fun x ↦ InKernel D k f x

/-- Finset form of `inKernel_card`, convenient for finite incidence ledgers. -/
theorem inKernelFinset_card
    {F : Type*} [Field F] [Fintype F] {D k : ℕ} {f : F[X]}
    (hf : f ≠ 0) (hdegree : f.natDegree ≤ D) :
    (inKernelFinset D k f).card = Fintype.card F ^ D := by
  classical
  calc
    (inKernelFinset D k f).card =
        Fintype.card {x : CoeffSpace F (D + k) // InKernel D k f x} := by
      simpa [inKernelFinset] using
        (Fintype.card_subtype (fun x : CoeffSpace F (D + k) ↦
          InKernel D k f x)).symm
    _ = Nat.card {x : CoeffSpace F (D + k) // InKernel D k f x} := by
      rw [Nat.card_eq_fintype_card]
    _ = Fintype.card F ^ D := inKernel_card hf hdegree

/-- Cardinality of the ambient coefficient space. -/
theorem coeffSpace_card
    {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    Fintype.card (CoeffSpace F n) = Fintype.card F ^ n := by
  calc
    Fintype.card (CoeffSpace F n) =
        Fintype.card F ^ Module.finrank F (CoeffSpace F n) :=
      Module.card_eq_pow_finrank (K := F) (V := CoeffSpace F n)
    _ = Fintype.card F ^ n := by rw [finrank_coeffSpace]

/-- Number of covering kernels containing `x`. -/
noncomputable def coveringMultiplicity
    {F : Type*} [Field F] (D k : ℕ) (family : Finset F[X])
    (x : CoeffSpace F (D + k)) : ℕ := by
  classical
  exact (family.filter fun f ↦ InKernel D k f x).card

theorem coveringMultiplicity_le_card
    {F : Type*} [Field F] {D k : ℕ} (family : Finset F[X])
    (x : CoeffSpace F (D + k)) :
    coveringMultiplicity D k family x ≤ family.card := by
  classical
  exact Finset.card_filter_le _ _

/-- A covering family has multiplicity at least one at every point. -/
theorem one_le_coveringMultiplicity
    {F : Type*} [Field F] {D k : ℕ} {family : Finset F[X]}
    (hcover : IsCoveringFamily D k family)
    (x : CoeffSpace F (D + k)) :
    1 ≤ coveringMultiplicity D k family x := by
  classical
  obtain ⟨f, hf, hfx⟩ := hcover.2 x
  exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hfx⟩⟩

theorem inKernel_zero
    {F : Type*} [Field F] {D k : ℕ} (f : F[X]) :
    InKernel D k f (0 : CoeffSpace F (D + k)) := by
  intro j
  simp [coeffPairing]

/-- All kernels contain zero, so the multiplicity at zero is the family
cardinality. -/
theorem coveringMultiplicity_zero
    {F : Type*} [Field F] {D k : ℕ} (family : Finset F[X]) :
    coveringMultiplicity D k family 0 = family.card := by
  classical
  unfold coveringMultiplicity
  apply congrArg Finset.card
  ext f
  simp [inKernel_zero]

private theorem card_filter_eq_sum_indicator
    {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem sum_indicator_eq_natCard
    {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ a : α, if p a then 1 else 0) = Nat.card {a // p a} := by
  classical
  letI : Fintype {a // p a} := Fintype.ofFinite {a // p a}
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  exact card_filter_eq_sum_indicator Finset.univ p

/-- Double counting incidences `(x,f)` gives the exact total multiplicity. -/
theorem sum_coveringMultiplicity
    {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {family : Finset F[X]} (hdegree : FamilyInDegree D family) :
    ∑ x : CoeffSpace F (D + k), coveringMultiplicity D k family x =
      family.card * Fintype.card F ^ D := by
  classical
  simp_rw [coveringMultiplicity, card_filter_eq_sum_indicator]
  rw [Finset.sum_comm]
  calc
    ∑ f ∈ family, (∑ x : CoeffSpace F (D + k),
        (if InKernel D k f x then (1 : ℕ) else 0)) =
        ∑ f ∈ family,
          Nat.card {x : CoeffSpace F (D + k) // InKernel D k f x} := by
      apply Finset.sum_congr rfl
      intro f hf
      exact sum_indicator_eq_natCard _
    _ = ∑ _f ∈ family, Fintype.card F ^ D := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [inKernel_card (hdegree f hf).1 (hdegree f hf).2]
    _ = family.card * Fintype.card F ^ D := by simp

/-- The exact real uniform mean is `N q^{-k}`. -/
theorem coveringMultiplicity_mean
    {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {family : Finset F[X]} (hdegree : FamilyInDegree D family) :
    ((Fintype.card F : ℝ) ^ (D + k))⁻¹ *
        ∑ x : CoeffSpace F (D + k),
          (coveringMultiplicity D k family x : ℝ) =
      (family.card : ℝ) * ((Fintype.card F : ℝ) ^ k)⁻¹ := by
  have hsumNat := sum_coveringMultiplicity (k := k) hdegree
  have hsumReal :
      (∑ x : CoeffSpace F (D + k),
          (coveringMultiplicity D k family x : ℝ)) =
        (family.card : ℝ) * (Fintype.card F : ℝ) ^ D := by
    exact_mod_cast hsumNat
  rw [hsumReal, pow_add]
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The union bound, now as a consequence rather than an input. -/
theorem power_le_family_card_of_cover
    {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {family : Finset F[X]} (hcover : IsCoveringFamily D k family) :
    Fintype.card F ^ k ≤ family.card := by
  have hlower :
      Fintype.card (CoeffSpace F (D + k)) ≤
        ∑ x : CoeffSpace F (D + k),
          coveringMultiplicity D k family x := by
    simpa using Finset.sum_le_sum
      (fun x (_hx : x ∈ (Finset.univ : Finset (CoeffSpace F (D + k)))) ↦
        one_le_coveringMultiplicity hcover x)
  rw [coeffSpace_card, sum_coveringMultiplicity hcover.1, pow_add] at hlower
  have hqD : 0 < Fintype.card F ^ D := pow_pos Fintype.card_pos D
  rw [mul_comm family.card (Fintype.card F ^ D)] at hlower
  exact Nat.le_of_mul_le_mul_left hlower hqD

/-- The common zero creates a genuine overlap, making the union bound strict
when `k ≥ 1`. -/
theorem power_lt_family_card_of_cover
    {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {family : Finset F[X]} (hk : 1 ≤ k)
    (hcover : IsCoveringFamily D k family) :
    Fintype.card F ^ k < family.card := by
  have hle := power_le_family_card_of_cover hcover
  have hqOne : 1 < Fintype.card F := Fintype.one_lt_card
  have hpowerOne : 1 < Fintype.card F ^ k :=
    Nat.one_lt_pow (by omega) hqOne
  have hzero : 1 < coveringMultiplicity D k family 0 := by
    rw [coveringMultiplicity_zero]
    exact hpowerOne.trans_le hle
  have hsumStrict :
      Fintype.card (CoeffSpace F (D + k)) <
        ∑ x : CoeffSpace F (D + k),
          coveringMultiplicity D k family x := by
    have := Finset.sum_lt_sum
      (s := (Finset.univ : Finset (CoeffSpace F (D + k))))
      (f := fun _ ↦ 1) (g := coveringMultiplicity D k family)
      (fun x _ ↦ one_le_coveringMultiplicity hcover x)
      ⟨0, Finset.mem_univ _, hzero⟩
    simpa using this
  rw [coeffSpace_card, sum_coveringMultiplicity hcover.1, pow_add] at hsumStrict
  by_contra hnot
  have heq : family.card = Fintype.card F ^ k :=
    Nat.le_antisymm (Nat.le_of_not_gt hnot) hle
  rw [heq] at hsumStrict
  rw [Nat.mul_comm (Fintype.card F ^ k) (Fintype.card F ^ D)] at hsumStrict
  exact (Nat.lt_irrefl _ hsumStrict).elim

/-- In the notation `N = q^k + S`, every cover has `S > 0`. -/
theorem excess_pos_of_cover
    {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {family : Finset F[X]} (hk : 1 ≤ k)
    (hcover : IsCoveringFamily D k family) :
    0 < excess (Fintype.card F) k family := by
  unfold excess
  exact Nat.sub_pos_of_lt (power_lt_family_card_of_cover hk hcover)

end

end Rank
end FunctionFieldLRC
