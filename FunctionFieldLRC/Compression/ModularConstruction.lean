import FunctionFieldLRC.Compression.ModularTransform
import FunctionFieldLRC.Compression.Normalize

/-!
# Constructing one modular compression step

This file proves the internal quotient-ring part of Proposition 5.2 directly
in the coefficient-space covering model.  Its only finite-field input is the
standard existence of a monic irreducible polynomial of a prescribed positive
degree.  The common multiplier is obtained from the dimension argument in
`LinearIntersection`; multiplication modulo the irreducible is injective;
projective normalization preserves cardinality and rank; and the explicit
transpose in `ModularTransform` transfers the covering kernels.
-/

namespace FunctionFieldLRC
namespace Compression

open Polynomial
open scoped BigOperators Classical

noncomputable section

/-- For fixed `b`, retain the block of `h` high coefficients of
`lambda * b mod P`, as a linear function of `lambda`. -/
def modularConstraintMap
    {F : Type*} [Field F] (M h : ℕ) (P b : F[X]) :
    DegreeBlock F M →ₗ[F] (Fin h → F) :=
  (highCoefficientMap F (M - h) h).comp
    ((Polynomial.modByMonicHom P).comp
      ((multiplyPolynomialLinear b).comp
        (Polynomial.degreeLT F M).subtype))

@[simp] theorem modularConstraintMap_apply
    {F : Type*} [Field F] (M h : ℕ) (P b : F[X])
    (lambda : DegreeBlock F M) :
    modularConstraintMap M h P b lambda =
      highCoefficientMap F (M - h) h
        ((b * (lambda : F[X])) %ₘ P) := rfl

/-- Multiplication by `lambda` followed by reduction modulo `P`, as a linear
map on polynomials. -/
def modularImageLinear
    {F : Type*} [Field F] (P lambda : F[X]) : F[X] →ₗ[F] F[X] :=
  (Polynomial.modByMonicHom P).comp (multiplyPolynomialLinear lambda)

@[simp] theorem modularImageLinear_apply
    {F : Type*} [Field F] (P lambda p : F[X]) :
    modularImageLinear P lambda p = (lambda * p) %ₘ P := rfl

/-- A degree-bounded family spans only polynomials in the same degree block. -/
theorem span_family_le_degreeLT
    {F : Type*} [Field F] {M : ℕ} {family : Finset F[X]}
    (hdegree : ∀ f ∈ family, f ≠ 0 ∧ f.natDegree < M) :
    Submodule.span F (family : Set F[X]) ≤ Polynomial.degreeLT F M := by
  rw [Submodule.span_le]
  intro f hf
  change f ∈ Polynomial.degreeLT F M
  rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (hdegree f hf).1]
  exact_mod_cast (hdegree f hf).2

/-- The modular image is injective on any subspace contained in the canonical
degree-`<M` representatives. -/
theorem modularImageLinear_injective_on_submodule
    {F : Type*} [Field F] {M : ℕ} {P : F[X]}
    (hP : P.Monic) (hirr : Irreducible P) (hdegree : P.natDegree = M)
    {lambda : DegreeBlock F M} (hlambda : lambda ≠ 0)
    (W : Submodule F F[X]) (hW : W ≤ Polynomial.degreeLT F M) :
    Function.Injective ((modularImageLinear P (lambda : F[X])).domRestrict W) := by
  intro a b hab
  let aM : DegreeBlock F M := ⟨(a : F[X]), hW a.property⟩
  let bM : DegreeBlock F M := ⟨(b : F[X]), hW b.property⟩
  have habM :
      (((lambda : F[X]) * (aM : F[X])) %ₘ P) =
        (((lambda : F[X]) * (bM : F[X])) %ₘ P) := by
    simpa [aM, bM] using hab
  have habSubtype : aM = bM :=
    modByMonic_mul_injective_on_degreeBlock hP hirr hdegree hlambda habM
  have habVal : (a : F[X]) = (b : F[X]) :=
    congrArg (fun z : DegreeBlock F M ↦ (z : F[X])) habSubtype
  exact Subtype.ext habVal

/-- Applying an injective linear map to the generators preserves the
dimension of their span. -/
theorem familyRank_image_eq_of_injective_on_span
    {F : Type*} [Field F] (family : Finset F[X])
    (T : F[X] →ₗ[F] F[X])
    (hinjective : Function.Injective
      (T.domRestrict (Submodule.span F (family : Set F[X])))) :
    familyRank (family.image T) = familyRank family := by
  unfold familyRank
  have hset :
      ((family.image T : Finset F[X]) : Set F[X]) =
        T '' (family : Set F[X]) := by
    ext p
    simp
  rw [hset, ← Submodule.map_span, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj hinjective

/-- Recover a nonzero polynomial from its monic associate. -/
theorem leadingCoeff_smul_monicAssociate
    {F : Type*} [Field F] {p : F[X]} (hp : p ≠ 0) :
    p.leadingCoeff • monicAssociate p = p := by
  rw [smul_eq_C_mul]
  unfold monicAssociate
  rw [show C p.leadingCoeff * (p * C p.leadingCoeff⁻¹) =
      p * (C p.leadingCoeff * C p.leadingCoeff⁻¹) by ring]
  rw [← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hp), C_1, mul_one]

/-- Equality after monic normalization means equality up to a nonzero scalar
before normalization. -/
theorem exists_smul_eq_of_monicAssociate_eq
    {F : Type*} [Field F] {p q : F[X]}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (heq : monicAssociate p = monicAssociate q) :
    ∃ c : F, c ≠ 0 ∧ p = c • q := by
  let c : F := p.leadingCoeff * q.leadingCoeff⁻¹
  refine ⟨c, mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
      (inv_ne_zero (leadingCoeff_ne_zero.mpr hq)), ?_⟩
  calc
    p = p.leadingCoeff • monicAssociate p :=
      (leadingCoeff_smul_monicAssociate hp).symm
    _ = p.leadingCoeff • monicAssociate q := by rw [heq]
    _ = p.leadingCoeff • (q.leadingCoeff⁻¹ • q) := by
      congr 1
      rw [smul_eq_C_mul]
      unfold monicAssociate
      ring
    _ = c • q := by simp [c, mul_smul]

/-- The modular image of a nonzero canonical representative is nonzero. -/
theorem modularImage_ne_zero
    {F : Type*} [Field F] {M : ℕ} {P : F[X]}
    (hP : P.Monic) (hirr : Irreducible P) (hdegree : P.natDegree = M)
    {lambda f : DegreeBlock F M} (hlambda : lambda ≠ 0) (hf : f ≠ 0) :
    ((lambda : F[X]) * (f : F[X])) %ₘ P ≠ 0 := by
  intro hzero
  have himage :
      ((fun w : DegreeBlock F M ↦
        ((lambda : F[X]) * (w : F[X])) %ₘ P) f) =
      ((fun w : DegreeBlock F M ↦
        ((lambda : F[X]) * (w : F[X])) %ₘ P) 0) := by
    simpa using hzero
  exact hf (modByMonic_mul_injective_on_degreeBlock
    hP hirr hdegree hlambda himage)

/-- Pairing is linear in the second coefficient vector. -/
theorem coeffPairing_smul_right
    {F : Type*} [Field F] {n : ℕ}
    (x y : CoeffSpace F n) (c : F) :
    coeffPairing x (c • y) = c * coeffPairing x y := by
  classical
  unfold coeffPairing
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The complete one-step construction.  No Laurent-series approximation is
needed after passing to the equivalent coefficient-kernel covering model: the
transpose of modular multiplication gives the required pullback directly. -/
theorem modularOneStepCompression_of_irreducibleModulus
    {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hmodulus : IrreducibleModulusExistenceStatement F) :
    ModularOneStepCompressionStatement F k := by
  intro D family hmonic hcover hrank hactive
  let d := familyRank family
  let h := compressionHeight D d
  let M := D + 1
  let L := M - h
  let W : Submodule F F[X] := Submodule.span F (family : Set F[X])
  have hd : 0 < d := by simpa [d] using hrank
  have hhD : h ≤ D := by
    dsimp [h, compressionHeight]
    exact Nat.div_le_self D d
  have hhM : h ≤ M := by omega
  have hLh : L + h = M := by simp [L]; omega
  have hL : L = nextDegree D d + 1 := by
    simp [L, M, nextDegree]
    omega
  obtain ⟨P, hP, hPirr, hPdegree⟩ := hmodulus M (by simp [M])
  let basis : Module.Basis (Fin d) F W := Module.finBasis F W
  let constraints : Fin d → DegreeBlock F M →ₗ[F] (Fin h → F) :=
    fun i ↦ modularConstraintMap M h P (basis i : F[X])
  have hdomain : Module.finrank F (DegreeBlock F M) = D + 1 := by
    calc
      Module.finrank F (DegreeBlock F M) = M := by
        simpa using Module.finrank_eq_card_basis
          (Polynomial.degreeLT.basis F M)
      _ = D + 1 := by rfl
  have hcodomain : Module.finrank F (Fin h → F) ≤ h := by
    rw [Module.finrank_pi_fintype]
    simp
  obtain ⟨lambda, hlambda, hconstraints⟩ :=
    oneStep_common_multiplier (D := D) (d := d)
      constraints hdomain (by simpa [h] using hcodomain)
  let highOnW : W →ₗ[F] (Fin h → F) :=
    (highCoefficientMap F (M - h) h).comp
      ((Polynomial.modByMonicHom P).comp
        ((multiplyPolynomialLinear (lambda : F[X])).comp W.subtype))
  have hhigh_basis : ∀ i : Fin d, highOnW (basis i) = 0 := by
    intro i
    have hi := hconstraints i
    simpa [highOnW, constraints, modularConstraintMap_apply, mul_comm,
      multiplyPolynomialLinear] using hi
  have hhigh_map : highOnW = 0 := by
    exact basis.ext fun i ↦ by simpa using hhigh_basis i
  have hhigh_W : ∀ w : W,
      highCoefficientMap F (M - h) h
        (((lambda : F[X]) * (w : F[X])) %ₘ P) = 0 := by
    intro w
    have hw := LinearMap.congr_fun hhigh_map w
    simpa [highOnW, multiplyPolynomialLinear] using hw
  have hfamilyDegree : ∀ f ∈ family, f ≠ 0 ∧ f.natDegree < M := by
    intro f hf
    refine ⟨(hcover.1 f hf).1, ?_⟩
    change f.natDegree < D + 1
    exact Nat.lt_succ_of_le (hcover.1 f hf).2
  have hWdegree : W ≤ Polynomial.degreeLT F M := by
    simpa [W] using span_family_le_degreeLT hfamilyDegree
  let imageMap : F[X] →ₗ[F] F[X] := modularImageLinear P (lambda : F[X])
  have himageInjective : Function.Injective (imageMap.domRestrict W) := by
    apply modularImageLinear_injective_on_submodule hP hPirr
      (by simpa [M] using hPdegree) hlambda W hWdegree
  let raw : F[X] → F[X] := fun f ↦ imageMap f
  have hraw_low : ∀ f ∈ family, raw f ∈ Polynomial.degreeLT F L := by
    intro f hf
    let fw : W := ⟨f, Submodule.subset_span hf⟩
    have hhigh := hhigh_W fw
    apply modByMonic_mem_lowDegree_of_highCoefficients_eq_zero
      (L := L) (h := h) hP (hPdegree.trans hLh.symm)
    simpa [L, raw, imageMap, modularImageLinear_apply,
      multiplyPolynomialLinear, fw] using hhigh
  have hraw_ne : ∀ f ∈ family, raw f ≠ 0 := by
    intro f hf hzero
    let fw : W := ⟨f, Submodule.subset_span hf⟩
    have heq : imageMap.domRestrict W fw = imageMap.domRestrict W 0 := by
      simpa [raw] using hzero
    have hfwzero := himageInjective heq
    exact (hfamilyDegree f hf).1
      (congrArg (fun w : W ↦ (w : F[X])) hfwzero)
  let rawFamily : Finset F[X] := family.image raw
  let compressed : Finset F[X] := normalizeFamily rawFamily
  have hprojectiveInjective : Set.InjOn
      (fun f : F[X] ↦ monicAssociate (raw f)) (family : Set F[X]) := by
    intro f hf g hg heq
    obtain ⟨c, hc, hrawScale⟩ :=
      exists_smul_eq_of_monicAssociate_eq
        (hraw_ne f hf) (hraw_ne g hg) heq
    let fw : W := ⟨f, Submodule.subset_span hf⟩
    let gw : W := ⟨g, Submodule.subset_span hg⟩
    have hfg : fw = gw := by
      apply monic_preimages_eq_of_image_eq_smul
        (imageMap.domRestrict W) himageInjective
        (hmonic f hf) (hmonic g hg)
      simpa [raw, fw, gw] using hrawScale
    exact congrArg (fun w : W ↦ (w : F[X])) hfg
  let toCompressed : {f : F[X] // f ∈ family} →
      {g : F[X] // g ∈ compressed} := fun f ↦
    ⟨monicAssociate (raw (f : F[X])), by
      dsimp [compressed, rawFamily, normalizeFamily]
      exact Finset.mem_image.mpr
        ⟨raw (f : F[X]), Finset.mem_image.mpr ⟨f, f.property, rfl⟩, rfl⟩⟩
  have htoCompressedInjective : Function.Injective toCompressed := by
    intro f g hfg
    apply Subtype.ext
    apply hprojectiveInjective f.property g.property
    exact congrArg (fun z : {p : F[X] // p ∈ compressed} ↦ (z : F[X])) hfg
  have htoCompressedSurjective : Function.Surjective toCompressed := by
    intro g
    have hg : (g : F[X]) ∈ normalizeFamily rawFamily := by
      exact g.property
    change (g : F[X]) ∈ rawFamily.image monicAssociate at hg
    rcases Finset.mem_image.mp hg with ⟨r, hr, hrg⟩
    rcases Finset.mem_image.mp (by simpa [rawFamily] using hr) with ⟨f, hf, hfr⟩
    refine ⟨⟨f, hf⟩, ?_⟩
    apply Subtype.ext
    simpa [toCompressed, hfr] using hrg
  let correspondence :
      {f : F[X] // f ∈ family} ≃ {g : F[X] // g ∈ compressed} :=
    Equiv.ofBijective toCompressed
      ⟨htoCompressedInjective, htoCompressedSurjective⟩
  let scale : {f : F[X] // f ∈ family} → F := fun f ↦
    (raw (f : F[X])).leadingCoeff⁻¹
  have hscale : ∀ f, scale f ≠ 0 := by
    intro f
    exact inv_ne_zero (leadingCoeff_ne_zero.mpr (hraw_ne f f.property))
  have hrelation : ∀ f,
      P ∣ (correspondence f : F[X]) -
        C (scale f) * (lambda : F[X]) * (f : F[X]) := by
    intro f
    have hdvd := Polynomial.dvd_modByMonic_sub
      ((lambda : F[X]) * (f : F[X])) P
    have hcorr : (correspondence f : F[X]) =
        monicAssociate (raw (f : F[X])) := rfl
    rw [hcorr]
    change P ∣ monicAssociate (raw (f : F[X])) -
      C (raw (f : F[X])).leadingCoeff⁻¹ *
        (lambda : F[X]) * (f : F[X])
    convert dvd_mul_of_dvd_right hdvd
      (C (raw (f : F[X])).leadingCoeff⁻¹) using 1 <;>
      simp [raw, imageMap, modularImageLinear_apply, monicAssociate] <;> ring
  have hcompressedMonic : IsMonicFamily compressed := by
    intro g hg
    rcases Finset.mem_image.mp (by
      simpa [compressed, normalizeFamily] using hg) with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp (by simpa [rawFamily] using hr) with ⟨f, hf, rfl⟩
    exact monicAssociate_monic (hraw_ne f hf)
  have hcompressedDegree :
      FamilyInDegree (nextDegree D d) compressed := by
    intro g hg
    rcases Finset.mem_image.mp (by
      simpa [compressed, normalizeFamily] using hg) with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp (by simpa [rawFamily] using hr) with ⟨f, hf, rfl⟩
    have hraw0 := hraw_ne f hf
    constructor
    · exact monicAssociate_ne_zero hraw0
    · rw [natDegree_monicAssociate hraw0]
      have hlt : (raw f).natDegree < L := by
        have hdegree := Polynomial.mem_degreeLT.mp (hraw_low f hf)
        rw [Polynomial.degree_eq_natDegree hraw0] at hdegree
        exact_mod_cast hdegree
      omega
  have hrawRank : familyRank rawFamily = familyRank family := by
    simpa only [rawFamily, raw] using
      familyRank_image_eq_of_injective_on_span family imageMap
        (by simpa [W] using himageInjective)
  have hrawFamilyNe : ∀ r ∈ rawFamily, r ≠ 0 := by
    intro r hr
    rcases Finset.mem_image.mp (by simpa [rawFamily] using hr) with ⟨f, hf, rfl⟩
    exact hraw_ne f hf
  have hcompressedRank : familyRank compressed = familyRank family := by
    calc
      familyRank compressed = familyRank rawFamily := by
        simpa [compressed] using familyRank_normalizeFamily hrawFamilyNe
      _ = familyRank family := hrawRank
  have hnotDvd : ¬ P ∣ (lambda : F[X]) := by
    intro hdvd
    have hdegreeLambda :
        Polynomial.degree (lambda : F[X]) < Polynomial.degree P := by
      calc
        Polynomial.degree (lambda : F[X]) < (M : WithBot ℕ) :=
          Polynomial.mem_degreeLT.mp lambda.property
        _ = Polynomial.degree P := by
          rw [Polynomial.degree_eq_natDegree hP.ne_zero, hPdegree]
    have hz : (lambda : F[X]) = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdegreeLambda
    exact hlambda (Subtype.ext hz)
  refine ⟨⟨P, (lambda : F[X]), compressed, hP, hPirr, hPdegree,
    hnotDvd, correspondence, scale, hscale, hrelation,
    hcompressedMonic, ?_, ?_,
    modularCoefficientPullback (D + k) (nextDegree D d + k)
      P (lambda : F[X]), ?_⟩⟩
  · simpa [d] using hcompressedRank
  · simpa [d] using hcompressedDegree
  · intro x f hkernel j
    let oldBlock : F[X] := X ^ (j : ℕ) * (f : F[X])
    let newBlock : F[X] := X ^ (j : ℕ) * (correspondence f : F[X])
    have holdDegree : oldBlock ∈ Polynomial.degreeLT F (D + k) := by
      rw [Polynomial.mem_degreeLT]
      have hf0 : (f : F[X]) ≠ 0 := (hfamilyDegree f f.property).1
      have hpow0 : (X : F[X]) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ X_ne_zero
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hpow0 hf0),
        Polynomial.natDegree_mul hpow0 hf0, Polynomial.natDegree_X_pow]
      exact_mod_cast (by
        have hj : (j : ℕ) < k := j.is_lt
        have hfD : (f : F[X]).natDegree ≤ D := (hcover.1 f f.property).2
        omega)
    have hnewDegree : newBlock.degree < P.degree := by
      have hgMonic : (correspondence f : F[X]).Monic :=
        hcompressedMonic _ (correspondence f).property
      have hpow0 : (X : F[X]) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ X_ne_zero
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hpow0 hgMonic.ne_zero),
        Polynomial.natDegree_mul hpow0 hgMonic.ne_zero, Polynomial.natDegree_X_pow,
        Polynomial.degree_eq_natDegree hP.ne_zero, hPdegree]
      exact_mod_cast (by
        have hj : (j : ℕ) < k := j.is_lt
        have hactive' : k - 1 ≤ h := by simpa [h, d] using hactive
        have hgD : (correspondence f : F[X]).natDegree ≤ nextDegree D d :=
          hcompressedDegree _ (correspondence f).property |>.2
        simp only [nextDegree] at hgD
        omega)
    have hshiftRelation :
        P ∣ newBlock - C (scale f) * (lambda : F[X]) * oldBlock := by
      have hdvd := dvd_mul_of_dvd_right (hrelation f) (X ^ (j : ℕ))
      convert hdvd using 1 <;> simp [oldBlock, newBlock] <;> ring
    exact pairing_transfer_of_modular_relation hP holdDegree hnewDegree
      hshiftRelation x (hkernel j)

end

end Compression
end FunctionFieldLRC
