import FunctionFieldLRC.Compression.LinearIntersection

/-!
# One step of `T`-compatible compression

The passage through `F_q[T] / (P)` belongs to the paper's internal proof of
Proposition 5.2.  `ModularOneStepCompressionWitness` records its complete
mathematical output; `ModularConstruction` constructs this witness directly
in the equivalent coefficient-kernel model.  In particular,
the interfaces are not attributed to Chow--Rimanić: the new degree,
cardinality, rank, monicity, modular congruence, and covering property all
occur explicitly in the witness.

The dimension budget and the strict decrease which make iteration possible
are elementary arithmetic; they are proved below.
-/

namespace FunctionFieldLRC
namespace Compression

open Polynomial

noncomputable section

/-- Every member of the family is monic. -/
def IsMonicFamily {F : Type*} [Field F]
    (family : Finset F[X]) : Prop :=
  ∀ f ∈ family, f.Monic

/-- The height removed by one compression step. -/
def compressionHeight (D d : ℕ) : ℕ := D / d

/-- The degree bound after one compression step. -/
def nextDegree (D d : ℕ) : ℕ := D - compressionHeight D d

/-- Standard finite-field input: monic irreducibles exist in every positive
degree.  This is separated from the paper's internal compression argument and
can be discharged by a library theorem when one is available. -/
def IrreducibleModulusExistenceStatement
    (F : Type*) [Field F] [Fintype F] : Prop :=
  ∀ M : ℕ, 0 < M →
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ P.natDegree = M

/-- Detailed witness produced by the quotient-ring construction in one active
step.  Besides the compressed family, it records the irreducible modulus, the
multiplier, the projective bijection between old and new speeds, and the
modular congruence used to transfer the cover. -/
structure ModularOneStepCompressionWitness
    (F : Type*) [Field F] [Fintype F]
    (k D : ℕ) (family : Finset F[X]) where
  modulus : F[X]
  multiplier : F[X]
  compressed : Finset F[X]
  modulus_monic : modulus.Monic
  modulus_irreducible : Irreducible modulus
  modulus_degree : modulus.natDegree = D + 1
  multiplier_nonzero_modulus : ¬ modulus ∣ multiplier
  correspondence :
    {f : F[X] // f ∈ family} ≃ {g : F[X] // g ∈ compressed}
  scale : {f : F[X] // f ∈ family} → F
  scale_ne_zero : ∀ f, scale f ≠ 0
  modular_relation : ∀ f,
    modulus ∣
      (correspondence f : F[X]) -
        C (scale f) * multiplier * (f : F[X])
  compressed_monic : IsMonicFamily compressed
  rank_eq : familyRank compressed = familyRank family
  compressed_degree :
    FamilyInDegree (nextDegree D (familyRank family)) compressed
  pullback :
    CoeffSpace F (nextDegree D (familyRank family) + k) →
      CoeffSpace F (D + k)
  kernel_compatibility : ∀ x (f : {p : F[X] // p ∈ family}),
    InKernel D k (f : F[X]) (pullback x) →
      InKernel (nextDegree D (familyRank family)) k
        (correspondence f : F[X]) x

/-- Detailed semantic interface for the quotient-ring construction.  The
generic intersection argument which supplies a nonzero multiplier is proved
below, and `ModularConstruction` proves this whole statement from irreducible
modulus existence. -/
def ModularOneStepCompressionStatement
    (F : Type*) [Field F] [Fintype F] (k : ℕ) : Prop :=
  ∀ (D : ℕ) (family : Finset F[X]),
    IsMonicFamily family →
    IsCoveringFamily D k family →
    0 < familyRank family →
    k - 1 ≤ compressionHeight D (familyRank family) →
    Nonempty (ModularOneStepCompressionWitness F k D family)

/-- Compact semantic interface for one compression step.

For a monic covering family of positive rank `d`, if
`floor (D / d) ≥ k - 1`, the quotient-field construction produces a monic
covering family in degree `D - floor (D / d)`, without changing either its
cardinality or its linear rank. -/
def OneStepCompressionStatement (F : Type*) [Field F] [Fintype F]
    (k : ℕ) : Prop :=
  ∀ (D : ℕ) (family : Finset F[X]),
    IsMonicFamily family →
    IsCoveringFamily D k family →
    0 < familyRank family →
    k - 1 ≤ compressionHeight D (familyRank family) →
    ∃ compressed : Finset F[X],
      IsMonicFamily compressed ∧
      compressed.card = family.card ∧
      familyRank compressed = familyRank family ∧
      IsCoveringFamily (nextDegree D (familyRank family)) k compressed

/-- The detailed modular witness implies the compact one-step API used by the
well-founded iteration. -/
theorem oneStepCompression_of_modular
    {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hmodular : ModularOneStepCompressionStatement F k) :
    OneStepCompressionStatement F k := by
  intro D family hmonic hcover hrank hactive
  obtain ⟨w⟩ := hmodular D family hmonic hcover hrank hactive
  refine ⟨w.compressed, w.compressed_monic, ?_, w.rank_eq,
    ⟨w.compressed_degree, ?_⟩⟩
  · simpa using (Fintype.card_congr w.correspondence).symm
  · intro x
    obtain ⟨f, hf, hkernel⟩ := hcover.2 (w.pullback x)
    let fOld : {p : F[X] // p ∈ family} := ⟨f, hf⟩
    exact ⟨w.correspondence fOld, (w.correspondence fOld).property,
      w.kernel_compatibility x fOld hkernel⟩

/-- With `M = D + 1` and `h = floor (D/d)`, the intersection used to choose
the multiplier has numerical dimension lower bound
`M - d*h ≥ 1`. -/
theorem oneStep_dimension_budget {D d : ℕ} :
    1 ≤ D + 1 - d * compressionHeight D d := by
  have hmul : d * (D / d) ≤ D := Nat.mul_div_le D d
  simp only [compressionHeight]
  omega

/-- Remainders modulo a monic polynomial of degree `M` have degree `< M`. -/
theorem modByMonic_mem_degreeBlock
    {F : Type*} [Field F] {M : ℕ} {P : F[X]}
    (hP : P.Monic) (hdegree : P.natDegree = M) (p : F[X]) :
    p %ₘ P ∈ Polynomial.degreeLT F M := by
  rw [Polynomial.mem_degreeLT]
  have h := Polynomial.degree_modByMonic_lt p hP
  simpa [Polynomial.degree_eq_natDegree hP.ne_zero, hdegree] using h

/-- The block of coefficients with indices `L, ..., L+h-1`. -/
def highCoefficientMap
    (F : Type*) [Field F] (L h : ℕ) : F[X] →ₗ[F] (Fin h → F) where
  toFun p j := p.coeff (L + (j : ℕ))
  map_add' p q := by
    ext j
    simp
  map_smul' c p := by
    ext j
    simp

/-- A polynomial of degree `< L+h` whose next `h` coefficients vanish already
has degree `< L`. -/
theorem mem_degreeBlock_of_highCoefficients_eq_zero
    {F : Type*} [Field F] {L h : ℕ} {p : F[X]}
    (hp : p ∈ Polynomial.degreeLT F (L + h))
    (hhigh : highCoefficientMap F L h p = 0) :
    p ∈ Polynomial.degreeLT F L := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  by_cases hnM : n < L + h
  · let j : Fin h := ⟨n - L, by omega⟩
    have hj := congrFun hhigh j
    change p.coeff (L + (j : ℕ)) = 0 at hj
    simpa [j, Nat.add_sub_of_le hn] using hj
  · have hpzero :=
      (Polynomial.degree_lt_iff_coeff_zero p (L + h)).mp
        (Polynomial.mem_degreeLT.mp hp)
    exact hpzero n (by omega)

/-- The low-degree conclusion for a modular remainder, separated from the
linear intersection argument that supplies the vanishing high coefficients. -/
theorem modByMonic_mem_lowDegree_of_highCoefficients_eq_zero
    {F : Type*} [Field F] {L h : ℕ} {P p : F[X]}
    (hP : P.Monic) (hdegree : P.natDegree = L + h)
    (hhigh : highCoefficientMap F L h (p %ₘ P) = 0) :
    p %ₘ P ∈ Polynomial.degreeLT F L :=
  mem_degreeBlock_of_highCoefficients_eq_zero
    (modByMonic_mem_degreeBlock hP hdegree p) hhigh

/-- Multiplication by a nonzero residue class modulo an irreducible degree-`M`
polynomial is injective on the canonical degree-`<M` representatives. -/
theorem modByMonic_mul_injective_on_degreeBlock
    {F : Type*} [Field F] {M : ℕ} {P : F[X]}
    (hP : P.Monic) (hirr : Irreducible P) (hdegree : P.natDegree = M)
    {multiplier : DegreeBlock F M} (hmultiplier : multiplier ≠ 0) :
    Function.Injective (fun w : DegreeBlock F M ↦
      ((multiplier : F[X]) * (w : F[X])) %ₘ P) := by
  intro a b hab
  change ((multiplier : F[X]) * (a : F[X])) %ₘ P =
    ((multiplier : F[X]) * (b : F[X])) %ₘ P at hab
  have hzero :
      ((multiplier : F[X]) * ((a : F[X]) - (b : F[X]))) %ₘ P = 0 := by
    rw [mul_sub, Polynomial.sub_modByMonic, hab, sub_self]
  have hdvd :
      P ∣ (multiplier : F[X]) * ((a : F[X]) - (b : F[X])) :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hP).mp hzero
  rcases hirr.prime.dvd_mul.mp hdvd with hleft | hright
  · have hdegreeMultiplier :
        Polynomial.degree (multiplier : F[X]) < Polynomial.degree P := by
      calc
        Polynomial.degree (multiplier : F[X]) < (M : WithBot ℕ) :=
          Polynomial.mem_degreeLT.mp multiplier.property
        _ = Polynomial.degree P := by
          rw [Polynomial.degree_eq_natDegree hP.ne_zero, hdegree]
    have hzeroMultiplier : (multiplier : F[X]) = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hleft hdegreeMultiplier
    exact (hmultiplier (Subtype.ext hzeroMultiplier)).elim
  · have hdegreeDifference :
        Polynomial.degree ((a : F[X]) - (b : F[X])) < Polynomial.degree P := by
      calc
        Polynomial.degree ((a : F[X]) - (b : F[X])) < (M : WithBot ℕ) :=
          Polynomial.mem_degreeLT.mp (show
            (a : F[X]) - (b : F[X]) ∈ Polynomial.degreeLT F M from
              Submodule.sub_mem _ a.property b.property)
        _ = Polynomial.degree P := by
          rw [Polynomial.degree_eq_natDegree hP.ne_zero, hdegree]
    have hdifference : (a : F[X]) - (b : F[X]) = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hright hdegreeDifference
    apply Subtype.ext
    exact sub_eq_zero.mp hdifference

/-- Two monic polynomials which are nonzero scalar multiples are equal.  This
is the projective de-duplication fact used after taking modular remainders. -/
theorem monic_eq_of_eq_smul
    {F : Type*} [Field F] {f g : F[X]} {c : F}
    (hf : f.Monic) (hg : g.Monic) (h : f = c • g) :
    f = g := by
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at h
    exact hf.ne_zero h
  have hleading := congrArg Polynomial.leadingCoeff h
  have hc : c = 1 := by
    have : (1 : F) = c := by
      simpa [Polynomial.smul_eq_C_mul, hf.leadingCoeff, hg.leadingCoeff, hc0]
        using hleading
    exact this.symm
  simpa [hc] using h

/-- An injective linear compression cannot identify two monic source speeds
even projectively. -/
theorem monic_preimages_eq_of_image_eq_smul
    {F : Type*} [Field F] {W : Submodule F F[X]}
    (compress : W →ₗ[F] F[X]) (hinjective : Function.Injective compress)
    {f g : W} {c : F}
    (hf : (f : F[X]).Monic) (hg : (g : F[X]).Monic)
    (himage : compress f = c • compress g) :
    f = g := by
  have hsource : f = c • g := by
    apply hinjective
    simpa using himage
  apply Subtype.ext
  exact monic_eq_of_eq_smul hf hg (congrArg Subtype.val hsource)

/-- Injectivity preserves the full linear dimension of the compressed image. -/
theorem finrank_range_eq_of_injective
    {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W]
    (compress : V →ₗ[F] W) (hinjective : Function.Injective compress) :
    Module.finrank F (LinearMap.range compress) = Module.finrank F V := by
  have hrankNullity := compress.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hinjective, finrank_bot, add_zero] at hrankNullity
  exact hrankNullity

/-- Specialization of the common-kernel theorem to the numerical parameters
of one compression step.  `ModularConstruction` realizes these maps using
polynomial remainders and completes the rest of the argument. -/
theorem oneStep_common_multiplier
    {K V Q : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    {D d : ℕ} (maps : Fin d → V →ₗ[K] Q)
    (hV : Module.finrank K V = D + 1)
    (hQ : Module.finrank K Q ≤ compressionHeight D d) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, maps i v = 0 := by
  apply exists_nonzero_in_all_kernels maps hQ
  rw [hV]
  exact Nat.lt_succ_of_le (Nat.mul_div_le D d)

/-- A covering family has positive linear rank: the cover supplies a member,
and `FamilyInDegree` says that member is nonzero. -/
theorem familyRank_pos_of_cover
    {F : Type*} [Field F] {D k : ℕ} {family : Finset F[X]}
    (hcover : IsCoveringFamily D k family) :
    0 < familyRank family := by
  obtain ⟨f, hf, -⟩ := hcover.2 (0 : CoeffSpace F (D + k))
  have hf0 : f ≠ 0 := (hcover.1 f hf).1
  rw [familyRank, Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨f, Submodule.subset_span hf⟩, ?_⟩
  intro hzero
  apply hf0
  exact congrArg Subtype.val hzero

/-- The chosen low-degree target space has dimension
`L = (D+1) - floor (D/d)`, hence its polynomial representatives have maximum
degree at most `D - floor (D/d)`. -/
theorem targetDimension_sub_one {D d : ℕ}
    (hheight : compressionHeight D d ≤ D) :
    D + 1 - compressionHeight D d - 1 = nextDegree D d := by
  simp only [nextDegree]
  omega

/-- In the active range `floor (D/d) ≥ k-1`, a step strictly decreases the
degree bound. -/
theorem nextDegree_lt {k D d : ℕ} (hk : 2 ≤ k)
    (hactive : k - 1 ≤ compressionHeight D d) :
    nextDegree D d < D := by
  have hheight : 0 < compressionHeight D d := by omega
  have hD : 0 < D := lt_of_lt_of_le hheight (Nat.div_le_self D d)
  exact Nat.sub_lt hD hheight

/-- Failure of the active condition is exactly the desired terminal degree
bound. -/
theorem terminal_degree_bound {k D d : ℕ} (hd : 0 < d)
    (hterminal : compressionHeight D d < k - 1) :
    D < (k - 1) * d := by
  simp only [compressionHeight] at hterminal
  exact (Nat.div_lt_iff_lt_mul hd).mp hterminal

/-- Conversely, a nonterminal degree has enough height for another step. -/
theorem active_of_not_terminal {k D d : ℕ} (hd : 0 < d)
    (hdegree : (k - 1) * d ≤ D) :
    k - 1 ≤ compressionHeight D d := by
  simp only [compressionHeight]
  exact (Nat.le_div_iff_mul_le hd).2 hdegree

end

end Compression
end FunctionFieldLRC
