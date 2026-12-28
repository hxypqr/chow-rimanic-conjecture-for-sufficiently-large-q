import FunctionFieldLRC.Basic

/-!
# The projective upper bound

For a fixed test vector, the kernel equations impose only k homogeneous
conditions on the k + 1 coefficients of a speed of degree at most k.
Choosing the monic representative of each line therefore gives a cover.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial

noncomputable section

section Layers

variable (F : Type*) [Field F]

/-- A monic polynomial of degree n has n free coefficients. -/
def monicCoeffs (n : ℕ) :
    {p : F[X] // p.Monic ∧ p.natDegree = n} ≃ (Fin n → F) :=
  (monicEquivDegreeLT (R := F) n).trans (degreeLTEquiv F n).toEquiv

variable [Fintype F]

/-- All monic polynomials of one exact degree. -/
def monicLayer (n : ℕ) : Finset F[X] :=
  Finset.univ.map
    ((monicCoeffs F n).symm.toEmbedding.trans (Function.Embedding.subtype _))

@[simp] theorem mem_monicLayer {n : ℕ} {p : F[X]} :
    p ∈ monicLayer F n ↔ p.Monic ∧ p.natDegree = n := by
  unfold monicLayer
  constructor
  · intro h
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h
    exact ((monicCoeffs F n).symm u).property
  · intro h
    refine Finset.mem_map.mpr ⟨monicCoeffs F n ⟨p, h⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val ((monicCoeffs F n).symm_apply_apply ⟨p, h⟩)

@[simp] theorem card_monicLayer (n : ℕ) :
    (monicLayer F n).card = Fintype.card F ^ n := by
  simp [monicLayer]

open Classical in
/-- All monic polynomials up to degree k, including the constant 1. -/
def standardCover (k : ℕ) : Finset F[X] :=
  (Finset.range (k + 1)).biUnion (monicLayer F)

@[simp] theorem mem_standardCover {k : ℕ} {p : F[X]} :
    p ∈ standardCover F k ↔ p.Monic ∧ p.natDegree ≤ k := by
  classical
  simp [standardCover, and_comm]

theorem card_standardCover (k : ℕ) :
    (standardCover F k).card = projectiveThreshold (Fintype.card F) k := by
  classical
  unfold standardCover projectiveThreshold
  rw [Finset.card_biUnion]
  · simp
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro p hi hj
    exact hij (((mem_monicLayer F).mp hi).2.symm.trans ((mem_monicLayer F).mp hj).2)

end Layers

section Linear

variable {F : Type*} [Field F] {k : ℕ}

/-- With the test vector fixed, the kernel equations are linear in the speed. -/
def speedEquations (x : CoeffSpace F (k + k)) : F[X] →ₗ[F] CoeffSpace F k where
  toFun p j := coeffPairing x (coeffVector (k + k) (X ^ (j : ℕ) * p))
  map_add' p q := by
    ext j
    simp [coeffPairing, coeffVector, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, coeffPairing, coeffVector, mul_smul_comm,
      coeff_smul, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem exists_monic_speed (x : CoeffSpace F (k + k)) :
    ∃ p : F[X], p.Monic ∧ p.natDegree ≤ k ∧ InKernel k k p x := by
  let e := (degreeLTEquiv F (k + 1)).symm
  let L := (speedEquations x).comp ((degreeLT F (k + 1)).subtype.comp e.toLinearMap)
  have hker : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [CoeffSpace])
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let p : F[X] := (e u : F[X])
  have hp : p ≠ 0 := by
    intro hp
    exact hu0 (e.injective (by rw [map_zero]; exact Subtype.ext hp))
  have hpdeg : p.natDegree ≤ k := by
    have h : p ∈ degreeLT F (k + 1) := (e u).property
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le] at h
    exact h
  have heq : speedEquations x p = 0 := LinearMap.mem_ker.mp hu
  refine ⟨p * C p.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hp,
    (natDegree_mul_C_le p _).trans hpdeg, ?_⟩
  have hm : speedEquations x (p * C p.leadingCoeff⁻¹) = 0 := by
    rw [mul_comm, ← smul_eq_C_mul, map_smul, heq, smul_zero]
  exact fun j => congrFun hm j

end Linear

variable (F : Type*) [Field F] [Fintype F]

theorem standardCover_covers (k : ℕ) : IsCoveringFamily k k (standardCover F k) := by
  constructor
  · intro p hp
    obtain ⟨hm, hd⟩ := (mem_standardCover F).mp hp
    exact ⟨hm.ne_zero, hd⟩
  · intro x
    obtain ⟨p, hm, hd, h⟩ := exists_monic_speed x
    exact ⟨p, (mem_standardCover F).mpr ⟨hm, hd⟩, h⟩

/-- The upper bound for the covering number, with no restriction on q or k. -/
theorem exists_monic_cover (k : ℕ) :
    ∃ S : Finset F[X], IsCoveringFamily k k S ∧ (∀ p ∈ S, p.Monic) ∧
      S.card = projectiveThreshold (Fintype.card F) k :=
  ⟨standardCover F k, standardCover_covers F k,
    fun _ hp => ((mem_standardCover F).mp hp).1, card_standardCover F k⟩

end

end FunctionFieldLRC.Quadratic
