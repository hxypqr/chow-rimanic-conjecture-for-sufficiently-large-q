import FunctionFieldLRC.Quadratic.ShiftSpan

/-!
# Common denominators and polynomial generators

The directness and uniqueness of a representation are unnecessary for
the final count. A total bound on the dimensions of its blocks suffices.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial Module

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] {S : Finset F[X]}

/-- A single multiplier works for the entire family. Each coefficient in
the i-th block has degree at most w i. -/
def Represented (S : Finset F[X]) (b : ι → F[X]) (w : ι → ℕ) : Prop :=
  ∃ P : F[X], P ≠ 0 ∧ ∀ f ∈ S, ∃ A : ι → F[X],
    (∀ i, (A i).natDegree ≤ w i) ∧ P * f = ∑ i, b i * A i

noncomputable def blocks (b : ι → F[X]) (w : ι → ℕ) (n : ℕ) :
    ((i : ι) → degreeLT F (w i + n)) →ₗ[F] F[X] where
  toFun A := ∑ i, b i * (A i : F[X])
  map_add' A B := by simp only [Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, Finset.smul_sum, mul_smul_comm]

theorem dim_blocks (b : ι → F[X]) (w : ι → ℕ) (n : ℕ) :
    finrank F (LinearMap.range (blocks b w n)) ≤ ∑ i, (w i + n) := by
  apply (LinearMap.finrank_range_le _).trans
  rw [finrank_pi_fintype]
  exact le_of_eq (Finset.sum_congr rfl (fun _ _ => dim_degreeLT _ _))

theorem Represented.dimension {b : ι → F[X]} {w : ι → ℕ}
    (h : Represented S b w) (n : ℕ) :
    finrank F (shifts n S) ≤ ∑ i, (w i + n) := by
  obtain ⟨P, hp, hn⟩ := h
  let L := LinearMap.mulLeft F P
  have hlin : Function.Injective (L.domRestrict (shifts n S)) := by
    intro x y he
    exact Subtype.ext (mul_left_cancel₀ hp (show P * x.val = P * y.val from he))
  have hle : (shifts n S).map L ≤ LinearMap.range (blocks b w n) := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply shifts_le
    intro f hf j
    obtain ⟨A, hA, he⟩ := hn f hf
    let B : (i : ι) → degreeLT F (w i + n) := fun i =>
      ⟨X ^ j.val * A i, shift_mem_degreeLT (hA i) j⟩
    refine Submodule.mem_comap.mpr ⟨B, ?_⟩
    change ∑ i, b i * (X ^ j.val * A i) = P * (X ^ j.val * f)
    rw [mul_left_comm, he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [← LinearMap.finrank_range_of_inj hlin, LinearMap.range_domRestrict]
  exact (Submodule.finrank_mono hle).trans (dim_blocks b w n)

variable [Fintype F] {D k : ℕ}

/-- A sufficient condition with no bound on the degrees of the speeds,
the multiplier, or the generators. -/
theorem lower_of_represented {b : ι → F[X]} {w : ι → ℕ}
    (hc : IsCoveringFamily D k S) (hk : 2 ≤ k)
    (hkq : k ≤ Fintype.card F + 1)
    (hr : Represented S b w)
    (hwidth : (∑ i, (w i + (k - 1))) + 2 ≤ Fintype.card F + (k - 1)) :
    projectiveThreshold (Fintype.card F) k ≤ S.card :=
  lower_of_shifts hk hc hkq ((Nat.add_le_add_right (hr.dimension _) 2).trans hwidth)

/-- A linear number of generators of linear width gives a quadratic threshold. -/
theorem lower_of_blocks {b : ι → F[X]} {w : ι → ℕ} {a c : ℕ}
    (hc : IsCoveringFamily D k S) (hk : 2 ≤ k)
    (hr : Represented S b w) (hnum : Fintype.card ι ≤ a * (k + 1))
    (hw : ∀ i, w i ≤ c * (k + 1))
    (hq : (a * (c + 1) + 1) * (k + 1) ^ 2 ≤ Fintype.card F) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  have hs : (k + 1) ^ 2 ≤ Fintype.card F := (Nat.le_mul_of_pos_left _ (by omega)).trans hq
  apply lower_of_represented hc hk (by nlinarith) hr
  have hu : (∑ i, (w i + (k - 1))) ≤ a * (c + 1) * (k + 1) ^ 2 := by
    calc
      _ ≤ ∑ _i : ι, ((c + 1) * (k + 1)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Nat.succ_mul]
        have := hw i
        omega
      _ = Fintype.card ι * ((c + 1) * (k + 1)) := by simp
      _ ≤ (a * (k + 1)) * ((c + 1) * (k + 1)) := Nat.mul_le_mul_right _ hnum
      _ = _ := by ring
  rw [Nat.succ_mul] at hq
  have h2 : 2 ≤ (k + 1) ^ 2 := by nlinarith
  omega

end FunctionFieldLRC.Quadratic
