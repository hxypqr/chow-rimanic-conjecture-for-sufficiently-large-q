import FunctionFieldLRC.Quadratic.FirstProbability

/-!
# Independence of kernel tests on a prescribed restriction

Suppose that adding T to the restriction U does not expose further
vectors of V. Then the tests for V and T remain independent on each
fibre over U. The assertion includes fibres on which one test is
incompatible with the given restriction.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial BlockIntersection

variable {F : Type*} [Field F] {n D k : ℕ}

private theorem split_intersection (U V T : Submodule F (CoeffSpace F n))
    (h : (U ⊔ T) ⊓ V ≤ U) : U ⊓ (V ⊔ T) = (U ⊓ V) ⊔ (U ⊓ T) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨v, hv, t, ht, rfl⟩ := Submodule.mem_sup.mp hx.2
    have hvU : v ∈ U :=
      h ⟨Submodule.mem_sup.mpr ⟨v + t, hx.1, -t, T.neg_mem ht, by abel⟩, hv⟩
    have htU : t ∈ U := by simpa using U.sub_mem hx.1 hvU
    exact Submodule.mem_sup.mpr ⟨v, ⟨hvU, hv⟩, t, ⟨htU, ht⟩, rfl⟩
  · exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)

private theorem size_conditional_product [Finite F] (U V T : Submodule F (CoeffSpace F n))
    (h : (U ⊔ T) ⊓ V ≤ U) :
    size (U ⊔ (V ⊔ T)) * size U = size (U ⊔ V) * size (U ⊔ T) := by
  letI := Fintype.ofFinite F
  have hi : (U ⊔ T) ⊓ V = U ⊓ V :=
    le_antisymm (le_inf h inf_le_right) (inf_le_inf_right _ le_sup_left)
  have h₁ := kills_sup_conditional (U ⊔ T) V
  have h₂ := kills_sup_conditional U V
  rw [hi] at h₁
  unfold size
  rw [sup_comm V T, ← sup_assoc, ← h₂, ← h₁]
  ac_rfl

open Classical in
private theorem cond_kills_eq (U V : Submodule F (CoeffSpace F n)) (y : CoeffSpace F n) :
    cond U (kills V) y = if kills (U ⊓ V) y then (size (U ⊔ V) : ℝ) / size U else 0 := by
  classical
  unfold cond
  split
  · rename_i h
    rw [joint_card h]
    rfl
  · rename_i h
    letI : IsEmpty {x // agrees U y x ∧ kills V x} :=
      ⟨fun x => h (compatible_iff.mpr ⟨x.val, x.property⟩)⟩
    simp

theorem cond_kills_independent [Finite F] (U V T : Submodule F (CoeffSpace F n))
    (h : (U ⊔ T) ⊓ V ≤ U) (y : CoeffSpace F n) :
    cond U (fun x => kills V x ∧ kills T x) y = cond U (kills V) y * cond U (kills T) y := by
  classical
  have he : (fun x => kills V x ∧ kills T x) = kills (V ⊔ T) :=
    funext fun x => propext (kills_sup V T x).symm
  rw [he, cond_kills_eq, cond_kills_eq, cond_kills_eq, split_intersection U V T h, kills_sup]
  by_cases hv : kills (U ⊓ V) y
  · by_cases ht : kills (U ⊓ T) y
    · rw [if_pos ⟨hv, ht⟩, if_pos hv, if_pos ht, div_mul_div_comm]
      have hs : (0 : ℝ) < size U := by exact_mod_cast size_pos U
      rw [← Nat.cast_mul, ← size_conditional_product U V T h, Nat.cast_mul]
      field_simp
    · simp [ht]
  · simp [hv]

theorem fibre_single [Finite F] (U : Submodule F (CoeffSpace F (D + k))) (g u : F[X])
    (h : (U ⊔ shiftBlock D k u) ⊓ shiftBlock D k g ≤ U) (y : CoeffSpace F (D + k)) :
    cond U (fun x => InKernel D k g x ∧ InKernel D k u x) y =
      cond U (InKernel D k g) y * cond U (InKernel D k u) y := by
  have he (f : F[X]) : InKernel D k f = kills (shiftBlock D k f) :=
    funext fun x => propext (inKernel_iff_kills x)
  simp only [he]
  exact cond_kills_independent _ _ _ h y

theorem fibre_pair [Finite F] (U : Submodule F (CoeffSpace F (D + k))) (g u v : F[X])
    (h : (U ⊔ (shiftBlock D k u ⊔ shiftBlock D k v)) ⊓ shiftBlock D k g ≤ U)
    (y : CoeffSpace F (D + k)) :
    cond U (fun x => InKernel D k g x ∧ InKernel D k u x ∧ InKernel D k v x) y =
      cond U (InKernel D k g) y * cond U (fun x => InKernel D k u x ∧ InKernel D k v x) y := by
  have he (f : F[X]) : InKernel D k f = kills (shiftBlock D k f) :=
    funext fun x => propext (inKernel_iff_kills x)
  have hf : kills (shiftBlock D k u ⊔ shiftBlock D k v) =
      (fun x => InKernel D k u x ∧ InKernel D k v x) := by
    simp only [he, ← kills_sup]
  have hi := cond_kills_independent U _ _ h y
  rw [hf, ← he] at hi
  exact hi

end FunctionFieldLRC.Quadratic.LinearRange
