import FunctionFieldLRC.LinearQuadratic

/-!
# Blocking all kernels of maps to k coordinates

A maximal subspace avoiding S has a quotient of dimension at least k + 1.
Every line of this quotient meets the projection of S. Counting nonzero
multiples then gives the projective threshold.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Module Submodule

noncomputable section

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {k : ℕ} {S : Finset V}

/-- A finite projective blocking set has at least as many points as a k-flat. -/
theorem project_blocking (h0 : (0 : V) ∉ S)
    (hh : ∀ f : V →ₗ[F] (Fin k → F), ∃ s ∈ S, f s = 0) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  classical
  letI : Finite V := Module.finite_of_finite F
  let P : Set (Submodule F V) := {W | ∀ s ∈ S, s ∉ W}
  have hp : P.Nonempty := by
    refine ⟨⊥, fun s hs he => h0 ?_⟩
    have hs0 : s = 0 := by simpa using he
    rwa [hs0] at hs
  obtain ⟨U, hU, hmax⟩ := (Set.toFinite P).exists_maximal hp
  change ∀ s ∈ S, s ∉ U at hU
  have hd : k + 1 ≤ finrank F (V ⧸ U) := by
    by_contra! h
    have hle : finrank F (V ⧸ U) ≤ finrank F (Fin k → F) := by
      rw [finrank_pi, Fintype.card_fin]
      omega
    obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp hle
    obtain ⟨s, hs, he⟩ := hh (i.comp U.mkQ)
    exact hU s hs ((Submodule.Quotient.mk_eq_zero U).mp
      (hi (he.trans (map_zero i).symm)))
  have hline (v : V) (hv : v ∉ U) : ∃ s ∈ S, s ∈ U ⊔ F ∙ v := by
    by_contra! hn
    have hle : U ⊔ F ∙ v ≤ U := hmax hn le_sup_left
    exact hv (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  let p : Option (S × Fˣ) → (V ⧸ U)
    | none => 0
    | some (s, c) => (c : F) • U.mkQ s.val
  have hs : Function.Surjective p := by
    intro y
    by_cases h : y = 0
    · exact ⟨none, h.symm⟩
    obtain ⟨v, rfl⟩ := U.mkQ_surjective y
    obtain ⟨s, hs, hu⟩ := hline v (mt (Submodule.Quotient.mk_eq_zero U).mpr h)
    obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have ha : a ≠ 0 := by
      intro e
      apply hU s hs
      rwa [← he, e, zero_smul, add_zero]
    refine ⟨some (⟨s, hs⟩, Units.mk0 a⁻¹ (inv_ne_zero ha)), ?_⟩
    change a⁻¹ • U.mkQ s = U.mkQ v
    have hu0 : U.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hu
    rw [← he, map_add, hu0, zero_add, map_smul, inv_smul_smul₀ ha]
  letI : Finite (V ⧸ U) := Module.finite_of_finite F
  letI : Fintype (V ⧸ U) := Fintype.ofFinite _
  have hcard := Fintype.card_le_of_surjective p hs
  rw [Module.card_eq_pow_finrank (K := F), Fintype.card_option, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_units] at hcard
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have h := (Nat.pow_le_pow_right Fintype.card_pos hd).trans hcard
  rw [← threshold_mul hq.le] at h
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_succ_le_succ h) (by omega)

/-- Additive structure alone suffices. Two distinct elements of B have
the same value under any map to k coordinates. Their difference supplies
a nonzero kernel vector with a representative in S. -/
theorem project_blocking_add (h0 : (0 : V) ∉ S) (B : AddSubgroup V)
    (hB : Fintype.card F ^ k < Nat.card B)
    (hrep : ∀ v ∈ B, v ≠ (0 : V) → ∃ s ∈ S, ∃ a : F, v = a • s) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  classical
  letI : Finite V := Module.finite_of_finite F
  letI : Fintype B := Fintype.ofFinite _
  apply project_blocking h0
  intro f
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun z : B => f z)
    (by simpa only [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card] using hB)
  have hv : (x : V) - y ≠ 0 := sub_ne_zero.mpr (fun h => hxy (Subtype.ext h))
  obtain ⟨s, hs, a, ha⟩ := hrep _ (B.sub_mem x.property y.property) hv
  have hne : a ≠ 0 := fun hz => hv (by rw [ha, hz, zero_smul])
  have h : f ((x : V) - y) = 0 := by rw [map_sub, he, sub_self]
  rw [ha, map_smul] at h
  exact ⟨s, hs, (smul_eq_zero.mp h).resolve_left hne⟩

/-- In particular B may be linear over a proper subfield. -/
theorem project_blocking_submodule {E : Type*} [Field E] [Module E V]
    (h0 : (0 : V) ∉ S) (B : Submodule E V)
    (hB : Fintype.card F ^ k < Nat.card B)
    (hrep : ∀ v ∈ B, v ≠ (0 : V) → ∃ s ∈ S, ∃ a : F, v = a • s) :
    projectiveThreshold (Fintype.card F) k ≤ S.card :=
  project_blocking_add h0 B.toAddSubgroup hB hrep

end
end FunctionFieldLRC.Quadratic.LinearRange
