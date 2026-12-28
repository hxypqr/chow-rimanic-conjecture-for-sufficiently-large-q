import FunctionFieldLRC.Quadratic.KakeyaMon
import Mathlib.FieldTheory.Finite.Polynomial

/-!
# Independent monomial evaluations in a small box

Finite-field interpolation spans all functions on a set of distinct points
using exponents below q in every coordinate. Writing each exponent as m a + r
shows that a basis selected from the remainder box still has size at least
the number of points divided by (⌊q/m⌋ + 1)^d.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Submodule Module

variable {F I : Type*} [Field F] [Fintype F] [Fintype I]
    {d m : ℕ} {v : I → Fin d → F}

omit [Fintype I] in
private theorem kakeya_span (hv : Function.Injective v) (V : Submodule F (I → F))
    (hV : ∀ e : Fin d → ℕ, (∀ i, e i < Fintype.card F) →
      (fun x : I => kakMon (v x) e) ∈ V) :
    V = ⊤ := by
  classical
  refine top_unique ?_
  intro f _
  have hf : Function.extend v f 0 ∈
      (MvPolynomial.restrictDegree (Fin d) F (Fintype.card F - 1)).map
        (MvPolynomial.evalₗ F (Fin d)) := by
    rw [MvPolynomial.map_restrict_dom_evalₗ]
    exact mem_top
  obtain ⟨p, hp, he⟩ := mem_map.mp hf
  have hdeg := (MvPolynomial.mem_restrictDegree _ _ _).mp hp
  have heq : f = ∑ e ∈ p.support, MvPolynomial.coeff e p •
      (fun x : I => kakMon (v x) e) := by
    ext x
    have hx := congrFun he (v x)
    rw [hv.extend_apply, MvPolynomial.evalₗ_apply, MvPolynomial.eval_eq] at hx
    rw [← hx, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro e _
    change MvPolynomial.coeff e p * e.prod (fun i n => v x i ^ n) =
      MvPolynomial.coeff e p * kakMon (v x) e
    rw [Finsupp.prod_fintype e (fun i n => v x i ^ n) (fun i => pow_zero _)]
    rfl
  rw [heq]
  refine V.sum_mem fun e he => V.smul_mem _ (hV e ?_)
  intro i
  have := Fintype.card_pos (α := F)
  have := hdeg e he i
  omega

/-- Choose an independent subset of the remainder box whose translates
by coordinatewise multiples of m span every function on the given points. -/
theorem kakeya_box (hv : Function.Injective v) (hm : 1 ≤ m) :
    ∃ E : Finset (Fin d → ℕ), (∀ e ∈ E, ∀ i, e i < m) ∧
      LinearIndependent F (fun e : E => (fun i : I => kakMon (v i) e.val)) ∧
      Fintype.card I ≤ (Fintype.card F / m + 1) ^ d * E.card := by
  classical
  let M := fun (e : Fin d → ℕ) (i : I) => kakMon (v i) e
  let B : Set (Fin d → ℕ) := {e | ∀ i, e i < m}
  have hB : B.Finite := by
    apply (Set.finite_range (fun a : Fin d → Fin m => fun i => (a i).val)).subset
    intro e he
    exact ⟨fun i => ⟨e i, he i⟩, rfl⟩
  obtain ⟨b, hb, _, hs, hi⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty F M) (Set.empty_subset B)
  let E := (hB.subset hb).toFinset
  have hE : (E : Set (Fin d → ℕ)) = b := Set.Finite.coe_toFinset _
  rw [← hE] at hs hi hb
  refine ⟨E, fun e he => hb he, hi, ?_⟩
  let A := Fin d → Fin (Fintype.card F / m + 1)
  let shift := fun (a : A) (i : Fin d) => m * (a i).val
  let w := fun p : A × E => M (shift p.1) * M p.2.val
  let V := span F (Set.range w)
  have htop : V = ⊤ := by
    apply kakeya_span hv
    intro e he
    let a : A := fun i => ⟨e i / m, Nat.lt_succ_of_le (Nat.div_le_div_right (he i).le)⟩
    let r := fun i => e i % m
    have hr : r ∈ B := fun i => Nat.mod_lt _ hm
    have hm' : M r ∈ span F (M '' (E : Set (Fin d → ℕ))) := hs ⟨r, hr, rfl⟩
    have hl : span F (M '' (E : Set (Fin d → ℕ))) ≤
        V.comap (LinearMap.mulLeft F (M (shift a))) := by
      apply span_le.mpr
      rintro _ ⟨u, hu, rfl⟩
      exact subset_span (s := Set.range w) ⟨(a, ⟨u, hu⟩), rfl⟩
    have heq : (fun i : I => kakMon (v i) e) = M (shift a) * M r := by
      ext x
      change (∏ i, v x i ^ e i) = (∏ i, v x i ^ (m * (e i / m))) * ∏ i, v x i ^ (e i % m)
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← pow_add, Nat.div_add_mod]
    rw [heq]
    exact hl hm'
  have hcard : finrank F V ≤ Fintype.card (A × E) := finrank_range_le_card w
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_coe] at hcard
  simpa only [A, Fintype.card_fun, Fintype.card_fin] using hcard

end FunctionFieldLRC.Quadratic.LinearRange
