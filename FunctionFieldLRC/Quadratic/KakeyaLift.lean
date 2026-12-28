import FunctionFieldLRC.Quadratic.KakeyaMon

/-!
# Polynomial lifting for a family of lines

Each coordinate power is homogenized separately to degree m. We
then multiply the product by an extra power of the line parameter.
On restriction to a given line, the top coefficient at the assigned
degree is the original monomial evaluated at the direction, even if
some coordinates of the direction vanish.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

namespace KakeyaLift

variable {F : Type*} [Field F] {I : Type*} {d m t : ℕ}

private def factor (m e : ℕ) (a v : F) : F[X] :=
  (C a + C v * X) ^ e * X ^ (m - e)

private theorem factor_spec {e : ℕ} (he : e < m) (a v : F) :
    (factor m e a v).natDegree ≤ m ∧ (factor m e a v).coeff m = v ^ e := by
  have hd : (C a + C v * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  unfold factor
  constructor
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have hp := (natDegree_pow_le (n := e)).trans (Nat.mul_le_mul_left _ hd)
    omega
  · have hc : ((C a + C v * X) ^ e).coeff e = v ^ e := by
      simpa [coeff_add, coeff_C_mul_X] using coeff_pow_of_natDegree_le (m := e) hd
    have h := coeff_mul_X_pow ((C a + C v * X) ^ e) (m - e) e
    rwa [Nat.add_sub_of_le he.le, hc] at h

private def along (m : ℕ) (a v : Fin d → F) (e : Fin d → ℕ) (s : ℕ) : F[X] :=
  (∏ j, factor m (e j) (a j) (v j)) * X ^ s

private theorem along_spec {e : Fin d → ℕ} (he : ∀ j, e j < m)
    (a v : Fin d → F) (s : ℕ) :
    (along m a v e s).natDegree ≤ d * m + s ∧
      (along m a v e s).coeff (d * m + s) = kakMon v e := by
  let f (j : Fin d) := factor m (e j) (a j) (v j)
  have hd (j) (_ : j ∈ Finset.univ) : (f j).natDegree ≤ m :=
    (factor_spec (he j) _ _).1
  constructor
  · unfold along
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_X_pow s).le)
    refine (natDegree_prod_le Finset.univ f).trans ?_
    simpa using Finset.sum_le_sum hd
  · rw [along, coeff_mul_X_pow]
    have h := coeff_prod_of_natDegree_le Finset.univ f m hd
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (Finset.prod_congr rfl fun j _ => (factor_spec (he j) _ _).2)

variable {E : Finset (Fin d → ℕ)} {Y : Finset (F × (Fin d → F))}

private def lift (E : Finset (Fin d → ℕ)) (m : ℕ) (Y : Finset (F × (Fin d → F)))
    (z : E × Fin m) (y : Y) : F :=
  (∏ j, y.val.2 j ^ z.1.val j * y.val.1 ^ (m - z.1.val j)) * y.val.1 ^ z.2.val

private theorem eval_along (a v : Fin d → F) (z : E × Fin m) (r : F)
    (hr : (r, fun j => a j + r * v j) ∈ Y) :
    (along m a v z.1.val z.2.val).eval r = lift E m Y z ⟨_, hr⟩ := by
  simp only [along, factor, eval_mul, eval_prod, eval_pow, eval_add, eval_C, eval_X, lift]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [mul_comm (v j) r]

private theorem along_zero {a v : Fin d → F} {c : E × Fin m → F}
    (he : ∀ e ∈ E, ∀ j, e j < m)
    (hc : ∑ z, c z • lift E m Y z = 0)
    (ht : (d + 1) * m ≤ t) (hm : 1 ≤ m)
    (hline : ∃ R : Finset F, t ≤ R.card ∧ ∀ r ∈ R,
      (r, fun j => a j + r * v j) ∈ Y) :
    ∑ z, C (c z) * along m a v z.1.val z.2.val = 0 := by
  obtain ⟨R, hR, hr⟩ := hline
  let p := ∑ z, C (c z) * along m a v z.1.val z.2.val
  have hd : p.natDegree ≤ d * m + (m - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun z _ => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (along_spec (he _ z.1.property) a v z.2.val).1.trans ?_
    omega
  change p = 0
  by_contra hp
  have hsub : R.val ⊆ p.roots := by
    intro r h
    have hy := hr r h
    refine (mem_roots hp).mpr ?_
    change p.eval r = 0
    have h' := congrFun hc (⟨_, hy⟩ : Y)
    rw [Finset.sum_apply] at h'
    unfold p
    rw [eval_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) h'
    rw [eval_mul, eval_C, eval_along a v z r hy]
    rfl
  have hh := card_le_degree_of_subset_roots hsub
  rw [add_mul, one_mul] at ht
  omega

private theorem top_slice {a v : Fin d → F} {c : E × Fin m → F} {s : Fin m}
    (he : ∀ e ∈ E, ∀ j, e j < m)
    (hmax : ∀ z, c z ≠ 0 → z.2 ≤ s)
    (hz : ∑ z, C (c z) * along m a v z.1.val z.2.val = 0) :
    ∑ e : E, c (e, s) * kakMon v e.val = 0 := by
  have h := congrArg (fun p : F[X] => p.coeff (d * m + s.val)) hz
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero, Fintype.sum_prod_type] at h
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) h
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · rw [(along_spec (he _ e.property) a v s.val).2]
  · intro j _ hj
    by_cases hc : c (e, j) = 0
    · simp [hc]
    · have hj' : j < s := lt_of_le_of_ne (hmax _ hc) hj
      have hd := (along_spec (he _ e.property) a v j.val).1
      rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.add_lt_add_left hj' _)), mul_zero]

private theorem independent {a v : I → Fin d → F}
    (hline : ∀ i, ∃ R : Finset F, t ≤ R.card ∧ ∀ r ∈ R,
      (r, fun j => a i j + r * v i j) ∈ Y)
    (he : ∀ e ∈ E, ∀ j, e j < m)
    (hi : LinearIndependent F (fun e : E => fun i => kakMon (v i) e.val))
    (ht : (d + 1) * m ≤ t) (hm : 1 ≤ m) :
    LinearIndependent F (lift E m Y) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc z
  by_contra hn
  let A := Finset.univ.filter fun p => c p ≠ 0
  have hA : A.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
  obtain ⟨⟨e, s⟩, hmem, hmax⟩ := A.exists_max_image Prod.snd hA
  have htop (p) (hp : c p ≠ 0) : p.2 ≤ s :=
    hmax p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  have h : ∑ e : E, c (e, s) • (fun i => kakMon (v i) e.val) = 0 := by
    funext i
    rw [Finset.sum_apply]
    exact top_slice he htop (along_zero he hc ht hm (hline i))
  exact (Finset.mem_filter.mp hmem).2
    (Fintype.linearIndependent_iff.mp hi (fun e => c (e, s)) h e)

end KakeyaLift

/-- Each independent direction monomial yields m independent evaluations
on a point set containing t points of each prescribed line. -/
theorem kakeya_lift {F I : Type*} [Field F] {d m t : ℕ}
    {a v : I → Fin d → F} {Y : Finset (F × (Fin d → F))} {E : Finset (Fin d → ℕ)}
    (hline : ∀ i, ∃ R : Finset F, t ≤ R.card ∧ ∀ r ∈ R,
      (r, fun j => a i j + r * v i j) ∈ Y)
    (he : ∀ e ∈ E, ∀ j, e j < m)
    (hi : LinearIndependent F (fun e : E => fun i => kakMon (v i) e.val))
    (ht : (d + 1) * m ≤ t) (hm : 1 ≤ m) :
    E.card * m ≤ Y.card := by
  simpa [Fintype.card_prod, Module.finrank_pi] using
    (KakeyaLift.independent hline he hi ht hm).fintype_card_le_finrank

end
end FunctionFieldLRC.Quadratic.LinearRange
