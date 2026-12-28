import FunctionFieldLRC.LinearProjection

/-!
# Remainder coordinates for full-degree kernels

The chart evaluates the coefficient of degree D−1 after multiplication
and reduction modulo f. A nonzero remainder of degree s contributes its
leading coefficient at shift D−1−s, before any further reduction occurs.
This detects exactly when the k tested shifts all vanish.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Rank
noncomputable section

variable {F : Type*} [Field F] {f p z y x : F[X]} {D k : ℕ}

def chartPoint (f : F[X]) (D k : ℕ) (z : F[X]) : CoeffSpace F (D + k) :=
  fun i => ((z * X ^ i.val) % f).coeff (D - 1)

/-- Reduction and coefficient extraction respect the expansion into monomials. -/
theorem chartPoint_pairing (f z : F[X]) (hp : p.natDegree < D + k) :
    coeffPairing (chartPoint f D k z) (coeffVector (D + k) p) =
      ((z * p) % f).coeff (D - 1) := by
  let M := modByMonicHom (f * C f.leadingCoeff⁻¹)
  change (∑ i : Fin (D + k), (M (z * X ^ i.val)).coeff (D - 1) * p.coeff i.val) =
    (M (z * p)).coeff (D - 1)
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' hp]
  rw [Finset.mul_sum, map_sum, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm z, ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, mul_comm]

private theorem chart_short {n : ℕ} (hp : p ≠ 0) :
    p ∈ degreeLT F n ↔ p.natDegree < n := by
  rw [mem_degreeLT, degree_eq_natDegree hp]
  exact WithBot.coe_lt_coe

private theorem chart_no_reduction (hf : f.natDegree = D) (hD : 0 < D)
    {i : ℕ} (h : (y % f).natDegree + i < D) :
    (y * X ^ i) % f = (y % f) * X ^ i := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf; omega
  have hs : ((y % f) * X ^ i).natDegree < f.natDegree := by
    rw [hf]
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; exact h)
  refine Eq.trans ?_ ((Polynomial.mod_eq_self_iff hf0).mpr (degree_lt_degree hs))
  apply Polynomial.mod_eq_of_dvd_sub
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  exact ⟨y / f, sub_eq_iff_eq_add'.mpr (EuclideanDomain.mod_add_div y f).symm⟩

/-- The coefficient test also works when k exceeds D. In that case
the only admissible remainder is zero. -/
theorem chart_shift_iff (hf : f.natDegree = D) (hD : 0 < D) (y : F[X]) (k : ℕ) :
    (∀ i : Fin k, ((y * X ^ i.val) % f).coeff (D - 1) = 0) ↔
      y % f ∈ degreeLT F (D - k) := by
  by_cases hz : y % f = 0
  · have hy : f ∣ y := EuclideanDomain.mod_eq_zero.mp hz
    refine ⟨fun _ => hz.symm ▸ (degreeLT F (D - k)).zero_mem, fun _ i => ?_⟩
    rw [EuclideanDomain.mod_eq_zero.mpr (dvd_mul_of_dvd_left hy _), coeff_zero]
  rw [chart_short hz]
  constructor
  · intro ht
    have hr := natDegree_mod_lt y (show f.natDegree ≠ 0 by omega)
    by_contra! h
    let i : Fin k := ⟨D - 1 - (y % f).natDegree, by omega⟩
    have he : (y % f).natDegree + i.val = D - 1 := by unfold i; simp; omega
    have hc := ht i
    rw [chart_no_reduction hf hD (by omega : (y % f).natDegree + i.val < D)] at hc
    have htop : ((y % f) * X ^ i.val).natDegree = D - 1 :=
      (natDegree_mul_X_pow _ hz).trans he
    rw [← htop, coeff_natDegree] at hc
    exact leadingCoeff_ne_zero.mpr (mul_ne_zero hz (pow_ne_zero _ X_ne_zero)) hc
  · intro h i
    rw [chart_no_reduction hf hD (by omega : (y % f).natDegree + i.val < D)]
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_mul_X_pow _ hz]; omega)

theorem chartPoint_inKernel_iff (hf : f.natDegree = D) (hD : 0 < D) (hx : x.natDegree ≤ D) :
    InKernel D k x (chartPoint f D k z) ↔ (z * x) % f ∈ degreeLT F (D - k) := by
  rw [← chart_shift_iff hf hD]
  unfold InKernel
  apply forall_congr'
  intro i
  have hi : (X ^ i.val * x).natDegree < D + k :=
    natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega)
  rw [chartPoint_pairing f z hi, mul_comm (X ^ i.val) x, ← mul_assoc]

theorem chartPoint_inKernel (hf : f.natDegree = D) (hD : 0 < D) (z : F[X]) (k : ℕ) :
    InKernel D k f (chartPoint f D k z) := by
  rw [chartPoint_inKernel_iff hf hD hf.le,
    EuclideanDomain.mod_eq_zero.mpr (dvd_mul_left f z)]
  exact Submodule.zero_mem _

/-- The first D coordinates suffice to recover a representative of degree below D. -/
theorem chartPoint_injOn (hf : f.natDegree = D) (hD : 0 < D) (k : ℕ) :
    Set.InjOn (chartPoint f D k) (degreeLT F D : Set F[X]) := by
  intro z hz u hu he
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf; omega
  have ht : (z - u) % f ∈ degreeLT F (D - D) := by
    apply (chart_shift_iff hf hD (z - u) D).mp
    intro i
    have hi := congrFun he (⟨i.val, by omega⟩ : Fin (D + k))
    change ((z * X ^ i.val) % f).coeff (D - 1) =
      ((u * X ^ i.val) % f).coeff (D - 1) at hi
    rw [sub_mul, Polynomial.mod_def, sub_modByMonic, coeff_sub, sub_eq_zero]
    exact hi
  have hmod : (z - u) % f = z - u := by
    rw [Polynomial.mod_eq_self_iff hf0, degree_eq_natDegree hf0, hf]
    exact mem_degreeLT.mp ((degreeLT F D).sub_mem hz hu)
  rw [hmod, Nat.sub_self] at ht
  apply sub_eq_zero.mp
  by_contra hn
  rw [chart_short hn] at ht
  omega

/-- Every kernel point arises exactly once in the remainder chart. -/
theorem chartPoint_bijective [Finite F] (hf : f.natDegree = D) (hD : 0 < D) (k : ℕ) :
    Function.Bijective (fun z : degreeLT F D =>
      (⟨chartPoint f D k z.val, chartPoint_inKernel hf hD z.val k⟩ :
        {w // InKernel D k f w})) := by
  letI := Fintype.ofFinite F
  rw [Nat.bijective_iff_injective_and_card]
  constructor
  · intro z u he
    exact Subtype.ext (chartPoint_injOn hf hD k z.property u.property (congrArg Subtype.val he))
  · have hf0 : f ≠ 0 := by rintro rfl; simp at hf; omega
    rw [inKernel_card hf0 hf.le, Nat.card_congr (degreeLTEquiv F D).toEquiv,
      Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Coordinates for transporting finite sums over a full-degree kernel. -/
def chartEquiv [Finite F] (hf : f.natDegree = D) (hD : 0 < D) (k : ℕ) :
    degreeLT F D ≃ {w // InKernel D k f w} :=
  Equiv.ofBijective _ (chartPoint_bijective hf hD k)

@[simp] theorem chartEquiv_apply [Finite F] (hf : f.natDegree = D) (hD : 0 < D)
    (k : ℕ) (z : degreeLT F D) :
    (chartEquiv hf hD k z).val = chartPoint f D k z.val := rfl

end
end FunctionFieldLRC.Quadratic.LinearRange
