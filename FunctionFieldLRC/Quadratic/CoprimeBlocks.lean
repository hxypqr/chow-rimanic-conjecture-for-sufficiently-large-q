import FunctionFieldLRC.Quadratic.BlockIntersection

/-!
# Coprime denominators and conditional independence

In the quotient by the observation space, the block of one speed is
disjoint from the sum of the blocks of two neighbours whenever its
reduced denominator is coprime to both other denominators. The last
degree condition treats a possible common factor at infinity.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Module Rank BlockIntersection

variable {F ι : Type*} [Field F] [Fintype ι] {f A H K : ι → F[X]} {w : ι → ℕ}
  {D s k b c d L : ℕ} {g u v B C E : F[X]}

private theorem deg_window {p : F[X]} {n : ℕ} (h : p ∈ degreeLT F n) :
    p.natDegree ≤ n - 1 := by
  by_cases h0 : p = 0
  · simp [h0]
  rw [mem_degreeLT, degree_eq_natDegree h0] at h
  have : p.natDegree < n := WithBot.coe_lt_coe.mp h
  omega

private theorem dot_times (f A : ι → F[X]) (p : F[X]) :
    (∑ i, f i * (A i * p)) = (∑ i, f i * A i) * p := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- After clearing the two neighbouring denominators a relation in
the quotient becomes a second representation of g. -/
private theorem cleared_rep (hU : Rep f w s u c C H) (hV : Rep f w s v d E K)
    (hk : 1 ≤ k) {z x y : F[X]} {T : ι → F[X]}
    (ht : ∀ i, T i ∈ degreeLT F (w i + (s + k)))
    (hx : x ∈ degreeLT F k) (hy : y ∈ degreeLT F k)
    (hz : z ∈ degreeLT F k) (h0 : z ≠ 0)
    (he : (∑ i, f i * T i) + (u * x + v * y) = g * z) :
    ∃ R : ι → F[X], Rep f w s g (k - 1 + c + d) (z * C * E) R := by
  refine ⟨fun i => T i * (C * E) + (H i * (x * E) + K i * (y * C)),
    mul_ne_zero (mul_ne_zero h0 hU.ne) hV.ne, ?_, ?_, ?_⟩
  · exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (deg_window hz) hU.den)) hV.den)
  · intro i
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      apply (Nat.add_le_add (deg_window (ht i))
        (natDegree_mul_le.trans (Nat.add_le_add hU.den hV.den))).trans
      omega
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · apply natDegree_mul_le.trans
        apply (Nat.add_le_add (hU.num i)
          (natDegree_mul_le.trans (Nat.add_le_add (deg_window hx) hV.den))).trans
        omega
      · apply natDegree_mul_le.trans
        apply (Nat.add_le_add (hV.num i)
          (natDegree_mul_le.trans (Nat.add_le_add (deg_window hy) hU.den))).trans
        omega
  · simp only [mul_add, Finset.sum_add_distrib]
    rw [dot_times, dot_times, dot_times, hU.eqn, hV.eqn]
    calc
      _ = ((∑ i, f i * T i) + (u * x + v * y)) * C * E := by ring
      _ = _ := by rw [he]; ring

theorem coprime_polynomial_blocks (hG : Reduced f w s g b B A)
    (hU : Rep f w s u c C H) (hV : Rep f w s v d E K) (hk : 1 ≤ k)
    (hi : Function.Injective (blocks f w (L + 1))) (hL : s + b + c + d + k ≤ L)
    (hBC : IsCoprime B C) (hBE : IsCoprime B E)
    (htop : B.natDegree = b ∨ (C.natDegree = c ∧ E.natDegree = d)) :
    (space f w (s + k) ⊔ (polynomialBlock k u ⊔ polynomialBlock k v)) ⊓
      polynomialBlock k g ≤ space f w (s + k) := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hp.2
  by_cases h0 : z = 0
  · simp [h0]
  obtain ⟨t, ht, r, hr, he⟩ := Submodule.mem_sup.mp hp.1
  obtain ⟨T, hT, rfl⟩ := mem_space.mp ht
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hr
  obtain ⟨x, hx, rfl⟩ := mem_polynomialBlock.mp hp
  obtain ⟨y, hy, rfl⟩ := mem_polynomialBlock.mp hq
  obtain ⟨R, hR⟩ := cleared_rep hU hV hk hT hx hy hz h0 he
  obtain ⟨a, _, ha, hza, _⟩ := hG.factor hR
    (ShiftDecomposition.injective_mono (by omega) hi)
  have hd : B ∣ z := hBC.dvd_of_dvd_mul_right (hBE.dvd_of_dvd_mul_right ⟨a, hza⟩)
  obtain ⟨t, hzt⟩ := hd
  have ht0 : t ≠ 0 := (mul_ne_zero_iff.mp (hzt ▸ h0 : B * t ≠ 0)).2
  have ht : t.natDegree < k - b := by
    rcases htop with hB | ⟨hC, hE⟩
    · have h := deg_window hz
      rw [hzt, natDegree_mul hG.ne ht0, hB] at h
      omega
    · have heq : a = t * C * E := by
        apply mul_left_cancel₀ hG.ne
        rw [← hza, hzt]
        ac_rfl
      rw [heq, natDegree_mul (mul_ne_zero ht0 hU.ne) hV.ne, natDegree_mul ht0 hU.ne,
        hC, hE] at ha
      omega
  have htm : t ∈ degreeLT F (k - b) := by
    rw [mem_degreeLT, degree_eq_natDegree ht0]
    exact WithBot.coe_lt_coe.mpr ht
  exact (hG.toRep.subset k (mem_polynomialBlock.mpr ⟨t, htm,
    by rw [hzt, mul_assoc]⟩)).1

theorem coprime_blocks_full (hG : Reduced f w s g b B A)
    (hU : Rep f w s u c C H) (hV : Rep f w s v d E K) (hk : 1 ≤ k)
    (hi : Function.Injective (blocks f w (L + 1))) (hL : s + b + c + d + k ≤ L)
    (hBC : IsCoprime B C) (hBE : IsCoprime B E)
    (htop : B.natDegree = b ∨ (C.natDegree = c ∧ E.natDegree = d))
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hv : v ≠ 0) (hDv : v.natDegree ≤ D) :
    (coeffSubspace (D + k) (space f w (s + k)) ⊔ (shiftBlock D k u ⊔ shiftBlock D k v)) ⊓
      shiftBlock D k g ≤ coeffSubspace (D + k) (space f w (s + k)) := by
  apply Submodule.map_le_iff_le_comap.mp
  rw [Submodule.map_inf _ (coefficientPolynomialLinear_injective _), Submodule.map_sup,
    Submodule.map_sup, map_shiftBlock hg hDg, map_shiftBlock hu hDu, map_shiftBlock hv hDv]
  apply le_trans _ (coprime_polynomial_blocks hG hU hV hk hi hL hBC hBE htop)
  exact inf_le_inf (sup_le_sup (Submodule.map_comap_le _ _) le_rfl) le_rfl

theorem coprime_blocks (hG : Reduced f w s g b B A)
    (hU : Rep f w s u c C H) (hV : Rep f w s v d E K) (hk : 1 ≤ k)
    (hi : Function.Injective (blocks f w (L + 1))) (hL : s + b + c + d + k ≤ L)
    (hBC : IsCoprime B C) (hBE : IsCoprime B E)
    (htop : B.natDegree = b)
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hv : v ≠ 0) (hDv : v.natDegree ≤ D) :
    (coeffSubspace (D + k) (space f w (s + k)) ⊔ (shiftBlock D k u ⊔ shiftBlock D k v)) ⊓
      shiftBlock D k g ≤ coeffSubspace (D + k) (space f w (s + k)) :=
  coprime_blocks_full hG hU hV hk hi hL hBC hBE (Or.inl htop) hg hDg hu hDu hv hDv

/-- The unreduced labels from a denominator-clearing step may be used
directly when the directness horizon also covers the reduction. -/
theorem coprime_blocks_of_rep (hG : Rep f w s g b B A)
    (hU : Rep f w s u c C H) (hV : Rep f w s v d E K) (hk : 1 ≤ k)
    (hi : Function.Injective (blocks f w (L + 1))) (hL : s + b + c + d + k ≤ L)
    (hL' : s + 2 * b ≤ L) (hBC : IsCoprime B C) (hBE : IsCoprime B E)
    (htop : B.natDegree = b ∨ (C.natDegree = c ∧ E.natDegree = d))
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hv : v ≠ 0) (hDv : v.natDegree ≤ D) :
    (coeffSubspace (D + k) (space f w (s + k)) ⊔ (shiftBlock D k u ⊔ shiftBlock D k v)) ⊓
      shiftBlock D k g ≤ coeffSubspace (D + k) (space f w (s + k)) := by
  obtain ⟨b', hb, B', A', hr⟩ := hG.reduce
  obtain ⟨a, ha, he, hB, _⟩ := hr.factor hG
    (ShiftDecomposition.injective_mono (by omega) hi)
  have hdiv : B' ∣ B := ⟨a, hB⟩
  refine coprime_blocks_full hr hU hV hk hi (by omega)
    (hBC.of_isCoprime_of_dvd_left hdiv) (hBE.of_isCoprime_of_dvd_left hdiv)
    ?_ hg hDg hu hDu hv hDv
  rcases htop with ht | ht
  · left
    rw [hB, natDegree_mul hr.ne ha] at ht
    have hd := hr.den
    omega
  · exact Or.inr ht

end FunctionFieldLRC.Quadratic.LinearRange

