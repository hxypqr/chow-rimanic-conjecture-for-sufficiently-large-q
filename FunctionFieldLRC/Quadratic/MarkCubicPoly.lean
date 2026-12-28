import FunctionFieldLRC.Quadratic.MarkCubicLines

/-!
# Weighted incidences of cubic polynomial congruences

Split off the leading coordinate of a polynomial of degree at most
three. Two points in the same residue class modulo a monic cubic
differ by a scalar multiple of that cubic. Thus each such class gives
an affine line, and the three lower coefficients of the modulus
determine the line direction uniquely.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F α : Type*} [Field F] {r g h : F[X]}

private def cubicDir (g : F[X]) : Fin 3 → F := fun j => g.coeff j.val

private def cubicPoint (g : F[X]) : F × (Fin 3 → F) := (g.coeff 3, cubicDir g)

private theorem cubic_inj (hg : g.natDegree ≤ 3) (hh : h.natDegree ≤ 3)
    (he : cubicPoint g = cubicPoint h) : g = h := by
  ext n
  rcases lt_trichotomy n 3 with hn | hn | hn
  · exact congrFun (congrArg Prod.snd he) ⟨n, hn⟩
  · subst n
    exact congrArg Prod.fst he
  · rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt hn),
      coeff_eq_zero_of_natDegree_lt (hh.trans_lt hn)]

private theorem cubic_top (hm : r.Monic) (hd : r.natDegree = 3) :
    r.coeff 3 = 1 := by
  rw [← hd, coeff_natDegree]
  exact hm

private theorem cubic_diff (hm : r.Monic) (hd : r.natDegree = 3)
    (hg : g.natDegree ≤ 3) (hh : h.natDegree ≤ 3) (hr : r ∣ g - h) (j : ℕ) :
    g.coeff j - h.coeff j = (g.coeff 3 - h.coeff 3) * r.coeff j := by
  obtain ⟨z, hz⟩ := hr
  have ht : z.natDegree = 0 := by
    by_cases hz0 : z = 0
    · simp [hz0]
    have he := (natDegree_sub_le g h).trans (max_le hg hh)
    rw [hz, natDegree_mul hm.ne_zero hz0, hd] at he
    omega
  rw [← coeff_sub, ← coeff_sub, hz, eq_C_of_natDegree_eq_zero ht,
    coeff_mul_C, coeff_mul_C, cubic_top hm hd, one_mul, mul_comm]

variable {Y : Finset α} {V : α → F[X]} {R : Finset F[X]} {Inc : F[X] → α → Prop}

private theorem cubic_basepoint (hv : ∀ y ∈ Y, (V y).natDegree ≤ 3)
    (hr : ∀ r ∈ R, r.Monic ∧ Irreducible r ∧ r.natDegree = 3)
    (hi : ∀ r ∈ R, ∀ y ∈ Y, ∀ z ∈ Y, Inc r y → Inc r z → r ∣ V y - V z) (r : F[X]) :
    ∃ a : Fin 3 → F, r ∈ R → ∀ y ∈ Y, Inc r y →
      cubicDir (V y) = fun j => a j + (V y).coeff 3 * cubicDir r j := by
  by_cases h : ∃ z ∈ Y, Inc r z
  · obtain ⟨z, hz, hiz⟩ := h
    refine ⟨fun j => (V z).coeff j.val - (V z).coeff 3 * cubicDir r j, ?_⟩
    intro hR y hy hiy
    obtain ⟨hm, _, hd⟩ := hr r hR
    funext j
    have hdiff := cubic_diff hm hd (hv y hy) (hv z hz) (hi r hR y hy z hz hiy hiz) j.val
    unfold cubicDir
    linear_combination hdiff
  · exact ⟨0, fun _ y hy hiy => (h ⟨y, hy, hiy⟩).elim⟩

theorem mark_cubic_poly [Fintype F] [∀ r y, Decidable (Inc r y)]
    {p : F[X] → ℝ} {u : α → ℝ}
    (hinj : Set.InjOn V (Y : Set α)) (hv : ∀ y ∈ Y, (V y).natDegree ≤ 3)
    (hr : ∀ r ∈ R, r.Monic ∧ Irreducible r ∧ r.natDegree = 3)
    (hp : ∀ r ∈ R, 0 ≤ p r)
    (hi : ∀ r ∈ R, ∀ y ∈ Y, ∀ z ∈ Y, Inc r y → Inc r z → r ∣ V y - V z)
    (hu : ∀ y ∈ Y, (∑ r ∈ R, (p r) ^ 2) ≤ u y ∧ 0 < u y ∧
      u y / 2 ≤ ∑ r ∈ R, if Inc r y then p r else 0) :
    (∑ y ∈ Y, u y) ^ 3 ≤ 10 ^ 30 * (Fintype.card F : ℝ) ^ 3 * (∑ r ∈ R, p r) ^ 2 := by
  classical
  let φ (y : α) := cubicPoint (V y)
  have hφ : Set.InjOn φ (Y : Set α) := by
    intro y hy z hz he
    exact hinj hy hz (cubic_inj (hv y hy) (hv z hz) he)
  have hd : Set.InjOn cubicDir (R : Set F[X]) := by
    intro r hR s hS he
    obtain ⟨hm, _, hdeg⟩ := hr r hR
    obtain ⟨hm', _, hdeg'⟩ := hr s hS
    exact cubic_inj hdeg.le hdeg'.le
      (Prod.ext ((cubic_top hm hdeg).trans (cubic_top hm' hdeg').symm) he)
  choose a ha using cubic_basepoint hv hr hi
  let w (x : F × (Fin 3 → F)) :=
    if h : ∃ y ∈ Y, φ y = x then u h.choose else 0
  have hw (y) (hy : y ∈ Y) : w (φ y) = u y := by
    have h : ∃ z ∈ Y, φ z = φ y := ⟨y, hy, rfl⟩
    rw [show w (φ y) = u h.choose from dif_pos h]
    exact congrArg u (hφ h.choose_spec.1 hy h.choose_spec.2)
  have he : (∑ x ∈ Y.image φ, w x) = ∑ y ∈ Y, u y := by
    rw [Finset.sum_image hφ]
    exact Finset.sum_congr rfl hw
  rw [← he]
  apply mark_cubic_lines (Y.image φ) R a cubicDir p w hd hp
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  rw [hw y hy]
  refine ⟨(hu y hy).1, (hu y hy).2.1, (hu y hy).2.2.trans ?_⟩
  refine Finset.sum_le_sum fun r hR => ?_
  by_cases h : Inc r y
  · have hline : (φ y).2 = fun j => a r j + (φ y).1 * cubicDir r j := ha r hR y hy h
    rw [if_pos h, if_pos hline]
  · rw [if_neg h]
    split
    · exact hp r hR
    · exact le_rfl

end FunctionFieldLRC.Quadratic.LinearRange
