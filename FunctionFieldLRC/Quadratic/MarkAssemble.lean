import FunctionFieldLRC.Quadratic.MarkSingle
import FunctionFieldLRC.Quadratic.MarkTypical
import FunctionFieldLRC.Quadratic.MarkEvent

/-!
# Assembling the marked transition hypotheses

Only typical centres emit marks, and only towards their typical neighbors.
The single-mark counts and the multiple-hit bound supply the row estimates.
The remaining input is the cost of the discarded pairs.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal MarkRow Transition
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J N : ℕ} {S C G : Finset F[X]}
    {ν : F[X] → ℝ} {b B : ℝ} {f x : F[X]}

open Classical in
def markNeighbors (D k : ℕ) (S C G : Finset F[X]) (ν : F[X] → ℝ) (b : ℝ)
    (f : F[X]) : Finset F[X] :=
  if f ∈ G then S.filter (TypicalNeighbor D k S C ν b f) else ∅

theorem mem_markNeighbors :
    x ∈ markNeighbors D k S C G ν b f ↔ f ∈ G ∧ x ∈ S ∧ TypicalNeighbor D k S C ν b f x := by
  classical
  by_cases hf : f ∈ G <;> simp [markNeighbors, hf]

theorem markWeight_eq {q : ℕ} (hq : 0 < q) (hd : k ≤ D) :
    markWeight q D k J = J / (q : ℝ) ^ (D - k) := by
  rw [markWeight, show D + k = 2 * k + (D - k) by omega, pow_add]
  field_simp

open Classical in
theorem marked_upper (hf : f.natDegree = D) (hx : TypicalNeighbor D k S C ν b f x)
    (hJ : 2 ≤ J) (hjk : J ≤ k) (hd : k ≤ D) (hq : 16 ≤ Fintype.card F) :
    markWeight (Fintype.card F) D k J * mass (fun _ => 1) (marked D k J f x) ≤ 1 := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf; omega
  have hx0 : x ≠ 0 := by
    have h := hx.full
    rintro rfl
    simp at h
    omega
  rw [marked_mass hf (by omega), markWeight_eq Fintype.card_pos hd,
    div_mul_eq_mul_div, div_le_one (by positivity)]
  subst D
  exact_mod_cast single_upper hf0 hx0 hx.full.le hJ hjk (lt_of_not_ge hx.short.1.2) hq

open Classical in
theorem marked_lower (hf : TypicalCenter D k S C ν b f)
    (hx : TypicalNeighbor D k S C ν b f x)
    (hJ : 2 ≤ J) (hjk : J ≤ k) (hd : k ≤ D) (hD : D ≤ Fintype.card F ^ 2)
    (hq : 10 ^ 20 * k ≤ Fintype.card F) :
    1 ≤ 32 * (markWeight (Fintype.card F) D k J *
      mass (fun _ => 1) (marked D k J f x)) := by
  have hf0 : f ≠ 0 := by
    have h := hf.full
    rintro rfl
    simp at h
    omega
  have hx0 : x ≠ 0 := by
    have h := hx.full
    rintro rfl
    simp at h
    omega
  rw [marked_mass hf.full (by omega), markWeight_eq Fintype.card_pos hd,
    div_mul_eq_mul_div, ← mul_div_assoc, one_le_div (by positivity), ← mul_assoc]
  exact_mod_cast (mark_single hf0 hx0 hf.full hx.full (lt_of_not_ge hx.short.1.2)
    hJ hjk hf.linear hf.quadratic hx.linear hx.quadratic hD hq).1

open Classical in
theorem liveMark_mass (T : F[X] → Finset F[X]) (f x : F[X]) :
    mass (fun _ => 1) (liveMark D k J T f x) =
      if x ∈ T f then mass (fun _ => 1) (marked D k J f x) else 0 := by
  classical
  by_cases hx : x ∈ T f <;> simp [mass, liveMark, hx]

open Classical in
private theorem marks_lower (ht : TypicalFamily D k S C G ν b)
    (hJ : 2 ≤ J) (hjk : J ≤ k) (hd : k ≤ D) (hD : D ≤ Fintype.card F ^ 2)
    (hq : 10 ^ 20 * k ≤ Fintype.card F) (hB : 10 ^ 14 ≤ B) (hf : f ∈ G) :
    (S.card : ℝ) ≤ B * (markWeight (Fintype.card F) D k J *
      ∑ x ∈ S, mass (fun _ => 1) (liveMark D k J (markNeighbors D k S C G ν b) f x)) := by
  classical
  let T := markNeighbors D k S C G ν b
  let W := markWeight (Fintype.card F) D k J
  let m := fun x => mass (fun _ => 1) (liveMark D k J T f x)
  have hw : 0 < W := markWeight_pos Fintype.card_pos (by omega)
  have hm (x) : 0 ≤ m x := Finset.sum_nonneg fun _ _ => by split <;> norm_num
  have htS : T f ⊆ S := fun _ hx => (mem_markNeighbors.mp hx).2.1
  have hs : S.card ≤ 20 * (T f).card := by
    unfold T markNeighbors
    rw [if_pos hf]
    exact ht.neighbors_in_family hf
  have hl (x) (hx : x ∈ T f) : (1 : ℝ) ≤ 32 * (W * m x) := by
    unfold m
    rw [liveMark_mass, if_pos hx]
    exact marked_lower (ht.typical f hf) (mem_markNeighbors.mp hx).2.2 hJ hjk hd hD hq
  have he := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.mul_sum] at he
  have huv : (∑ x ∈ T f, m x) ≤ ∑ x ∈ S, m x :=
    Finset.sum_le_sum_of_subset_of_nonneg htS fun x _ _ => hm x
  calc
    _ ≤ 20 * ((T f).card : ℝ) := by exact_mod_cast hs
    _ ≤ 20 * (32 * (W * ∑ x ∈ T f, m x)) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = 640 * (W * ∑ x ∈ T f, m x) := by ring
    _ ≤ B * (W * ∑ x ∈ S, m x) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left huv hw.le)
        (mul_nonneg hw.le (Finset.sum_nonneg fun _ _ => hm _)) (by linarith)

open Classical in
theorem marks_of_waste (h : Screened D k N S) (ht : TypicalFamily D k S C G ν b)
    (hJ : 2 ≤ J) (hjk : J ≤ k) (hd : 2048 * k < D) (hD : D ≤ Fintype.card F ^ 2)
    (hq : 10 ^ 20 * k ≤ Fintype.card F) (hB : 10 ^ 14 ≤ B)
    (hw : ∀ f ∈ G, markWeight (Fintype.card F) D k J *
      pairWaste S (liveMark D k J (markNeighbors D k S C G ν b) f) (keepMark k J f) ≤
        B * (1 + (D : ℝ) / (Fintype.card F : ℝ)) * S.card) :
    Marks B b D k J S G (liveMark D k J (markNeighbors D k S C G ν b)) (keepMark k J) := by
  classical
  have hc : G ⊆ S := ht.centers.trans ht.core
  have h0 : ∀ v ∈ S, v ≠ 0 := fun v hv => (h.near.degree v hv).1
  have hp : 0 < D := by omega
  refine ⟨hc, ?_, keepMark_symm k J, ?_, ?_, ?_, ?_, ?_, ?_, hw⟩
  · have hs : (S.card : ℝ) ≤ 100000 * G.card := by exact_mod_cast ht.many
    exact hs.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro f hf x hx w hfx
    obtain ⟨hg, _, hn⟩ := mem_markNeighbors.mp hfx.1
    obtain ⟨hxw, hfw⟩ := marked_hits (ht.typical f hg).full hp hfx.2
    refine ⟨hxw, hfw, ?_⟩
    rw [pairHeight_comm (h0 x hx) (h0 f hf)]
    have := hn.short.1.2
    omega
  · intro f hf x hx y hy w hfx hfy hxy
    have hg := (mem_markNeighbors.mp hfx.1).1
    obtain ⟨_, hxz, hyz, _⟩ := marked_both (ht.typical f hg).full hp hfx.2 hfy.2
    by_contra hn
    exact (h.distinct x hx y hy hn).ne' (mark_separated (h0 f hf) hxz.2 hyz.2 hxy)
  · intro f _ x _ y _ w _ hy hr
    exact ⟨edge_valid_of_related hr.1, hr.2.1, (mem_markNeighbors.mp hy.1).2.2.light⟩
  · intro f _ x _
    rw [liveMark_mass]
    split
    · rename_i hx
      obtain ⟨hg, _, hn⟩ := mem_markNeighbors.mp hx
      exact marked_upper (ht.typical f hg).full hn hJ hjk (by omega) (by omega)
    · simp
  · intro f hf
    exact marks_lower ht hJ hjk (by omega) hD hq hB hf
  · intro f hf
    refine mark_union (g := f) (H := liveMark D k J (markNeighbors D k S C G ν b)) ?_ ?_
    · exact (ht.typical f hf).double.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity))
          (by positivity)) (by positivity))
    · intro x hx w hfx
      obtain ⟨hxw, hfw⟩ := marked_hits (ht.typical f hf).full hp hfx.2
      refine doubleHit_of_pair hx (hc hf) ?_ hxw hfw
      have hfar := (mem_markNeighbors.mp hfx.1).2.2.short.1.2
      intro hxf
      subst f
      have hn := h0 x hx
      have he := center_add_pairHeight hn hn le_rfl
      have hl := natDegree_le_of_dvd (dvd_center.mpr ⟨dvd_refl x, dvd_refl x⟩)
        (center_ne hn x)
      omega

end
end FunctionFieldLRC.Quadratic.LinearRange
