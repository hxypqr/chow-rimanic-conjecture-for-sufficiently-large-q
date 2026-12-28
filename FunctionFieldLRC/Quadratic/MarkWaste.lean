import FunctionFieldLRC.Quadratic.MarkEvent

/-!
# All discarded pairs apart from the small positive relations

Only pairs which really have a simultaneous mark are charged to the
small-relation sum. Zero degree uses the short-line bound.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Removal MarkRow
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J : ℕ} {S G Y : Finset F[X]}
    {x y f : F[X]} {w : CoeffSpace F (D + k)}

def lowPair (k J : ℕ) (f x y : F[X]) : Prop :=
  x ≠ y ∧ related k x f y ∧ 0 < (edge k x f y).j ∧ (edge k x f y).j < J ∧
    Nonempty (jointMarks f x y k J)

open Classical in
def lowCharge (k J : ℕ) (f x y : F[X]) : ℝ :=
  if lowPair k J f x y then 1 / (Fintype.card F : ℝ) ^ (edge k x f y).j else 0

def zeroPair (k : ℕ) (f x y : F[X]) : Prop :=
  related k x f y ∧ (edge k x f y).j = 0

theorem lowCharge_nonneg (k J : ℕ) (f x y : F[X]) : 0 ≤ lowCharge k J f x y := by
  unfold lowCharge
  split <;> positivity

private theorem unrelated_cost {q n : ℕ} (hq : 0 < q)
    (h : J * q ^ (3 * k) * n ≤ 512 * q ^ (D + k)) :
    markWeight q D k J * (n : ℝ) ≤ 512 / (q : ℝ) ^ k := by
  have h' : (J : ℝ) * (q : ℝ) ^ (3 * k) * n ≤ 512 * (q : ℝ) ^ (D + k) := by
    exact_mod_cast h
  rw [markWeight, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show 3 * k = 2*k+k by omega,pow_add] at h'
  linarith only [h']

private theorem low_cost {q n j : ℕ} (hq : 0 < q) (hd : k ≤ D)
    (h : J * n * q ^ j ≤ q ^ (D - k)) :
    markWeight q D k J * (n : ℝ) ≤ 1 / (q : ℝ) ^ j := by
  have h' : (J : ℝ) * n * (q : ℝ) ^ j ≤ (q : ℝ) ^ (D - k) := by exact_mod_cast h
  rw [markWeight,div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ = ((J : ℝ) * n * (q : ℝ) ^ j) * (q : ℝ) ^ (2*k) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (q : ℝ) ^ (2*k))).trans
      (by rw [← pow_add,show D - k+2*k = D + k by omega])

open Classical in
theorem marked_cost (hJ : 2 ≤ J) (hjk : J ≤ k) (hkq : k ≤ Fintype.card F)
    (hq : 64 ≤ Fintype.card F) (hD : k ≤ D) (hd : FamilyInDegree D S) (hs : Separated S)
    (hf : f ∈ S) (hfull : f.natDegree = D)
    (hx : x ∈ S) (hy : y ∈ S)
    (hfx : 3 * k < pairHeight f x) (hfy : 3 * k < pairHeight f y)
    (hu : markWeight (Fintype.card F) D k J * mass (fun _ => 1) (marked D k J f x) ≤ 1) :
    markWeight (Fintype.card F) D k J *
      (if keepMark k J f x y then 0 else mass (fun _ => 1)
        (fun w => marked D k J f x w ∧ marked D k J f y w)) ≤
      (if x = y then 1 else 0) + (if zeroPair k f x y then 1 else 0) +
        512 / (Fintype.card F : ℝ) ^ k + lowCharge k J f x y := by
  classical
  have h₀ : (0 : ℝ) ≤ if x = y then 1 else 0 := by split <;> norm_num
  have h₁ : (0 : ℝ) ≤ if zeroPair k f x y then 1 else 0 := by split <;> norm_num
  have h₂ := lowCharge_nonneg k J f x y
  have h₃ : (0 : ℝ) ≤ 512 / (Fintype.card F : ℝ) ^ k := by positivity
  split
  · rw [mul_zero]; linarith
  rename_i hnot
  have hlim : markWeight (Fintype.card F) D k J * mass (fun _ => 1)
      (fun w => marked D k J f x w ∧ marked D k J f y w) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by unfold markWeight; positivity)) hu
    unfold mass
    apply Finset.sum_le_sum
    intro w _
    by_cases ha : marked D k J f x w <;> simp [ha]
    split <;> norm_num
  by_cases he : x = y
  · rw [if_pos he]; linarith
  by_cases hz : zeroPair k f x y
  · rw [if_pos hz]; linarith
  rw [marked_joint hfull (by omega)]
  by_cases hn : Nonempty (jointMarks f x y k J)
  case neg =>
    haveI : IsEmpty (jointMarks f x y k J) := not_nonempty_iff.mp hn
    have hzero : Nat.card (jointMarks f x y k J) = 0 := by simp
    rw [hzero, Nat.cast_zero, mul_zero]
    linarith
  by_cases hrel : related k x f y
  · have hlt : (edge k x f y).j < J := by
      by_contra! hge
      refine hnot ⟨hrel,hge,related_flip hrel,?_⟩
      rw [← mark_edge_symm hd hx hf hy hrel (by
        rw [pairHeight_comm (hd x hx).1 (hd f hf).1]; omega)]
      exact hge
    have hpos : 0 < (edge k x f y).j := Nat.pos_of_ne_zero fun h => hz ⟨hrel,h⟩
    have hc := mark_count_low (hd f hf).1 hJ hjk (by omega) hfx (edge_valid_of_related hrel) hlt
    rw [hfull] at hc
    have hl := low_cost Fintype.card_pos hD hc
    unfold lowCharge
    rw [if_pos (show lowPair k J f x y from ⟨he,hrel,hpos,hlt,hn⟩)]
    exact hl.trans (le_add_of_nonneg_left (by linarith))
  · have hc := mark_joint_unrelated hq hJ hjk hkq hfx hfy (hs x hx y hy he) hrel
    change J * _ * Nat.card (jointMarks f x y k J) ≤ 512 * Fintype.card F ^ (f.natDegree + k) at hc
    rw [hfull] at hc
    exact (unrelated_cost Fintype.card_pos hc).trans (by linarith)

open Classical in
theorem live_waste (T : F[X] → Finset F[X]) (hT : T f ⊆ S) (D k J : ℕ) :
    pairWaste S (liveMark D k J T f) (keepMark k J f) =
      pairWaste (T f) (marked D k J f) (keepMark k J f) := by
  classical
  unfold pairWaste
  rw [← Finset.sum_subset hT (f := fun x => ∑ y ∈ S,
    if keepMark k J f x y then 0 else mass (fun _ => 1)
      (fun w => liveMark D k J T f x w ∧ liveMark D k J T f y w)) (by
        intro x _ hx
        simp [mass,liveMark,hx])]
  refine Finset.sum_congr rfl fun x hx => ?_
  have ht : ∀ y ∈ S, y ∉ T f →
      (if keepMark k J f x y then 0 else mass (fun _ => 1)
        (fun w => liveMark D k J T f x w ∧ liveMark D k J T f y w)) = 0 := by
    intro y _ hy
    simp [mass,liveMark,hy]
  rw [← Finset.sum_subset hT ht]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [mass,liveMark,hx,hy,true_and]

open Classical in
theorem mark_waste_sum (hJ : 2 ≤ J) (hjk : J ≤ k) (hkq : k ≤ Fintype.card F)
    (hq : 64 ≤ Fintype.card F) (hD : k ≤ D) (hd : FamilyInDegree D S) (hs : Separated S)
    (hf : f ∈ S) (hfull : f.natDegree = D) (hY : Y ⊆ S)
    (hn : S.card ≤ 2 * Fintype.card F ^ k)
    (ht : ∀ x ∈ Y, shortEdge (10 ^ 48) D k S f x)
    (hu : ∀ x ∈ Y, markWeight (Fintype.card F) D k J *
      mass (fun _ => 1) (marked D k J f x) ≤ 1) :
    markWeight (Fintype.card F) D k J * pairWaste Y (marked D k J f) (keepMark k J f) ≤
      10 ^ 51 * (S.card : ℝ) + ∑ x ∈ Y, ∑ y ∈ Y, lowCharge k J f x y := by
  classical
  have hfar (x) (hx : x ∈ Y) := lt_of_not_ge (ht x hx).1.2
  have hcard : (Y.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hY
  have hval : (Y.card : ℝ) * (512 / (Fintype.card F : ℝ) ^ k) ≤ 1024 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : (S.card : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ k := by exact_mod_cast hn
    linarith
  rw [pairWaste,Finset.mul_sum]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hcard
    (by positivity : (0 : ℝ) ≤ 10 ^ 51)) le_rfl)
  rw [mul_comm (10 ^ 51 : ℝ), ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun y hy => marked_cost hJ hjk hkq hq hD hd hs hf hfull
    (hY hx) (hY hy) (hfar x hx) (hfar y hy) (hu x hx)).trans ?_
  have hne : x ≠ f := by
    intro he
    subst x
    have hh := (ht f hx).1.2
    have h := height_add_center (hd f hf).1 (hd f hf).1
    have h' := natDegree_le_of_dvd
      (dvd_center.mpr ⟨dvd_refl f,dvd_refl f⟩) (center_ne (hd f hf).1 f)
    omega
  have hz := mark_zero_count hs hd hne
    ((Finset.filter_subset (zeroPair k f x) Y).trans hY) (fun _ hy => (Finset.mem_filter.mp hy).2)
  rw [slopes_card_comm] at hz
  have hz' : (((Y.filter (zeroPair k f x)).card) : ℝ) ≤ 32 * 10 ^ 48 := by
    exact_mod_cast hz.trans (ht x hx).2.le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter]
  have hei : (Y.filter fun a => x = a) = {x} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun he => he.2.symm, fun he => ⟨he.symm ▸ hx,he.symm⟩⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hei,
    Finset.card_singleton, Nat.cast_one]
  linarith

end
end FunctionFieldLRC.Quadratic.LinearRange
