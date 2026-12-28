import FunctionFieldLRC.Quadratic.MarkCell

/-!
# Multiple hits and the union of marks

A sample of multiplicity n ≥ 2 contributes n incidences, at most twice
its excess n − 1. A sample marked from a fixed centre must give a multiple
hit there, so its union cost is controlled by that centre's incidence count.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Rank Cleaning MarkRow

variable {F : Type*} [Field F] {D k J N : ℕ} {S : Finset F[X]} {g x : F[X]}

/-- The given speed is hit and at least two speeds in the family are hit. -/
def doubleHit (D k : ℕ) (S : Finset F[X]) (f : F[X]) (w : CoeffSpace F (D + k)) : Prop :=
  InKernel D k f w ∧ 2 ≤ coveringMultiplicity D k S w

noncomputable def doubleCount (D k : ℕ) (S : Finset F[X]) (f : F[X]) : ℕ :=
  Nat.card {w // doubleHit D k S f w}

theorem doubleHit_of_pair {w : CoeffSpace F (D + k)}
    (hx : x ∈ S) (hg : g ∈ S) (hne : x ≠ g)
    (hxw : InKernel D k x w) (hgw : InKernel D k g w) : doubleHit D k S g w :=
  ⟨hgw, Finset.one_lt_card_iff.mpr
    ⟨x, g, mem_hits.mpr ⟨hx, hxw⟩, mem_hits.mpr ⟨hg, hgw⟩, hne⟩⟩

variable [Fintype F]

theorem sum_doubleCount_le (D k : ℕ) (S : Finset F[X]) :
    (∑ f ∈ S, doubleCount D k S f) ≤ 2 * totalExcess D k S := by
  classical
  have he : (∑ f ∈ S, doubleCount D k S f) =
      ∑ w : CoeffSpace F (D + k), (S.filter fun f => doubleHit D k S f w).card := by
    simp only [doubleCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [he, totalExcess, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases h : 2 ≤ coveringMultiplicity D k S w
  · have ht : S.filter (fun f => doubleHit D k S f w) ⊆ hits D k S w := by
      intro f hf
      obtain ⟨hf, hw, _⟩ := Finset.mem_filter.mp hf
      exact mem_hits.mpr ⟨hf, hw⟩
    refine (Finset.card_le_card ht).trans ?_
    rw [card_hits]
    omega
  · simp [doubleHit, h]

theorem sum_doubleCount_mul_le (h : Screened D k N S)
    (hq : 10 ^ 40 ≤ Fintype.card F) (hn : Fintype.card F ^ k ≤ N)
    (hN : N ≤ projectiveThreshold (Fintype.card F) k) :
    (∑ f ∈ S, doubleCount D k S f) * Fintype.card F ≤
      10 * S.card * Fintype.card F ^ D := by
  let q := Fintype.card F
  have hsize := near_full_size h.near (by omega)
  have hq' : q ≤ 2 * (q - 1) := by unfold q; omega
  have hprod : (N - q ^ k) * q ≤ 2 * (q ^ k - 1) := by
    refine (Nat.mul_le_mul_left _ hq').trans ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (size_excess_mul_le (by unfold q; omega) hN)
  calc
    _ ≤ 2 * ((N - q ^ k) * q ^ D) * q :=
      Nat.mul_le_mul_right _ ((sum_doubleCount_le D k S).trans
        (Nat.mul_le_mul_left _ h.near.excess))
    _ = 2 * ((N - q ^ k) * q) * q ^ D := by ring
    _ ≤ 2 * (2 * (q ^ k - 1)) * q ^ D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hprod)
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold q; omega)

theorem sum_doubleCount_weighted (h : Screened D k N S)
    (hq : 10 ^ 40 ≤ Fintype.card F) (hn : Fintype.card F ^ k ≤ N)
    (hN : N ≤ projectiveThreshold (Fintype.card F) k) :
    (∑ f ∈ S, doubleCount D k S f * Fintype.card F) ≤
      10 * S.card * Fintype.card F ^ D := by
  rw [← Finset.sum_mul]
  exact sum_doubleCount_mul_le h hq hn hN

open Classical in
theorem mark_union {B : ℝ} {H : F[X] → F[X] → CoeffSpace F (D + k) → Prop}
    (hc : (Fintype.card F : ℝ) * doubleCount D k S g ≤
      B * S.card * (Fintype.card F : ℝ) ^ D / (Fintype.card F : ℝ) ^ k)
    (hh : ∀ x ∈ S, ∀ w, H g x w → doubleHit D k S g w) :
    markWeight (Fintype.card F) D k J *
      mass (fun _ => 1) (fun w => 0 < MarkRow.R S (H g) w) ≤
        B * J / (Fintype.card F : ℝ) * S.card := by
  classical
  have hu : mass (fun _ => 1) (fun w => 0 < MarkRow.R S (H g) w) ≤
      (doubleCount D k S g : ℝ) := by
    rw [mass, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      doubleCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro w hw
    obtain ⟨hw, hpos⟩ := Finset.mem_filter.mp hw
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨hx, hH⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hw, hh x hx w hH⟩
  let q := (Fintype.card F : ℝ)
  have hq : 0 < q := by unfold q; positivity
  calc
    _ ≤ markWeight (Fintype.card F) D k J * (doubleCount D k S g : ℝ) :=
      mul_le_mul_of_nonneg_left hu (by unfold markWeight; positivity)
    _ = (J * q ^ k / (q * q ^ D)) * (q * doubleCount D k S g) := by
      unfold markWeight q
      rw [pow_add, two_mul, pow_add]
      field_simp
    _ ≤ (J * q ^ k / (q * q ^ D)) * (B * S.card * q ^ D / q ^ k) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = B * J / q * S.card := by field_simp

end FunctionFieldLRC.Quadratic.LinearRange
