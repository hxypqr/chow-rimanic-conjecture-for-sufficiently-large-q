import FunctionFieldLRC.Quadratic.MarkDensity
import FunctionFieldLRC.Quadratic.DescentKernel

/-! # From marks and pair counts to the transition kernel -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Slope MarkRow
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J : ℕ} {S U : Finset F[X]}
    {x g : F[X]} {t : ℝ} {H : F[X] → CoeffSpace F (D + k) → Prop}
    {L : F[X] → F[X] → Prop}

universe u

open Classical in
structure Marks (B b : ℝ) (D k J : ℕ) (S G : Finset F[X])
    (H : F[X] → F[X] → CoeffSpace F (D + k) → Prop)
    (L : F[X] → F[X] → F[X] → Prop) : Prop where
  centers : G ⊆ S
  many : (S.card : ℝ) ≤ B * G.card
  symm : ∀ g x y, L g x y ↔ L g y x
  hit : ∀ g ∈ S, ∀ x ∈ S, ∀ w, H g x w →
    InKernel D k x w ∧ InKernel D k g w ∧ 2 * k ≤ pairHeight x g
  sep : ∀ g ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ w, H g x w → H g y w → pairHeight x y ≤ k → x = y
  rel : ∀ g ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ w, H g x w → H g y w → L g x y →
    (edge k x g y).Valid k x g y ∧ J ≤ (edge k x g y).j ∧ primeWeight (b ^ 4) y ≤ 1
  upper : ∀ g ∈ S, ∀ x ∈ S, markWeight (Fintype.card F) D k J *
    mass (fun _ => 1) (H g x) ≤ 1
  lower : ∀ g ∈ G, (S.card : ℝ) ≤ B * (markWeight (Fintype.card F) D k J *
    ∑ x ∈ S, mass (fun _ => 1) (H g x))
  union : ∀ g ∈ G, markWeight (Fintype.card F) D k J *
    mass (fun _ => 1) (fun w => 0 < MarkRow.R S (H g) w) ≤
      B * J / (Fintype.card F : ℝ) * S.card
  waste : ∀ g ∈ G, markWeight (Fintype.card F) D k J * pairWaste S (H g) (L g) ≤
    B * (1 + (D : ℝ) / Fintype.card F) * S.card

private theorem marks_total {α : Type*} {S G : Finset α} {B : ℝ} {A : ℕ}
    (hB : 1 ≤ B) (hA : 16 * B ^ 4 ≤ (A : ℝ))
    (hG : G ⊆ S) (hm : (S.card : ℝ) ≤ B * G.card) (P : α → α → α → ℝ)
    (h0 : ∀ x ∈ S, ∀ g ∈ S, ∀ y ∈ S, 0 ≤ P x g y)
    (h : ∀ g ∈ G, (S.card : ℝ) ≤ 2 * B * (∑ x ∈ S, ∑ y ∈ S, P x g y)) :
    1 / (A : ℝ) * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, ∑ g ∈ S, ∑ y ∈ S, P x g y := by
  have hb := zero_lt_one.trans_le hB
  have hA' : 0 < (A : ℝ) := lt_of_lt_of_le (by positivity) hA
  have hA2 : 2 * B ^ 2 ≤ (A : ℝ) := by
    have := pow_le_pow_right₀ hB (by decide : (2 : ℕ) ≤ 4)
    nlinarith
  have he := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at he
  rw [one_div, inv_mul_le_iff₀ hA', Finset.sum_comm]
  calc
    _ ≤ B * ((G.card : ℝ) * S.card) := by
      rw [← mul_assoc, sq]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ B * _ := mul_le_mul_of_nonneg_left he hb.le
    _ = 2 * B ^ 2 * (∑ g ∈ G, ∑ x ∈ S, ∑ y ∈ S, P x g y) := by ring
    _ ≤ _ := by
      have hpo (g) (hg : g ∈ S) : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, P x g y :=
        Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => h0 x hx g hg y hy
      exact mul_le_mul hA2 (Finset.sum_le_sum_of_subset_of_nonneg hG (fun g hg _ => hpo g hg))
        (Finset.sum_nonneg fun g hg => hpo g (hG hg)) hA'.le

theorem kernel_of_marks {B b : ℝ} {A : ℕ} {G : Finset F[X]}
    {H : F[X] → F[X] → CoeffSpace F (D + k) → Prop} {L : F[X] → F[X] → F[X] → Prop}
    (hB : 1 ≤ B) (hA : 16 * B ^ 4 ≤ (A : ℝ))
    (hj : 2 ≤ J) (hjq : J ≤ Fintype.card F) (hbig : 128 ≤ J ∨ J = k)
    (hr : A * J * (Fintype.card F + D) ≤ Fintype.card F ^ 2)
    (hb : 2 ≤ b) (hbq : b ^ 64 = (Fintype.card F : ℝ))
    (hd : FamilyInDegree D S) (hm : Marks B b D k J S G H L) :
    ∃ P, Kernel A k J S b P := by
  classical
  let t := markCut B D (Fintype.card F)
  let P (x g y : F[X]) := markEntry S J t (H g) (L g) x y
  have ht : 1 ≤ t := markCut_one hB ..
  have hw := markWeight_pos (D := D) (k := k) Fintype.card_pos (by omega : 0 < J)
    (q := Fintype.card F)
  have h0 (x) (_hx : x ∈ S) (g) (_hg : g ∈ S) (y) (_hy : y ∈ S) : 0 ≤ P x g y :=
    MarkRow.nonneg (μ := fun _ => 1) (fun _ => by norm_num) hw
  have hrow (x) (hx : x ∈ S) (g) (hg : g ∈ S) : ∑ y ∈ S, P x g y ≤ 1 :=
    (MarkRow.row (μ := fun _ => 1) (fun _ => by norm_num) hw (zero_lt_one.trans_le ht)).trans
      (hm.upper g hg x hx)
  have hv (x) (hx : x ∈ S) (g) (hg : g ∈ S) (y) (hy : y ∈ S) (hp : 0 < P x g y) :
      (edge k x g y).Valid k x g y ∧ J ≤ (edge k x g y).j ∧ primeWeight (b ^ 4) y ≤ 1 := by
    obtain ⟨w,hxw,hyw,hl,_⟩ := MarkRow.positive hp
    exact hm.rel g hg x hx y hy w hxw hyw hl
  have hs : EdgeSupport S P k := fun x hx g hg y hy hp => (hv x hx g hg y hy hp).1
  have hn := marks_total hB hA hm.centers hm.many P h0 (fun g hg =>
    mark_density (by omega) hB hA hr (hm.lower g hg) (hm.union g hg) (hm.waste g hg))
  refine ⟨P, h0, hrow, fun _ _ g _ _ _ => MarkRow.symm (hm.symm g), hn, hs,
    fun x hx g hg y hy hp => (hv x hx g hg y hy hp).2.1, ?_⟩
  rcases hbig with hJ | hJ
  · refine mark_slope hb hbq hJ hs (fun x hx g hg y hy hp =>
      ⟨(hv x hx g hg y hy hp).2.1, (hd y hy).1, (hv x hx g hg y hy hp).2.2⟩) ?_
    intro x hx g hg U hU hp hsl j c hc
    exact mark_cell hd hx hg (by omega) hjq ht (hm.hit g hg) (hm.sep g hg) hU hp
      (fun y hy => hs x hx g hg y (hU hy) (hp y hy)) hsl hc
  · intro x hx g hg U hU hp _
    have he : U = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      exact (hs x hx g hg y (hU hy) (hp y hy)).lt.not_ge
        (hJ.ge.trans (hv x hx g hg y (hU hy) (hp y hy)).2.1)
    rw [he, Finset.sum_empty]
    have : 0 < b := by linarith
    positivity

/-- The unproved marking estimates needed from Sections 7 and 8. -/
def MarkingStep (A : ℕ) : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F] (k d N J : ℕ) (S : Finset F[X]) (b : ℝ),
    2 ≤ k → 2048 * k < d → d ≤ 2000000 * k ^ 2 →
    10 ^ 40 ≤ Fintype.card F → A * k ≤ Fintype.card F →
    Fintype.card F ^ k ≤ N → N < projectiveThreshold (Fintype.card F) k →
    Screened d k N S → shortEdges (10 ^ 48) d k S → shortCore (10 ^ 48) d k S →
    2 ≤ J → J ≤ k → (128 ≤ J ∨ J = k) →
    A * J * (Fintype.card F + d) ≤ Fintype.card F ^ 2 →
    2 ≤ b → b ^ 64 = (Fintype.card F : ℝ) →
    ∃ B : ℝ, 1 ≤ B ∧ 16 * B ^ 4 ≤ (A : ℝ) ∧
      ∃ G H L, Marks B b d k J S G H L

theorem kernel_step_of_marking {A : ℕ} (hA : 1 ≤ A) (h : MarkingStep.{u} A) :
    KernelStep.{u} A := by
  intro F _ _ k d N J S b h1 h2 h3 h4 h5 h6 h7 hs he hc hj hjk hb hr hb2 hbq
  obtain ⟨B,hB,hba,G,H,L,hm⟩ := h F k d N J S b h1 h2 h3 h4 h5 h6 h7 hs he hc
    hj hjk hb hr hb2 hbq
  exact kernel_of_marks hB hba hj (hjk.trans ((Nat.le_mul_of_pos_left k hA).trans h5))
    hb hr hb2 hbq hs.near.degree hm

theorem linear_of_marking {A : ℕ} (hA : 1 ≤ A) (h : MarkingStep.{u} A) :
    LinearThreshold.{u} :=
  linear_of_kernel hA (kernel_step_of_marking hA h)

theorem slope_of_marking {A : ℕ} (hA : 1 ≤ A) (h : MarkingStep.{u} A) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ),
      1 ≤ k → (k : ℝ) ≤ c * (Fintype.card F : ℝ) →
        coveringNumber F k = projectiveThreshold (Fintype.card F) k :=
  linear_iff_real_slope.mp (linear_of_marking hA h)

end
end FunctionFieldLRC.Quadratic.LinearRange
