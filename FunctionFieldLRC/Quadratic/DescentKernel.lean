import FunctionFieldLRC.Quadratic.SecantShort
import FunctionFieldLRC.Quadratic.DescentCost
import FunctionFieldLRC.Quadratic.DescentWeighted
import FunctionFieldLRC.Quadratic.DescentLift

/-!
# From a symmetric transition on a screened image to the linear threshold

At the terminal scale J = k, support forces all entries to vanish.
At a smaller scale the walk recompresses the cover.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial
universe u

variable {F : Type*} [Field F] [Fintype F] {A k J d D N : ℕ} {S : Finset F[X]}

structure Kernel (A k J : ℕ) (S : Finset F[X]) (b : ℝ)
    (P : F[X] → F[X] → F[X] → ℝ) : Prop where
  nonneg : ∀ x ∈ S, ∀ g ∈ S, ∀ y ∈ S, 0 ≤ P x g y
  row : ∀ x ∈ S, ∀ g ∈ S, ∑ y ∈ S, P x g y ≤ 1
  symm : ∀ x ∈ S, ∀ g ∈ S, ∀ y ∈ S, P x g y = P y g x
  mass : 1 / (A : ℝ) * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, ∑ g ∈ S, ∑ y ∈ S, P x g y
  support : EdgeSupport S P k
  degree : ∀ x ∈ S, ∀ g ∈ S, ∀ y ∈ S, 0 < P x g y → J ≤ (edge k x g y).j
  slope : WeightedSlopeBound S P k b (b ^ J)⁻¹

omit [Fintype F] in
theorem Kernel.scale_lt {b : ℝ} {P : F[X] → F[X] → F[X] → ℝ}
    (h : Kernel A k J S b P) (ha : 1 ≤ A) (hn : 0 < S.card) : J < k := by
  by_contra! hj
  have hp : 0 < 1 / (A : ℝ) * (S.card : ℝ) ^ 2 := by positivity
  apply (hp.trans_le h.mass).not_ge
  exact Finset.sum_nonpos fun x hx => Finset.sum_nonpos fun g hg =>
    Finset.sum_nonpos fun y hy => le_of_not_gt fun ht =>
      (h.support x hx g hg y hy ht).lt.not_ge (hj.trans (h.degree x hx g hg y hy ht))

/-- The remaining transition construction, entirely on a near cover. -/
def KernelStep (A : ℕ) : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F] (k d N J : ℕ) (S : Finset F[X]) (b : ℝ),
    2 ≤ k → 2048 * k < d → d ≤ 2000000 * k ^ 2 →
    10 ^ 40 ≤ Fintype.card F → A * k ≤ Fintype.card F →
    Fintype.card F ^ k ≤ N → N < projectiveThreshold (Fintype.card F) k →
    Screened d k N S → shortEdges (10 ^ 48) d k S → shortCore (10 ^ 48) d k S →
    2 ≤ J → J ≤ k → (128 ≤ J ∨ J = k) →
    A * J * (Fintype.card F + d) ≤ Fintype.card F ^ 2 →
    2 ≤ b → b ^ 64 = (Fintype.card F : ℝ) →
    ∃ P, Kernel A k J S b P

private theorem scale_degree {q : ℕ} (hq : 1 ≤ q) (hl : 4 * A * k ≤ q)
    (hj : J ≤ k) (h : q ^ 2 ≤ 2 * A * J * (q + d)) : q ≤ d := by
  by_contra! hd
  have hpos : 0 < 2 * A * J := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h
    exact (show 0 < q ^ 2 by positivity).not_ge h
  apply h.not_gt
  calc
    _ < 2 * A * J * (q + q) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
    _ = 4 * A * J * q := by ring
    _ ≤ q ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hj).trans hl)

def kernelCost (A : ℕ) := 10 ^ 12 * A + (8 * A) ^ 516

theorem descent_of_kernel (ha : 1 ≤ A) (h : KernelStep.{u} A) :
    DescentStep.{u} (kernelCost A) := by
  classical
  intro F _ _ k D d S hq hlin hlarge hd
  let q := Fintype.card F
  have hk := hd.order
  have hC : 10 ^ 12 * A ≤ kernelCost A := Nat.le_add_right ..
  have hC1 : 1 ≤ kernelCost A := by omega
  have hs : kernelCost A * k ≤ q :=
    (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_left _ (by omega : 0 < 4 * kernelCost A))).trans
      hlarge
  have hl : 10 ^ 12 * A * k ≤ q := (Nat.mul_le_mul_right k hC).trans hs
  rw [mul_assoc] at hl
  have hq1 : 1 ≤ q := by omega
  have hkq : k ≤ q := by omega
  have ht : (8 * A) ^ 516 ≤ q :=
    (Nat.le_add_left _ _).trans
      ((Nat.le_mul_of_pos_right (kernelCost A) (by omega : 0 < k)).trans hs)
  have hr := descent_room (A := A) (B := 128) (by omega) hkq hd.upper
    (by rw [mul_right_comm _ A, mul_assoc]; omega)
  have hr' := (Nat.mul_le_mul_right (q + d)
    (Nat.mul_le_mul_left A (min_le_right k 128))).trans hr
  obtain ⟨J,hj,hlj,hjk,hroom⟩ := descent_scale (by omega) (min_le_left _ _) hr'
  obtain ⟨I,τ,hI,hi,hp,hscr,he,hcore⟩ :=
    screened_short hd hq hlin (le_refl (10 ^ 48))
  obtain ⟨b,hb,hbq⟩ := descent_base hq1
  have hb2 : 2 ≤ b := by
    by_contra! hb'
    have hpow := (pow_lt_pow_left₀ hb' (by linarith) (by decide : (64 : ℕ) ≠ 0))
    rw [hbq] at hpow
    exact (show (2 : ℝ) ^ 64 ≤ (q : ℝ) by exact_mod_cast (show 2 ^ 64 ≤ q by omega)).not_gt hpow
  obtain ⟨P,hP⟩ := h F k d S.card J (I.image τ) b hk hd.lower hd.upper hq (by omega)
    hd.original.large.le hd.original.small hscr he hcore (by omega) hjk (by omega) hroom hb2 hbq
  have hn : 0 < (I.image τ).card := by
    have := near_full_size hscr.near (by omega)
    have := hd.original.large
    omega
  have hlt := hP.scale_lt ha hn
  have hlow := scale_degree hq1 (by rw [mul_assoc]; omega : 4 * A * k ≤ q)
    hjk (hj.resolve_left hlt.ne)
  refine ⟨hlow.trans (Nat.le_mul_of_pos_left d hC1), ?_⟩
  obtain ⟨l,_,hl₁,hl₂,hcost⟩ := descent_cost (A := 2 * A) (by omega) hk hq1 (by omega) hjk hj
  have hsize := hscr.near.card.trans
    (hd.original.small.le.trans (threshold_le_twice (by omega) k))
  obtain ⟨v,hv,hvs,hcap⟩ := descent_weighted hk (by omega) hjk hl₁ hl₂
    (by omega) hkq ha ht hscr.near.degree hn hsize hb hbq
    hP.nonneg hP.row hP.symm hP.mass hP.support hP.slope
  obtain ⟨e,he,hm⟩ := descent_lift hd.original hk hI hi hp hscr ha
    (by rw [mul_assoc]; omega) v hvs hcap
  exact ⟨e,hm,(hcost e (he.trans (Nat.mul_le_mul_right k
    (Nat.mul_le_mul_left _ (by omega))))).trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem linear_of_kernel (ha : 1 ≤ A) (h : KernelStep.{u} A) : LinearThreshold.{u} :=
  linear_of_descent (by unfold kernelCost; omega) (descent_of_kernel ha h)

end FunctionFieldLRC.Quadratic.LinearRange
