import FunctionFieldLRC.Quadratic.MarkReduction
import FunctionFieldLRC.Quadratic.MarkAux

/-!
# An unconditional quadratic threshold

In a screened model of degree less than q / 10^22, every typical
neighbor is coprime to its center. No small positive degree can occur,
so we can use the terminal scale directly.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Removal MarkRow
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J : ℕ} {S G Y : Finset F[X]}
    {x y f : F[X]} {w : CoeffSpace F (D + k)}
universe u

variable {C : Finset F[X]} {ν : F[X] → ℝ} {b : ℝ} {N : ℕ}

theorem neighbor_high_prime {p : F[X]} (h : TypicalNeighbor D k S C ν b f x)
    (h0 : center f x ≠ 0) (hp : p ∈ primeSupport (center f x)) :
    3 ≤ p.natDegree := by
  classical
  obtain ⟨hm,hi,hd⟩ := (mem_primeSupport h0).mp hp
  have hp' := hi.natDegree_pos
  by_contra! hh
  apply h.short.1.1
  have he : primeDegree p = p.natDegree := max_eq_right hp'
  exact ⟨p, by omega, Or.inl ⟨hm,hi,he.symm⟩,hd.trans (center_left ..),
    hd.trans (center_right ..),fun he' => False.elim (hi.not_isUnit (he'.symm ▸ isUnit_one))⟩

theorem small_center_unit (hs : Screened D k N S) (ht : TypicalFamily D k S C G ν b)
    (hq : 10 ^ 6 ≤ Fintype.card F) (hl : 10 ^ 22 * D < Fintype.card F)
    (hf : f ∈ S) (hx : x ∈ S) (h : TypicalNeighbor D k S C ν b f x) :
    IsUnit (center f x) := by
  classical
  have h0 := center_ne (hs.near.degree f hf).1 x
  by_contra hn
  obtain ⟨p,hi,hp⟩ := WfDvdMonoid.exists_irreducible_factor hn h0
  have hr : normalize p ∈ primeSupport (center f x) :=
    (mem_primeSupport h0).mpr ⟨monic_normalize hi.ne_zero,
      (normalize_associated p).symm.irreducible hi, normalize_dvd_iff.mpr hp⟩
  let i := min (normalize p).natDegree 4
  have hi : i = 3 ∨ i = 4 := by
    have := neighbor_high_prime h h0 hr
    unfold i
    omega
  have hpos : 0 < markOmega i (center f x) :=
    Finset.card_pos.mpr ⟨normalize p,Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
  have hu : (markOmega i (center f x) : ℝ) ≤ 10 ^ 14 * markMoment S C ν i x := by
    rcases hi with hi|hi
    · rw [hi]; exact h.cubic
    · rw [hi]; exact h.high
  have hc := hu.trans (mul_le_mul_of_nonneg_left (ht.markMoment_le hs hq i hx) (by norm_num))
  have h1 : (1 : ℝ) ≤ markOmega i (center f x) := by exact_mod_cast hpos
  have h2 := h1.trans hc
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h2
  have h3 : (10 : ℝ) ^ 22 * D < Fintype.card F := by exact_mod_cast hl
  linarith

theorem smallSum_zero (hs : Screened D k N S) (ht : TypicalFamily D k S C G ν b)
    (hq : 10 ^ 6 ≤ Fintype.card F) (hl : 10 ^ 22 * D < Fintype.card F)
    (hf : f ∈ G) (J : ℕ) :
    smallSum k J f (markNeighbors D k S C G ν b f) = 0 := by
  classical
  have hf' := ht.core (ht.centers hf)
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => ?_
  have hu := small_center_unit hs ht hq hl hf' (mem_markNeighbors.mp hx).2.1
    (mem_markNeighbors.mp hx).2.2
  unfold lowCharge
  split
  · rename_i h
    obtain ⟨_,hrel,hpos,hj,⟨z,hxz,hyz⟩⟩ := h
    obtain ⟨_,he,_,_,hc,_⟩ := mark_shape (hs.near.degree f hf').1 hxz.1 hxz.2 hyz.2
      (edge_valid_of_related hrel) hj
    have hz := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_unit hc hu)
    omega
  · rfl

theorem degree_barrier (hs : Screened D k N S) (hcore : shortCore (10 ^ 48) D k S)
    (hk : 2 ≤ k) (hd : 2048 * k < D) (hlin : 10 ^ 210 * k ≤ Fintype.card F)
    (hn : Fintype.card F ^ k ≤ N) (hN : N < projectiveThreshold (Fintype.card F) k) :
    Fintype.card F ≤ 10 ^ 22 * D := by
  by_contra! hl
  have hq : 10 ^ 210 ≤ Fintype.card F :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans hlin
  obtain ⟨b,hb,hbq⟩ := descent_base (by omega : 1 ≤ Fintype.card F)
  have hb2 : 2 ≤ b := by
    by_contra! hlt
    have ht := pow_lt_pow_left₀ hlt (by linarith) (by decide : (64 : ℕ) ≠ 0)
    rw [hbq] at ht
    exact (show (2 : ℝ) ^ 64 ≤ Fintype.card F by
      exact_mod_cast (show 2 ^ 64 ≤ Fintype.card F by omega)).not_gt ht
  have hD : D ≤ Fintype.card F ^ 2 :=
    le_trans (by omega : D ≤ Fintype.card F) (Nat.le_self_pow (by decide) _)
  obtain ⟨C,G,ν,ht⟩ := mark_typical hs hcore (by omega) hD hb2 hbq hn hN.le
  obtain ⟨B,hB,hA,G',H,L,hm⟩ := marking_at (A := 0) hs ht hk (le_refl k) hd hD
    (by omega) hN (fun f hf => by rw [smallSum_zero hs ht (by omega) hl hf]; simp)
  have hcost : 2 * markCost 0 ≤ 10 ^ 210 := by unfold markCost; norm_num
  have hr : markCost 0 * k * (Fintype.card F + D) ≤ Fintype.card F ^ 2 := by
    calc
      _ ≤ markCost 0 * k * (Fintype.card F + Fintype.card F) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = 2 * markCost 0 * k * Fintype.card F := by ring
      _ ≤ _ := by
        rw [sq]
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right k hcost).trans hlin)
  obtain ⟨P,hP⟩ := kernel_of_marks hB hA hk (by omega) (.inr rfl) hr hb2 hbq hs.near.degree hm
  have hn' : 0 < N := (pow_pos Fintype.card_pos k).trans_le hn
  have := near_full_size hs.near (by omega)
  exact (lt_irrefl k) (hP.scale_lt (by unfold markCost; omega) (by omega))

theorem quadratic_bound (F : Type u) [Field F] [Fintype F] (k : ℕ)
    (hk : 1 ≤ k) (hlin : 10 ^ 210 * k ≤ Fintype.card F)
    (hquad : 10 ^ 29 * k ^ 2 ≤ Fintype.card F) :
    coveringNumber F k = projectiveThreshold (Fintype.card F) k := by
  classical
  by_cases hk1 : k = 1
  · subst k
    rw [coveringNumber_one]
    simp [projectiveThreshold, Finset.sum_range_succ, add_comm]
  have h2 : 2 ≤ k := by omega
  have hq : 10 ^ 40 ≤ Fintype.card F := by omega
  by_contra hn
  obtain ⟨D,S,ho⟩ := exists_obstruction h2 (by omega) hn
  obtain ⟨d,hd,_⟩ := exists_minimum_data h2 ho hq (by omega)
  obtain ⟨I,τ,_,_,_,hs,_,hc⟩ := screened_short hd hq (by omega) (le_refl (10 ^ 48))
  have := degree_barrier hs hc h2 hd.lower hlin ho.large.le ho.small
  have h := hd.upper
  have hp := pow_pos (show 0 < k from hk) 2
  omega

theorem quadratic_threshold : QuadraticThreshold.{u} := by
  refine ⟨10 ^ 210,by decide,?_⟩
  intro F _ _ k hk hq
  have hs := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) k
  have hm : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
  exact quadratic_bound F k hk (by omega) (by omega)

end
end FunctionFieldLRC.Quadratic.LinearRange
