import FunctionFieldLRC.Quadratic.CommonNumerator
import FunctionFieldLRC.Quadratic.GroupEstimate

/-! # The common-numerator joint law on the original coefficient space -/

namespace FunctionFieldLRC.Quadratic.Numerator
open Polynomial Association Cleaning Removal

variable {F : Type*} [Field F] [Fintype F] {D k b : ℕ} {I J : Finset F[X]}
  {M : F[X]} {B : F[X] → F[X]}

structure Group (D b : ℕ) (I : Finset F[X]) (M : F[X]) (B : F[X] → F[X]) : Prop where
  ne : M ≠ 0
  deg : M.natDegree ≤ D + b
  members : ∀ f ∈ I, f.Monic ∧ f.natDegree ≤ D ∧ f * B f = M ∧ (B f).natDegree ≤ b

omit [Fintype F] in
theorem Group.denominators (h : Group D b I M B) {f : F[X]} (hf : f ∈ I) :
    B f ≠ 0 ∧ B f ∣ M ∧ (B f).natDegree ≤ b := by
  obtain ⟨_, _, he, hd⟩ := h.members f hf
  exact ⟨fun hz => h.ne (by rw [← he, hz, mul_zero]), ⟨f, he.symm.trans (mul_comm _ _)⟩, hd⟩

theorem Group.samples_size (h : Group D b I M B) (hbk : b ≤ k) :
    (samples (D + k) (k - b) M).card = Fintype.card F ^ (D + b) := by
  have := h.deg
  rw [samples_card h.ne (by omega), show D + k - (k - b) = D + b by omega]

theorem Group.samples_nonempty (h : Group D b I M B) (hbk : b ≤ k) :
    (samples (D + k) (k - b) M).Nonempty := by
  rw [← Finset.card_pos, h.samples_size hbk]
  positivity

theorem Group.probability (h : Group D b I M B) (hbk : b ≤ k) (hj : J ⊆ I) :
    (Law.uniformOn (samples (D + k) (k - b) M) (h.samples_nonempty hbk)).prob
      (fun x => ∀ f ∈ J, InKernel D k f x) =
        ((Fintype.card F : ℝ)⁻¹) ^ spanDegree M B (fun _ => b) J := by
  classical
  have hb (f : F[X]) (hf : f ∈ J) := h.denominators (hj hf)
  have hg := h.deg
  have hs (f : F[X]) (hf : f ∈ J) :
      M.natDegree + (k - b) + (b - (B f).natDegree) ≤ D + k := by
    obtain ⟨hm, hd, he, hdeg⟩ := h.members f (hj hf)
    rw [← he, natDegree_mul hm.ne_zero (hb f hf).1]
    omega
  have hc := group_count (A := B) (b := fun _ => b) (J := J) h.ne hb hs (by omega)
  have he (x : CoeffSpace F (D + k)) :
      (∀ f ∈ J, event (M / B f) (k - b + b) x) ↔ (∀ f ∈ J, InKernel D k f x) := by
    apply forall_congr'
    intro f
    apply forall_congr'
    intro hf
    obtain ⟨hm, hd, he, _⟩ := h.members f (hj hf)
    have he' : M / B f = f := by
      apply mul_left_cancel₀ (hb f hf).1
      rw [EuclideanDomain.mul_div_cancel' (hb f hf).1 (hb f hf).2.1, mul_comm, he]
    rw [he', Nat.sub_add_cancel hbk, event_iff_inKernel hm.ne_zero hd]
  have hfil : (samples (D + k) (k - b) M).filter (fun x => ∀ f ∈ J, InKernel D k f x) =
      Finset.univ.filter (fun x : CoeffSpace F (D + k) =>
        event M (k - b) x ∧ ∀ f ∈ J, event (M / B f) (k - b + b) x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, samples_spec, he x]
  rw [Law.prob_uniformOn, hfil, inv_pow]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Fintype.card_subtype] at hc
  have hp : (0 : ℝ) < (samples (D + k) (k - b) M).card :=
    by exact_mod_cast (h.samples_nonempty hbk).card_pos
  rw [← one_div, div_eq_div_iff hp.ne' (by positivity), one_mul]
  exact_mod_cast hc

end FunctionFieldLRC.Quadratic.Numerator
