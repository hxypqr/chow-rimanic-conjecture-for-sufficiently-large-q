import FunctionFieldLRC.Quadratic.Extraction
import FunctionFieldLRC.Quadratic.Seed
import FunctionFieldLRC.Quadratic.Infinity

/-!
# From a small cover to blocks with infrequent denominator factors

The tuple is chosen before the horizon. Finite prime multiplicities and
the missing degree at infinity are counted separately. The same multiplier
works for every member of the enlarged family.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial

variable {F : Type*} [Field F] {S : Finset F[X]} {D k a : ℕ}

theorem seed_of_small_cover [Fintype F] (hk : 1 ≤ k)
    (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F) :
    LargeSeed k S :=
  largeSeed_of_captured hk hS hN hq (capture hk hS hN hq)

theorem seed_of_norm_cover [Fintype F] (hk : 1 ≤ k)
    (hS : NormCover (Fintype.card F) k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F) :
    LargeSeed k S := by
  obtain ⟨D, hd⟩ := normCover_iff_exists_isCoveringFamily.mp hS
  exact seed_of_small_cover hk hd hN hq

section
variable {ι : Type*} [Fintype ι] {b : ι → F[X]} {w : ι → ℕ} {B : F[X] → F[X]}

/-- Heights e account for infinity. The multiplier has assigned degree s. -/
def ThinDenominators (S : Finset F[X]) (b : ι → F[X]) (w : ι → ℕ) (a R : ℕ) : Prop :=
  ∃ (M : F[X]) (s : ℕ) (E : F[X] → F[X]) (e : F[X] → ℕ),
    M ≠ 0 ∧ M.natDegree ≤ s ∧ s ≤ R * a ∧
    (∀ f ∈ S, E f ≠ 0 ∧ (E f).natDegree ≤ e f ∧ e f ≤ a ∧
       ∃ A : ι → F[X], (∀ i, (A i).natDegree ≤ w i + s + e f) ∧
          E f * (M * f) = ∑ i, b i * A i) ∧
    (∀ P : F[X], Irreducible P → R * (denomIndices S E P).card < S.card) ∧
    R * (S.filter (fun f => (E f).natDegree < e f)).card < S.card

theorem RationalBlocks.thin (h : RationalBlocks S b w B a) (hs : S.Nonempty)
    {R : ℕ} (hr : 0 < R) : ThinDenominators S b w a R := by
  classical
  obtain ⟨M, v, hm, hcost, hp, hi, _⟩ :=
    clear_homogeneous_reciprocal (B := B) (b := fun _ => a) (b₀ := a) hs
      (fun f hf => (h f hf).1) (fun f hf => (h f hf).2.1) (fun _ _ => le_rfl) hr
  let E := reducedDenom B M
  let e := fun f => (E f).natDegree + (a - (B f).natDegree - v)
  refine ⟨M, M.natDegree + v, E, e, hm, Nat.le_add_right _ _, hcost, ?_, hp, ?_⟩
  · intro f hf
    obtain ⟨hn, hd, A, ha, he⟩ := h f hf
    have hdeg := homogeneous_degree_after_clearing hn hd M v
    have hE : E f ≠ 0 := left_div_gcd_ne_zero hn
    have hbound : e f ≤ a := Nat.le.intro hdeg
    refine ⟨hE, Nat.le_add_right _ _, hbound,
      fun i => A i * (M / gcd (B f) M), fun i => ?_, ?_⟩
    · exact (homogeneous_numerator_after_clearing hn hm hd (ha i) v).2.2
    · simp only [← mul_assoc, ← Finset.sum_mul, ← he]
      have hh := (homogeneous_numerator_after_clearing (A := 1) (s := 0) hn hm hd
        (by simp) v).2.1
      simp only [one_mul] at hh
      change B f / gcd (B f) M * M * f = _
      rw [mul_comm (B f / _), ← hh]
      ac_rfl
  · have he : S.filter (fun f => (E f).natDegree < e f) =
        S.filter (fun f => 0 < a - (B f).natDegree - v) := by
      ext f
      simp [e]
    rwa [he]

end

/-- Sections 2 and 3 through the direct block construction, followed by
the first clearing operation of Section 5, all for the original family. -/
theorem thin_blocks [Fintype F] (hk : 1 ≤ k) (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F) :
    ∃ v : List F[X], v.length ≤ 2 * k ∧ (∀ f ∈ v, f ∈ S) ∧
      S.card ≤ 1000 * (excluded (12 * k) S v).card ∧
      999 * S.card ≤ 1000 * (excluded (37 * k) S v).card ∧
      ∀ L : ℕ, ∃ (ι : Type) (_ : Fintype ι) (b : ι → F[X]) (w : ι → ℕ),
        (∀ i, b i ≠ 0 ∧ (b i).natDegree + w i ≤ D) ∧
        (∀ j, v.get j ∈ LinearMap.range (blocks b w 1)) ∧
        (∀ l ≤ L, Function.Injective (blocks b w (l + 1))) ∧
        (∑ i, (w i + (L + 1))) ≤ v.length * (L + 1) ∧
        Fintype.card ι ≤ v.length ∧
        ThinDenominators (excluded (37 * k) S v) b w (37 * k) 10000 := by
  obtain ⟨v, hv, hvS, hI, hU, hdec⟩ :=
    (seed_of_small_cover hk hS hN hq).decomposition hS.1
  have hu : (excluded (37 * k) S v).Nonempty := by
    obtain ⟨f, hf, _⟩ := hS.2 0
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨f, hf⟩)
    exact Finset.card_pos.mp (by omega)
  refine ⟨v, hv, hvS, hI, hU, fun L => ?_⟩
  obtain ⟨ι, fi, b, w, B, hb, hm, hinj, hw, hcard, hr⟩ := hdec L
  exact ⟨ι, fi, b, w, hb, hm, hinj, hw, hcard, hr.thin hu (by decide)⟩

end FunctionFieldLRC.Quadratic
