import FunctionFieldLRC.LinearRange
import FunctionFieldLRC.Quadratic.WideCapture
import FunctionFieldLRC.Quadratic.ThresholdLogic

/-!
# A finite reduction at the slope 1/50000

We isolate a necessary condition on a strict counterexample. The reduced
family after removing frequent factors can be taken inside the captured
window. All exceptional sets and the excess refer to the initial family.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {S : Finset F[X]} {idx : F[X] → ℕ} {f g u : F[X]}

/-- The same subfamily admits the listed rational representations after
multiplication back by P and has only rare factors before multiplication. -/
def RareCore (D k : ℕ) (S : Finset F[X]) (v : List F[X]) : Prop :=
  ∃ (P : F[X]) (r : ℕ) (T : Finset F[X]), P ≠ 0 ∧ P.natDegree + r ≤ D ∧
    (∀ x ∈ T, P * x ∈ excluded (37 * k ^ 2) S v) ∧
    NearCover (D - (P.natDegree + r)) k S.card 6016 T ∧
    ∀ Q : F[X], Q ≠ 0 → ∀ s : ℕ, 0 < Q.natDegree + s →
      (homogeneousFibre (D - (P.natDegree + r)) T Q s).card * (Fintype.card F - 1) ≤
        16 * S.card

theorem rare_core {v : List F[X]} (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hq : 65 ≤ Fintype.card F)
    (hl : (S.card - (excluded (37 * k ^ 2) S v).card) * (Fintype.card F - 1) ≤ 6000 * S.card) :
    RareCore D k S v := by
  classical
  obtain ⟨P, r, T, hp, ha, him, ht, hs⟩ := remove_frequent hk hc hN hq
  let U := excluded (37 * k ^ 2) S v
  let A := T.filter fun x => P * x ∈ U
  have hat : A ⊆ T := Finset.filter_subset _ _
  have hu : U ⊆ S := fun _ hx => (excluded_spec.mp hx).1
  have hs' : (T \ A).image (fun x => P * x) ⊆ S \ U := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxt, hxa⟩ := Finset.mem_sdiff.mp hx
    have hf : P * x ∈ T.image (fun t => P * t) := Finset.mem_image_of_mem _ hxt
    rw [him] at hf
    exact Finset.mem_sdiff.mpr ⟨homogeneousFibre_subset hf,
      fun hm => hxa (Finset.mem_filter.mpr ⟨hxt, hm⟩)⟩
  have hb := Finset.card_le_card hs'
  rw [Finset.card_image_of_injective _ (mul_right_injective₀ hp),
    Finset.card_sdiff_of_subset hat, Finset.card_sdiff_of_subset hu] at hb
  refine ⟨P, r, A, hp, ha, fun _ hx => (Finset.mem_filter.mp hx).2,
    ⟨fun _ hx => ht.degree _ (hat hx), (Finset.card_le_card hat).trans ht.card, ?_,
      (totalExcess_mono _ _ hat).trans ht.excess⟩, ?_⟩
  · have ht' := ht.card
    have ha' := Finset.card_le_card hat
    rw [show S.card - A.card = (S.card - T.card) + (T.card - A.card) by omega, add_mul]
    have h := Nat.add_le_add ht.loss ((Nat.mul_le_mul_right _ hb).trans hl)
    omega
  · intro Q hQ s hpos
    apply le_trans _ (hs Q hQ s hpos)
    apply Nat.mul_le_mul_right
    apply Finset.card_le_card
    intro x hx
    obtain ⟨h1, h2⟩ := mem_homogeneousFibre.mp hx
    exact mem_homogeneousFibre.mpr ⟨hat h1, h2⟩

/-- Necessary structure of a small cover in the explicit linear range. -/
def WideSeed (D k : ℕ) (S : Finset F[X]) : Prop :=
  ∃ v : List F[X], v.length ≤ 2 * k ∧ (∀ f ∈ v, f ∈ S) ∧
    S.card ≤ 1000 * (excluded (12 * k ^ 2) S v).card ∧
    (S.card - (excluded (37 * k ^ 2) S v).card) * (Fintype.card F - 1) ≤ 6000 * S.card ∧
    (∀ L, SeedBlocks D L (37 * k ^ 2) S v) ∧ RareCore D k S v

theorem wide_seed_explicit (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 50000 * k ≤ Fintype.card F) : WideSeed D k S := by
  obtain ⟨v, hv, hvs, hm, he, hb⟩ := wide_seed (by omega) hc hN (by omega) (by omega)
  exact ⟨v, hv, hvs, hm, he, hb, rare_core (by omega) hc hN (by omega) he⟩

theorem norm_cover_seed (hk : 2 ≤ k) (hc : NormCover (Fintype.card F) k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 50000 * k ≤ Fintype.card F) : ∃ D, IsCoveringFamily D k S ∧ WideSeed D k S := by
  obtain ⟨D, h⟩ := normCover_iff_exists_isCoveringFamily.mp hc
  exact ⟨D, h, wide_seed_explicit hk h hN hq⟩

/-- An unconditional lower bound for covers whose speeds are spread out
over rational directions, with arbitrary degrees permitted. -/
theorem lower_of_spread (hk : 2 ≤ k) (hc : NormCover (Fintype.card F) k S)
    (hq : 50000 * k ≤ Fintype.card F)
    (hs : ∀ v : List F[X], v.length ≤ 2 * k → (∀ f ∈ v, f ∈ S) →
      6000 * S.card < (S.card - (excluded (37 * k ^ 2) S v).card) * (Fintype.card F - 1)) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  by_contra! h
  obtain ⟨_, _, v, hv, hvs, _, he, _⟩ := norm_cover_seed hk hc h.le hq
  exact he.not_gt (hs v hv hvs)

/-- A counterexample at k ≤ q/50000 must have a finite representative
with the new seed, the near cover and all the minimality constraints.
No nonexistence assumption is used to produce that representative. -/
theorem explicit_iff_no_wide_obstruction (F : Type*) [Field F] [Fintype F]
    (hk : 1 ≤ k) (hq : 50000 * k ≤ Fintype.card F) :
    coveringNumber F k = projectiveThreshold (Fintype.card F) k ↔
      ¬ ∃ (D : ℕ) (S : Finset F[X]), Obstruction k D S ∧ WideSeed D k S := by
  constructor
  · rintro he ⟨D, S, h, _⟩
    exact h.small.not_ge ((coveringNumber_eq_iff F k).mp he D S h.cover)
  · intro hn
    by_cases h1 : k = 1
    · subst k
      rw [coveringNumber_one]
      simp [projectiveThreshold, Finset.sum_range_succ, add_comm]
    by_contra hbad
    obtain ⟨D, S, ho⟩ := exists_obstruction (by omega) (by omega) hbad
    exact hn ⟨D, S, ho, wide_seed_explicit (by omega) ho.cover ho.small.le hq⟩

end
end FunctionFieldLRC.Quadratic.LinearRange
