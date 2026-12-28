import FunctionFieldLRC.Quadratic.PathBound

/-!
# Extraction of short rational generators

The estimates on the transition, the counting of homogeneous denominator
factors and the stopped walk are combined here. All constants are explicit.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Transition Track Cleaning

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}
    {idx : F[X] → ℕ} {x : F[X]}

open Classical in
theorem stopped_mass (hk : 1 ≤ k) (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F)
    (hS : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hb : Walk.Bounds S (rationalKernel D k S idx).P) (hx : x ∈ S) :
    Walk.mass S (rationalKernel D k S idx).P (excluded (12 * k) S) (2 * k) [x] x ≤
      (S.card : ℝ) ^ (2 * k) * stoppedBound (Fintype.card F) k S.card := by
  let s : State F := ⟨1, 0, 0⟩
  have hs : s.Valid k [x] x := ⟨prefix_one x, hk, Nat.zero_le _⟩
  have ha : 1 ≤ base F k := by
    rw [base, one_le_div (by positivity)]
    exact_mod_cast (show 3 * k ≤ Fintype.card F by nlinarith)
  have hf (t : List F[X]) (z : F[X]) (_ : z ∈ S) :
      run D k S idx t [x] x s z ≤ rate F k ^ t.length := by
    have hu := run_bound (t := t) (z := z) hk hq hS hi
      (through_one _ (hS x hx).1) (by simpa using hx) hs hx
    have hz : bonus D k S idx t [x] x s z = 0 := Nat.eq_zero_of_le_zero bonus_le
    simpa only [hz, show s.d = 0 from rfl, Nat.add_zero, pow_zero, one_mul] using hu
  have ht := hb.mass_upper_of_flow (s := s) (d := State.d) (B := 4 * k)
    (ban := excluded (12 * k) S) (step := advanceState k) (ρ := rate F k)
    hx ha (by change 0 < 4 * k; omega) (2 * k) [x] hf
  simpa only [stoppedBound, rate, base, inv_div, Nat.cast_mul, Nat.cast_ofNat] using ht

theorem survivalMass_upper (hk : 1 ≤ k) (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F)
    (hS : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hb : Walk.Bounds S (rationalKernel D k S idx).P) :
    survivalMass D k S idx ≤
      (S.card : ℝ) ^ (2 * k + 1) * stoppedBound (Fintype.card F) k S.card := by
  classical
  let P := (rationalKernel D k S idx).P
  let M := (S.card : ℝ) ^ (2 * k) * stoppedBound (Fintype.card F) k S.card
  have hm : 0 ≤ M := by unfold M stoppedBound; dsimp; positivity
  apply le_trans (b := ∑ _x ∈ Walk.good S P, M)
  · exact Finset.sum_le_sum fun _ hx => stopped_mass hk hq hS hi hb (Walk.good_sub hx)
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (Walk.good_sub (S := S) (P := P)))) hm

/-- Proposition 2. No degree cap relative to q is imposed on the speeds. -/
theorem capture (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F) :
    Captured k S := by
  classical
  obtain ⟨idx, hi⟩ := exists_numbering S
  by_contra hn
  have hs : smallSingletons k S := fun f _ => small_exclusions hn [f] (by simp; omega)
  have hb := actual_walk_bounds hk hc hN hq hs hi
  have he := (capture_or_large_walk hk hc hN hq hi).resolve_left hn
  exact he.not_ge (survivalMass_upper hk hq hc.1 hi hb)

end FunctionFieldLRC.Quadratic
