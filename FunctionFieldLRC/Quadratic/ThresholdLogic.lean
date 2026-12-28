import FunctionFieldLRC.Quadratic.Target

/-!
# Quantifiers in the linear threshold

Excluding every sequence of counterexamples with k/q tending to zero
is equivalent to existence of a uniform positive linear range. An
additional lower cutoff for q can be absorbed by increasing the
reciprocal slope, since the order is positive. These equivalences do
not supply a numerical slope or establish the covering conjecture.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Filter Topology

universe u

def LinearThreshold : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ),
    1 ≤ k → C * k ≤ Fintype.card F →
      coveringNumber F k = projectiveThreshold (Fintype.card F) k

def Bad (q k : ℕ) : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : Fintype F),
    Fintype.card F = q ∧ coveringNumber F k ≠ projectiveThreshold q k

theorem linear_iff_eventual :
    LinearThreshold.{u} ↔
      ∃ C q₀ : ℕ, 0 < C ∧ ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ),
        1 ≤ k → q₀ ≤ Fintype.card F → C * k ≤ Fintype.card F →
          coveringNumber F k = projectiveThreshold (Fintype.card F) k := by
  constructor
  · rintro ⟨C, hp, h⟩
    exact ⟨C, 0, hp, fun F _ _ k hk _ hb => h F k hk hb⟩
  · rintro ⟨C, q₀, hp, h⟩
    refine ⟨max C q₀, hp.trans_le (le_max_left _ _), ?_⟩
    intro F _ _ k hk hb
    have hq : q₀ ≤ Fintype.card F :=
      (le_max_right _ _).trans ((Nat.le_mul_of_pos_right _ hk).trans hb)
    exact h F k hk hq ((Nat.mul_le_mul_right k (le_max_left _ _)).trans hb)

/-- The slope may equivalently be a positive real number. -/
theorem linear_iff_real_slope :
    LinearThreshold.{u} ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ),
        1 ≤ k → (k : ℝ) ≤ c * (Fintype.card F : ℝ) →
          coveringNumber F k = projectiveThreshold (Fintype.card F) k := by
  constructor
  · rintro ⟨C, hp, h⟩
    refine ⟨(C : ℝ)⁻¹, by positivity, ?_⟩
    intro F _ _ k hk hb
    apply h F k hk
    rw [le_inv_mul_iff₀ (by positivity : 0 < (C : ℝ))] at hb
    exact_mod_cast hb
  · rintro ⟨c, hp, h⟩
    obtain ⟨C, hC⟩ := exists_nat_gt (c⁻¹)
    have hcp : 0 < (C : ℝ) := (inv_pos.mpr hp).trans hC
    refine ⟨C, by exact_mod_cast hcp, ?_⟩
    intro F _ _ k hk hb
    apply h F k hk
    rw [← inv_mul_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg k)).trans (by exact_mod_cast hb)

/-- A failure of every linear range gives a counterexample at each
reciprocal slope 1/(n+1). -/
theorem bad_at_every_scale (h : ¬ LinearThreshold.{u}) (n : ℕ) :
    ∃ q k : ℕ, 1 ≤ k ∧ (n + 1) * k ≤ q ∧ Bad.{u} q k := by
  by_contra hn
  refine h ⟨n + 1, by omega, ?_⟩
  intro F _ _ k hk hb
  by_contra hbad
  exact hn ⟨Fintype.card F, k, hk, hb, F, inferInstance, inferInstance, rfl, hbad⟩

theorem linear_iff_no_sublinear_counterexamples :
    LinearThreshold.{u} ↔
      ¬ ∃ q k : ℕ → ℕ, (∀ n, 1 ≤ k n ∧ Bad.{u} (q n) (k n)) ∧
        Tendsto q atTop atTop ∧
        Tendsto (fun n => (k n : ℝ) / (q n : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro hl
    obtain ⟨c, hc, h⟩ := linear_iff_real_slope.mp hl
    rintro ⟨q, k, hbad, hq, ht⟩
    obtain ⟨n, hpos, hr⟩ := ((hq.eventually (eventually_ge_atTop 1)).and
      (ht.eventually (gt_mem_nhds hc))).exists
    obtain ⟨hk, F, hfield, hfin, hcard, hne⟩ := hbad n
    have hp : 0 < (q n : ℝ) := by exact_mod_cast (show 0 < q n from hpos)
    have hb := ((div_lt_iff₀ hp).mp hr).le
    rw [← hcard] at hb hne
    exact hne (h F (k n) hk hb)
  · intro hn
    by_contra hl
    choose q k hk hb hbad using bad_at_every_scale hl
    have hq (n : ℕ) : n + 1 ≤ q n := (Nat.le_mul_of_pos_right _ (hk n)).trans (hb n)
    refine hn ⟨q, k, fun n => ⟨hk n, hbad n⟩, ?_, ?_⟩
    · exact tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hq n)) tendsto_id
    · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun n => by dsimp; positivity)
      intro n
      have hp : 0 < (q n : ℝ) := by
        exact_mod_cast (show 0 < q n from (Nat.succ_pos _).trans_le (hq n))
      rw [div_le_div_iff₀ hp (by positivity), one_mul, mul_comm]
      exact_mod_cast hb n

end FunctionFieldLRC.Quadratic.LinearRange
