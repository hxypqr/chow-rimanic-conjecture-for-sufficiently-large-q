import FunctionFieldLRC.Quadratic.DescentCore
import FunctionFieldLRC.Quadratic.DescentPath

/-!
# A capture certificate from a symmetric weighted walk

If every history captured too few generators, the walk could keep
at least γ |S| / 8 of its weight per step while remaining in the core.
The endpoint and first-crossing bounds preclude this at the chosen length.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] {k D l : ℕ} {S : Finset F[X]}
  {P : F[X] → F[X] → F[X] → ℝ} {γ b ρ : ℝ}

open Classical in
theorem descent_walk (hk : 1 ≤ k) (hS : FamilyInDegree D S) (hn : 0 < S.card)
    (_hl : 1 ≤ l) (hγ : 0 < γ) (_hγ' : γ ≤ 1)
    (h0 : ∀ x ∈ S, ∀ g ∈ S, ∀ u ∈ S, 0 ≤ P x g u)
    (h1 : ∀ x ∈ S, ∀ g ∈ S, ∑ u ∈ S, P x g u ≤ 1)
    (hsym : ∀ x ∈ S, ∀ g ∈ S, ∀ u ∈ S, P x g u = P u g x)
    (hm : γ * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, ∑ g ∈ S, ∑ u ∈ S, P x g u)
    (hsup : EdgeSupport S P k) (hslope : WeightedSlopeBound S P k b ρ)
    (hbase : 1 ≤ b) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hgap : (S.card : ℝ) * (ρ ^ l + (l : ℝ) * ρ / b ^ (128 * k)) < (γ / 8) ^ l) :
    ∃ v : List F[X], v.length ≤ l ∧ (∀ f ∈ v, f ∈ S) ∧
      γ * (S.card : ℝ) ≤ 8 * ((excluded (2048 * k) S v).card : ℝ) := by
  by_contra! hsmall
  have hc (v : List F[X]) (hv : v.length ≤ l) :
      excluded (2048 * k) S v ⊆ S ∧
      8 * ((excluded (2048 * k) S v).card : ℝ) ≤ γ * S.card := by
    refine ⟨fun _ hf => (excluded_spec.mp hf).1, ?_⟩
    by_cases he : (excluded (2048 * k) S v).Nonempty
    · obtain ⟨f, hf⟩ := he
      exact (hsmall v hv (excluded_spec.mp hf).2.1).le
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero, mul_zero]
      positivity
  have hb : DescentFlow.Bounds S P := ⟨h0, h1⟩
  obtain ⟨C, hC, ⟨x, hx⟩, hd⟩ := hb.core hn hγ hsym hm
  have hlo := hb.mass_lower hC hγ hd hc l [x] x hx (by simp [add_comm])
  have hhi := descent_path_mass l hk hS hb hsup hslope hbase hρ hρ' (hC hx)
  rw [mul_comm (γ / 8), mul_pow] at hlo
  exact (mul_lt_mul_of_pos_left hgap (show 0 < (S.card : ℝ) ^ l by positivity)).not_ge
    (hlo.trans hhi)

end FunctionFieldLRC.Quadratic.LinearRange
