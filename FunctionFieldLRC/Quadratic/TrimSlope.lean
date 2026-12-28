import FunctionFieldLRC.Quadratic.SlopeEuler
import FunctionFieldLRC.Quadratic.TrimWalk
import FunctionFieldLRC.Quadratic.WeightedRow
import FunctionFieldLRC.Quadratic.WeightedPath

/-!
# A weighted slope estimate on the original walk

All nonzero terms have retained outputs. A witness for the coprime
slope is chosen only when the row under consideration is nonempty.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

variable [Fintype F] {T : Finset F[X]} {τ : F[X] → F[X]} {b : ℝ}

open Classical in
theorem trim_slope (hb : 2 ≤ b) (hpow : b ^ 32 = (Fintype.card F : ℝ))
    (hd : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hp : Preserves (2048 * k + 1) T τ)
    (hw : ∀ u ∈ T, τ u ≠ 0 ∧ primeWeight (b ^ 2) (τ u) ≤ 1) :
    WeightedSlopeBound S (trimP D k S idx T) k b (200 * Real.exp 2 / (Fintype.card F : ℝ)) := by
  classical
  intro x hx g hg U _ hpos hs
  have hU : U ⊆ T := fun _ hu => (trimP_pos (hpos _ hu)).1
  have ht := fun u (hu : u ∈ U) => (trimP_pos (hpos u hu)).2
  have hv := fun u (hu : u ∈ U) => thinP_valid (ht u hu)
  by_cases hn : U.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
    positivity
  obtain ⟨v, hvU⟩ := hn
  obtain ⟨A, B, ha, hb', hab, href⟩ := (hv v hvU).slope
  have hG (u) (hu : u ∈ U) : Slope.InGroup x g A B (max A.natDegree B.natDegree)
      (edge k x g u).j (edge k x g u).C u := by
    have hr := (hv v hvU).transfer_slope href (hs u hu v hvU)
    obtain ⟨_, _, _, _, _, h⟩ := (hv u hu).factor ha hb' hab hr
    exact h
  have he := slope_euler hb hp hU (fun u hu => (hw u (hU hu)).1)
    (fun u hu => (hw u (hU hu)).2) hv hG
  refine le_trans (le_of_eq ?_) (thinP_weighted_row hb hpow hd hi hx hg ht hs
    (fun u hu => Finset.mem_image_of_mem _ hu) he)
  exact Finset.sum_congr rfl fun u hu => by simp [trimP, hU hu]


end
end FunctionFieldLRC.Quadratic.LinearRange
