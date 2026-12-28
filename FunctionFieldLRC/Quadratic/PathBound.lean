import FunctionFieldLRC.Quadratic.Bonus
import FunctionFieldLRC.Quadratic.CommonFiber
import FunctionFieldLRC.Quadratic.Crossing
import FunctionFieldLRC.Quadratic.Budget

/-! # The stopped path estimate with no auxiliary slope hypotheses -/

namespace FunctionFieldLRC.Quadratic.Track

open Polynomial Transition
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}
    {idx : F[X] → ℕ} {l t : List F[X]} {g x z : F[X]} {s : State F}

def rate (F : Type*) [Fintype F] (k : ℕ) : ℝ := 600 * (k : ℝ) / Fintype.card F

open Classical in
theorem step_bound (hk : 1 ≤ k) (hq : 100000 ≤ Fintype.card F)
    (hS : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hl : Through (12 * k) l) (hlS : ∀ f ∈ l, f ∈ S)
    (hs : s.Valid k l x) (hd : s.d < 4 * k) (hx : x ∈ S)
    (hg : g ∈ S \ excluded (12 * k) S l) :
    (∑ u ∈ outputs D k S idx t l x s z g,
      base F k ^ bonus D k S idx t (g :: l) u (s.next (edge k x g u)) z *
        (rationalKernel D k S idx).P x g u) ≤ rate F k := by
  apply fiber_step hk hq hS hi hx (Finset.mem_sdiff.mp hg).1
    (fun _ hu => (mem_outputs.mp hu).2.1)
    (fun _ hu _ hv => child_slope hl hlS hs hd (hS x hx).1 hg
      (mem_outputs.mp hu) (mem_outputs.mp hv)) s
    (fun u => bonus D k S idx t (g :: l) u (s.next (edge k x g u)) z)
  cases t with
  | nil => exact .inl fun _ _ => rfl
  | cons g' t =>
    right
    have h : ∀ u ∈ outputs D k S idx (g' :: t) l x s z g, ∃ y,
        child D k S idx t (g :: l) u (s.next (edge k x g u)) z g' y ∧
        bonus D k S idx (g' :: t) (g :: l) u (s.next (edge k x g u)) z =
          (s.next (edge k x g u)).delta (edge k u g' y) :=
      fun _ hu => bonus_realized (mem_outputs.mp hu).2.2
    choose! Y hY he using h
    refine ⟨g', Y, fun u hu => ⟨(hY u hu).2.1, he u hu⟩, fun u hu v hv => ?_⟩
    exact child_ratio hl hlS hs hd hg (mem_outputs.mp hu) (mem_outputs.mp hv) (hY u hu) (hY v hv)

open Classical in
theorem run_bound (hk : 1 ≤ k) (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F)
    (hS : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hl : Through (12 * k) l) (hlS : ∀ f ∈ l, f ∈ S)
    (hs : s.Valid k l x) (hx : x ∈ S) :
    run D k S idx t l x s z ≤
      base F k ^ (s.d + bonus D k S idx t l x s z) * rate F k ^ t.length := by
  have ha : 1 ≤ base F k := by
    rw [base, one_le_div (by positivity)]
    exact_mod_cast (show 3 * k ≤ Fintype.card F by nlinarith)
  have ha0 := zero_le_one.trans ha
  have hr : 0 ≤ rate F k := by unfold rate; positivity
  induction t generalizing l x s with
  | nil =>
    simp only [run, Walk.flow, bonus, List.length_nil, pow_zero, mul_one, Nat.add_zero]
    split
    · exact le_rfl
    · positivity
  | cons g t ih =>
    by_cases hp : 0 < run D k S idx (g :: t) l x s z
    · obtain ⟨hd, hg, _⟩ := split_run hp
      obtain ⟨hl', hlS'⟩ := fresh_preserves hl hlS hg
      let W := base F k ^ (s.d + bonus D k S idx (g :: t) l x s z) * rate F k ^ t.length
      have hW : 0 ≤ W := by unfold W; positivity
      have hb := step_bound (t := t) (z := z) hk (by nlinarith) hS hi hl hlS hs hd hx hg
      apply (run_le_outputs hd hg).trans
      apply le_trans _ (show W * rate F k ≤ _ from le_of_eq (by
        simp only [List.length_cons, pow_succ, W, mul_assoc]))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hW)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hc := mem_outputs.mp hu
      have he := edge_valid hc.2.1
      have hn := ih hl' hlS' (hs.next hd he) (Walk.good_sub hc.1)
      have hu' := bonus_ge hc
      let b := bonus D k S idx t (g :: l) u (s.next (edge k x g u)) z
      have hpow : base F k ^ ((s.next (edge k x g u)).d + b) ≤
          base F k ^ (s.d + bonus D k S idx (g :: t) l x s z + b) :=
        pow_le_pow_right₀ ha (Nat.add_le_add_right (Nat.add_le_add_left hu' s.d) b)
      apply (mul_le_mul_of_nonneg_left (hn.trans
        (mul_le_mul_of_nonneg_right hpow (pow_nonneg hr _))) hc.2.1.le).trans
      rw [pow_add]
      unfold W b
      exact le_of_eq (by ring)
    · exact (le_of_not_gt hp).trans (by positivity)

end
end FunctionFieldLRC.Quadratic.Track
