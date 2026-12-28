import FunctionFieldLRC.Quadratic.Track

/-! # The largest next cancellation cost compatible with a fixed endpoint -/

namespace FunctionFieldLRC.Quadratic.Track

open Polynomial Transition
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}
    {idx : F[X] → ℕ} {l t : List F[X]} {g x u z : F[X]} {s : State F}

open Classical in
def outputs (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (t l : List F[X]) (x : F[X]) (s : State F) (z g : F[X]) : Finset F[X] :=
  (Walk.good S (rationalKernel D k S idx).P).filter
    (fun u => 0 < (rationalKernel D k S idx).P x g u ∧
      0 < run D k S idx t (g :: l) u (s.next (edge k x g u)) z)

open Classical in
theorem mem_outputs :
    u ∈ outputs D k S idx t l x s z g ↔ child D k S idx t l x s z g u :=
  Finset.mem_filter

open Classical in
def bonus (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (t l : List F[X]) (x : F[X]) (s : State F) (z : F[X]) : ℕ :=
  match t with
  | [] => 0
  | g :: rest => (outputs D k S idx rest l x s z g).sup (fun u => s.delta (edge k x g u))

open Classical in
theorem bonus_ge (h : child D k S idx t l x s z g u) :
    s.delta (edge k x g u) ≤ bonus D k S idx (g :: t) l x s z := by
  exact Finset.le_sup (f := fun v => s.delta (edge k x g v)) (mem_outputs.mpr h)

open Classical in
theorem bonus_le : bonus D k S idx t l x s z ≤ s.j := by
  cases t with
  | nil => exact Nat.zero_le _
  | cons g t => exact Finset.sup_le fun _ _ => s.delta_le _

open Classical in
theorem bonus_realized (h : 0 < run D k S idx (g :: t) l x s z) :
    ∃ u, child D k S idx t l x s z g u ∧
      bonus D k S idx (g :: t) l x s z = s.delta (edge k x g u) := by
  obtain ⟨_, _, u, hu⟩ := split_run h
  obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_sup (outputs D k S idx t l x s z g)
    ⟨u, mem_outputs.mpr hu⟩ (fun v => s.delta (edge k x g v))
  exact ⟨v, mem_outputs.mp hv, he⟩

open Classical in
theorem run_le_outputs (hd : s.d < 4 * k) (hg : g ∈ S \ excluded (12 * k) S l) :
    run D k S idx (g :: t) l x s z ≤
    ∑ u ∈ outputs D k S idx t l x s z g,
      (rationalKernel D k S idx).P x g u *
        run D k S idx t (g :: l) u (s.next (edge k x g u)) z := by
  rw [run, Walk.flow, if_pos ⟨hd, hg⟩, outputs, Finset.sum_filter]
  refine Finset.sum_le_sum fun u _ => ?_
  split
  · exact le_rfl
  next hn =>
    by_contra! hp
    have h₁ := pos_of_mul_pos_right hp ((rationalKernel D k S idx).P_nonneg x g u)
    exact hn ⟨pos_of_mul_pos_left hp h₁.le, h₁⟩

end
end FunctionFieldLRC.Quadratic.Track
