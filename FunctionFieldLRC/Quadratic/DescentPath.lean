import FunctionFieldLRC.Quadratic.DescentFlow

/-!
# Endpoint control for a walk of arbitrary length

The history argument and degree barrier are those of WeightedPath.
All vertices are allowed as intermediate states, and the number of
steps can now be chosen independently of the degree parameter.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] {k D s r : ℕ} {S : Finset F[X]}
  {P : F[X] → F[X] → F[X] → ℝ} {l t : List F[X]} {x y z g u : F[X]} {b ρ : ℝ}

namespace DescentPath

variable [DecidableEq F[X]]

def run (S : Finset F[X]) (P : F[X] → F[X] → F[X] → ℝ) (k : ℕ) (b : ℝ) :=
  DescentFlow.flow S P (excluded (2048 * k) S) (WeightedPath.step k) id (128 * k) b

theorem run_cons :
    run S P k b (g :: t) l x s z =
      if s < 128 * k ∧ g ∈ S \ excluded (2048 * k) S l then
        ∑ u ∈ S, P x g u * run S P k b t (g :: l) u (WeightedPath.step k x g u s) z
      else 0 := by
  simp only [run, DescentFlow.flow, id_eq]
  rfl

theorem split_run (hb : DescentFlow.Bounds S P) (hx : x ∈ S)
    (h : 0 < run S P k b (g :: t) l x s z) :
    s < 128 * k ∧ g ∈ S \ excluded (2048 * k) S l ∧ ∃ u ∈ S, 0 < P x g u ∧
      0 < run S P k b t (g :: l) u (WeightedPath.step k x g u s) z := by
  rw [run_cons] at h
  split at h
  next hg =>
    refine ⟨hg.1, hg.2, ?_⟩
    by_contra! hn
    apply h.not_ge
    refine Finset.sum_nonpos fun u hu => ?_
    have hus := hu
    have hn' := hb.nonneg _ hx _ (Finset.mem_sdiff.mp hg.2).1 _ hus
    rcases hn'.eq_or_lt with hz | hp
    · simp [← hz]
    exact mul_nonpos_of_nonneg_of_nonpos hn' (hn u hus hp)
  next => exact (lt_irrefl _ h).elim

/-- Positive flows to a common endpoint force proportional coordinates. -/
theorem common (hb : DescentFlow.Bounds S P) (hsup : EdgeSupport S P k)
    (hl : Through (2048 * k) l) (hlS : ∀ f ∈ l, f ∈ S)
    (hxS : x ∈ S) (hyS : y ∈ S) (hx : WeightedPath.Ready l x s) (hy : WeightedPath.Ready l y r)
    (hpx : 0 < run S P k b t l x s z) (hpy : 0 < run S P k b t l y r z) :
    Linked (128 * k) l x y := by
  induction t generalizing l x y s r with
  | nil =>
    have hxz : x = z := by by_contra hn; simp [run, DescentFlow.flow, hn] at hpx
    have hyz : y = z := by by_contra hn; simp [run, DescentFlow.flow, hn] at hpy
    rw [hxz, hyz]
    exact linked_self (WeightedPath.narrow hl) z
  | cons g t ih =>
    obtain ⟨hs, hg, u, hu, hpu, hxu⟩ := split_run hb hxS hpx
    obtain ⟨hr, _, v, hv, hpv, hyv⟩ := split_run hb hyS hpy
    obtain ⟨hl', hlS'⟩ := fresh_preserves hl hlS hg
    have hgs := (Finset.mem_sdiff.mp hg).1
    have he := hsup _ hxS _ hgs _ hu hpu
    have hw := hsup _ hyS _ hgs _ hv hpv
    have h := ih hl' hlS' hu hv (hx.next he) (hy.next hw) hxu hyv
    exact h.back (WeightedPath.narrow hl) (WeightedPath.widen he) (WeightedPath.widen hw)
      (hx.direction hs) (hy.direction hr)

theorem run_bound (hS : FamilyInDegree D S)
    (hb : DescentFlow.Bounds S P) (hsup : EdgeSupport S P k) (hslope : WeightedSlopeBound S P k b ρ)
    (hbase : 1 ≤ b) (hρ : 0 ≤ ρ) (hl : Through (2048 * k) l) (hlS : ∀ f ∈ l, f ∈ S)
    (hx : x ∈ S) (hr : WeightedPath.Ready l x s) :
    run S P k b t l x s z ≤ b ^ s * ρ ^ t.length := by
  have hb0 := zero_le_one.trans hbase
  induction t generalizing l x s with
  | nil =>
    simp only [run, DescentFlow.flow, List.length_nil, pow_zero, mul_one, id_eq]
    split
    · exact le_rfl
    · positivity
  | cons g t ih =>
    rw [run_cons, List.length_cons, pow_succ' ρ]
    split
    next h =>
      obtain ⟨hs, hg⟩ := h
      have hgs := (Finset.mem_sdiff.mp hg).1
      obtain ⟨hl', hlS'⟩ := fresh_preserves hl hlS hg
      let U := S.filter fun u => 0 < P x g u ∧
        0 < run S P k b t (g :: l) u (WeightedPath.step k x g u s) z
      have hus : U ⊆ S := (Finset.filter_subset _ _)
      have he (u) (hu : u ∈ U) := hsup x hx g hgs u (hus hu) (Finset.mem_filter.mp hu).2.1
      have ha : ∑ u ∈ U, P x g u * b ^ (edge k x g u).j ≤ ρ := by
        apply hslope x hx g hgs U hus (fun u hu => (Finset.mem_filter.mp hu).2.1)
        intro u hu v hv
        have hc := common hb hsup hl' hlS' (hus hu) (hus hv)
          (hr.next (he u hu)) (hr.next (he v hv))
          (Finset.mem_filter.mp hu).2.2 (Finset.mem_filter.mp hv).2.2
        exact hc.slope (WeightedPath.widen (he u hu)) (WeightedPath.widen (he v hv))
          (hr.direction hs) (hS x hx).1
      rw [mul_left_comm (b ^ s)]
      apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity))
      rw [Finset.sum_mul]
      unfold U
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun u hu => ?_
      have huS := hu
      have hn := hb.nonneg _ hx _ hgs _ huS
      split
      next hp =>
        have hm := hsup _ hx _ hgs _ huS hp.1
        apply (mul_le_mul_of_nonneg_left (ih hl' hlS' huS (hr.next hm)) hn).trans
        rw [WeightedPath.step, pow_add]
        exact le_of_eq (by ring)
      next hp =>
        rcases hn.eq_or_lt with hz | hh
        · simp [← hz]
        exact mul_nonpos_of_nonneg_of_nonpos hn (le_of_not_gt fun h => hp ⟨hh, h⟩)
    next => positivity

end DescentPath

open Classical in
theorem descent_path_mass (m : ℕ) (hk : 1 ≤ k) (hS : FamilyInDegree D S)
    (hb : DescentFlow.Bounds S P) (hsup : EdgeSupport S P k) (hslope : WeightedSlopeBound S P k b ρ)
    (hbase : 1 ≤ b) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hx : x ∈ S) :
    DescentFlow.mass S P (excluded (2048 * k) S) m [x] x ≤
      (S.card : ℝ) ^ m * ((S.card : ℝ) *
        (ρ ^ m + (m : ℝ) * ρ / b ^ (128 * k))) := by
  have hf (t : List F[X]) (z : F[X]) (_ : z ∈ S) :
      DescentPath.run S P k b t [x] x 0 z ≤ ρ ^ t.length := by
    have hr : WeightedPath.Ready [x] x 0 := ⟨1, 0, 0, prefix_one x, le_rfl⟩
    simpa only [pow_zero, one_mul] using
      DescentPath.run_bound (t := t) (z := z) hS hb hsup hslope hbase hρ
        (through_one _ (hS x hx).1) (by simpa using hx) hx hr
  have hs : (∑ i ∈ Finset.range m, ρ ^ (i + 1)) ≤ (m : ℝ) * ρ := by
    calc
      _ ≤ ∑ _ ∈ Finset.range m, ρ :=
        Finset.sum_le_sum fun i _ => pow_le_of_le_one hρ hρ' (by omega)
      _ = _ := by simp
  apply (hb.mass_upper_of_flow (ban := excluded (2048 * k) S)
    (step := WeightedPath.step k) (d := id) (s := 0) (B := 128 * k) hx hbase
    (by simp only [id_eq]; omega) m [x] hf).trans
  have hb0 := zero_le_one.trans hbase
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add, div_eq_mul_inv, inv_pow]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (le_of_eq (by ring))

end
end FunctionFieldLRC.Quadratic.LinearRange

