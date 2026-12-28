import FunctionFieldLRC.Quadratic.Linked
import FunctionFieldLRC.Quadratic.Tuples

/-!
# Short walks with a quadratic degree window

Count paths of length 2k with a fixed generator list. All prefixes have
degree at most 2k². The endpoint determines each successive slope once
the preceding steps are known. Summing the slope estimate at each step
therefore costs only one factor of the family size per generator list.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] {k D : ℕ} {S : Finset F[X]}
  {P : F[X] → F[X] → F[X] → ℝ} {l t : List F[X]} {x y z g u : F[X]} {ρ : ℝ}

/-- A positive transition admits the fixed short polynomial relation. -/
def EdgeSupport (S : Finset F[X]) (P : F[X] → F[X] → F[X] → ℝ) (k : ℕ) : Prop :=
  ∀ x ∈ S, ∀ g ∈ S, ∀ u ∈ S, 0 < P x g u → (edge k x g u).Valid k x g u

/-- Row mass bound on every nonempty or empty positive set on a single slope. -/
def SlopeBound (S : Finset F[X]) (P : F[X] → F[X] → F[X] → ℝ) (k : ℕ) (ρ : ℝ) : Prop :=
  ∀ x ∈ S, ∀ g ∈ S, ∀ U ⊆ S, (∀ u ∈ U, 0 < P x g u) →
    (∀ u ∈ U, ∀ v ∈ U, (edge k x g u).A * (edge k x g v).B =
      (edge k x g u).B * (edge k x g v).A) → (∑ u ∈ U, P x g u) ≤ ρ

namespace WidePath

/-- Budget enough room for each remaining edge to contribute degree k. -/
def Ready (k : ℕ) (t l : List F[X]) (x : F[X]) : Prop :=
  ∃ C j d, Prefix l x C j d ∧ j + d + t.length * k ≤ 2 * k ^ 2

theorem Ready.direction (h : Ready k t l x) : InDirections (5 * k ^ 2) l x := by
  obtain ⟨_, _, _, hp, hb⟩ := h
  exact hp.direction (by omega)

theorem Ready.next {e : Edge F} (h : Ready k (g :: t) l x)
    (he : e.Valid k x g u) : Ready k t (g :: l) u := by
  obtain ⟨C, j, d, hp, hb⟩ := h
  rw [List.length_cons, Nat.succ_mul] at hb
  have h' := hp.advance (G := 1) (c := C) (g := 0) (a := e.A) (l := e.j) (f := g)
    (one_mul C).symm (by simpa using hp.2.1) (by simpa using he.A_le)
    he.B_le he.C_ne he.C_le (by simpa using he.relation.symm : u * e.C = x * (1 * e.A) + g * e.B)
  exact ⟨e.C, e.j, d + (j - 0), h', by have := he.lt; omega⟩

theorem widen {e : Edge F} (he : e.Valid k x g u) : e.Valid (k ^ 2) x g u :=
  ⟨he.A_ne, he.B_ne, he.C_monic, he.primitive, he.relation, he.degree_eq,
    he.lt.trans_le (by nlinarith [he.lt])⟩

variable [DecidableEq F[X]]

/-- Mass of paths with a prescribed terminal speed z. -/
def run (S : Finset F[X]) (P : F[X] → F[X] → F[X] → ℝ) (k : ℕ) :
    List F[X] → List F[X] → F[X] → F[X] → ℝ
  | [], _, x, z => if x = z then 1 else 0
  | g :: t, l, x, z =>
    if g ∈ S \ excluded (12 * k ^ 2) S l then
      ∑ u ∈ Walk.good S P, P x g u * run S P k t (g :: l) u z
    else 0

theorem sum_run (hx : x ∈ S) (k : ℕ) (t l : List F[X]) :
    ∑ z ∈ S, run S P k t l x z = Walk.fixed S P (excluded (12 * k ^ 2) S) t l x := by
  induction t generalizing l x with
  | nil => simp [run, Walk.fixed, hx]
  | cons g t ih =>
    by_cases hg : g ∈ S \ excluded (12 * k ^ 2) S l
    · simp only [run, Walk.fixed, if_pos hg]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.mul_sum, ih (Walk.good_sub hu)]
    · simp [run, Walk.fixed, hg]

theorem split_run (hb : Walk.Bounds S P) (hx : x ∈ S)
    (h : 0 < run S P k (g :: t) l x z) :
    g ∈ S \ excluded (12 * k ^ 2) S l ∧ ∃ u ∈ S, 0 < P x g u ∧ 0 < run S P k t (g :: l) u z := by
  rw [run] at h
  split at h
  next hg =>
    refine ⟨hg, ?_⟩
    by_contra! hn
    apply h.not_ge
    refine Finset.sum_nonpos fun u hu => ?_
    have hus := Walk.good_sub hu
    have hn' := hb.nonneg _ hx _ (Finset.mem_sdiff.mp hg).1 _ hus
    rcases hn'.eq_or_lt with hz | hp
    · simp [← hz]
    exact mul_nonpos_of_nonneg_of_nonpos hn' (hn u hus hp)
  next => exact (lt_irrefl _ h).elim

theorem common (hb : Walk.Bounds S P) (hsup : EdgeSupport S P k)
    (hl : Through (12 * k ^ 2) l) (hlS : ∀ f ∈ l, f ∈ S)
    (hxS : x ∈ S) (hyS : y ∈ S) (hx : Ready k t l x) (hy : Ready k t l y)
    (hpx : 0 < run S P k t l x z) (hpy : 0 < run S P k t l y z) :
    Linked (k ^ 2) l x y := by
  induction t generalizing l x y with
  | nil =>
    have hxz : x = z := by by_contra hn; simp [run, hn] at hpx
    have hyz : y = z := by by_contra hn; simp [run, hn] at hpy
    rw [hxz, hyz]
    exact linked_self hl z
  | cons g t ih =>
    obtain ⟨hg, u, hu, hpu, hr⟩ := split_run hb hxS hpx
    obtain ⟨_, v, hv, hpv, ht⟩ := split_run hb hyS hpy
    obtain ⟨hl', hlS'⟩ := fresh_preserves hl hlS hg
    have hgs := (Finset.mem_sdiff.mp hg).1
    have he := hsup _ hxS _ hgs _ hu hpu
    have hw := hsup _ hyS _ hgs _ hv hpv
    have h := ih hl' hlS' hu hv (hx.next he) (hy.next hw) hr ht
    exact h.back hl (widen he) (widen hw) hx.direction hy.direction

theorem run_bound (hS : FamilyInDegree D S) (hb : Walk.Bounds S P)
    (hsup : EdgeSupport S P k) (hslope : SlopeBound S P k ρ) (hρ : 0 ≤ ρ)
    (hl : Through (12 * k ^ 2) l) (hlS : ∀ f ∈ l, f ∈ S)
    (hx : x ∈ S) (hr : Ready k t l x) : run S P k t l x z ≤ ρ ^ t.length := by
  induction t generalizing l x with
  | nil => simp [run]; split <;> simp
  | cons g t ih =>
    rw [run, List.length_cons, pow_succ' ρ]
    split
    next hg =>
      have hgs := (Finset.mem_sdiff.mp hg).1
      obtain ⟨hl', hlS'⟩ := fresh_preserves hl hlS hg
      let U := (Walk.good S P).filter fun u => 0 < P x g u ∧ 0 < run S P k t (g :: l) u z
      have hus : U ⊆ S := (Finset.filter_subset _ _).trans Walk.good_sub
      have he (u) (hu : u ∈ U) := hsup x hx g hgs u (hus hu) (Finset.mem_filter.mp hu).2.1
      have ha : ∑ u ∈ U, P x g u ≤ ρ := by
        apply hslope x hx g hgs U hus (fun u hu => (Finset.mem_filter.mp hu).2.1)
        intro u hu v hv
        have h := common hb hsup hl' hlS' (hus hu) (hus hv)
          (hr.next (he u hu)) (hr.next (he v hv))
          (Finset.mem_filter.mp hu).2.2 (Finset.mem_filter.mp hv).2.2
        exact h.slope (widen (he u hu)) (widen (he v hv)) hr.direction (hS x hx).1
      apply le_trans _ (mul_le_mul_of_nonneg_right ha (pow_nonneg hρ _))
      rw [Finset.sum_mul]
      unfold U
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun u hu => ?_
      have huS := Walk.good_sub hu
      have hn := hb.nonneg _ hx _ hgs _ huS
      split
      next hp =>
        have hm := hsup _ hx _ hgs _ huS hp.1
        exact mul_le_mul_of_nonneg_left (ih hl' hlS' huS (hr.next hm)) hn
      next hp =>
        rcases hn.eq_or_lt with hz | hh
        · simp [← hz]
        exact mul_nonpos_of_nonneg_of_nonpos hn (le_of_not_gt fun h => hp ⟨hh, h⟩)
    next => exact mul_nonneg hρ (pow_nonneg hρ _)

end WidePath

open Classical in
/-- Averaging first over endpoints and then over independent generator lists. -/
theorem path_mass_of_slope (hS : FamilyInDegree D S) (hb : Walk.Bounds S P)
    (hsup : EdgeSupport S P k) (hslope : SlopeBound S P k ρ) (hρ : 0 ≤ ρ)
    (hx : x ∈ S) :
    Walk.mass S P (excluded (12 * k ^ 2) S) (2 * k) [x] x ≤
      (S.card : ℝ) ^ (2 * k) * ((S.card : ℝ) * ρ ^ (2 * k)) := by
  apply Walk.mass_upper
  intro t ht
  rw [← WidePath.sum_run hx]
  have hr : WidePath.Ready k t [x] x := by
    refine ⟨1, 0, 0, prefix_one x, ?_⟩
    rw [ht]
    exact le_of_eq (by ring)
  have h (z) (_ : z ∈ S) : WidePath.run S P k t [x] x z ≤ ρ ^ (2 * k) := by
    rw [← ht]
    exact WidePath.run_bound hS hb hsup hslope hρ (through_one _ (hS x hx).1)
      (by simpa using hx) hx hr
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S (WidePath.run S P k t [x] x)
    (ρ ^ (2 * k)) h

open Classical in
theorem wide_path_mass [Fintype F] (_hk : 1 ≤ k) (hS : FamilyInDegree D S)
    (hb : Walk.Bounds S P) (hsup : EdgeSupport S P k)
    (hslope : SlopeBound S P k (100 / (Fintype.card F : ℝ))) (hx : x ∈ S) :
    Walk.mass S P (excluded (12 * k ^ 2) S) (2 * k) [x] x ≤
      (S.card : ℝ) ^ (2 * k) * ((S.card : ℝ) * (100 / (Fintype.card F : ℝ)) ^ (2 * k)) :=
  path_mass_of_slope hS hb hsup hslope (by positivity) hx

end
end FunctionFieldLRC.Quadratic.LinearRange
