import FunctionFieldLRC.Quadratic.Linked
import FunctionFieldLRC.Quadratic.Flow
import FunctionFieldLRC.Quadratic.Cancel

/-! # Comparing histories with a common endpoint -/

namespace FunctionFieldLRC.Quadratic.Track

open Polynomial Transition
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}
    {idx : F[X] → ℕ} {l t : List F[X]} {g x y u v z : F[X]} {s r : State F}

def base (F : Type*) [Fintype F] (k : ℕ) : ℝ :=
  (Fintype.card F : ℝ) / ((3 * k : ℕ) : ℝ)

open Classical in
def run (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) :=
  Walk.flow S (rationalKernel D k S idx).P (excluded (12 * k) S)
    (advanceState k) State.d (4 * k) (base F k)

open Classical in
def child (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (t l : List F[X]) (x : F[X]) (s : State F) (z g u : F[X]) : Prop :=
  u ∈ Walk.good S (rationalKernel D k S idx).P ∧
  0 < (rationalKernel D k S idx).P x g u ∧
  0 < run D k S idx t (g :: l) u (s.next (edge k x g u)) z

private theorem exists_positive {ι : Type*} {I : Finset ι} {w : ι → ℝ}
    (h : 0 < ∑ i ∈ I, w i) : ∃ i ∈ I, 0 < w i := by
  by_contra! hn
  exact h.not_ge (Finset.sum_nonpos hn)

open Classical in
theorem split_run (h : 0 < run D k S idx (g :: t) l x s z) :
    s.d < 4 * k ∧ g ∈ S \ excluded (12 * k) S l ∧
      ∃ u, child D k S idx t l x s z g u := by
  rw [run, Walk.flow] at h
  split at h
  next hp =>
    obtain ⟨u, hu, hpos⟩ := exists_positive h
    have hn := (rationalKernel D k S idx).P_nonneg x g u
    have h₁ := pos_of_mul_pos_right hpos hn
    exact ⟨hp.1, hp.2, u, hu, pos_of_mul_pos_left hpos h₁.le, h₁⟩
  next => exact (lt_irrefl _ h).elim

omit [Fintype F] in
theorem early (hs : s.Valid k l x) (hd : s.d < 4 * k) :
    InDirections (5 * k) l x := hs.1.direction (by have := hs.2.1; omega)

open Classical in
theorem common (hl : Through (12 * k) l) (hlS : ∀ f ∈ l, f ∈ S)
    (hs : s.Valid k l x) (hr : r.Valid k l y)
    (hx : 0 < run D k S idx t l x s z) (hy : 0 < run D k S idx t l y r z) :
    Linked k l x y := by
  induction t generalizing l x y s r with
  | nil =>
    have hxz : x = z := by
      by_contra hn
      simp [run, Walk.flow, hn] at hx
    have hyz : y = z := by
      by_contra hn
      simp [run, Walk.flow, hn] at hy
    rw [hxz, hyz]
    exact linked_self hl z
  | cons g t ih =>
    obtain ⟨hd, hg, u, _, hpu, hu⟩ := split_run hx
    obtain ⟨hd', _, v, _, hpv, hv⟩ := split_run hy
    obtain ⟨hl', hlS'⟩ := fresh_preserves hl hlS hg
    have he := edge_valid hpu
    have hw := edge_valid hpv
    have h := ih hl' hlS' (hs.next hd he) (hr.next hd' hw) hu hv
    exact h.back hl he hw (early hs hd) (early hr hd')

open Classical in
theorem child_slope (hl : Through (12 * k) l) (hlS : ∀ f ∈ l, f ∈ S)
    (hs : s.Valid k l x) (hd : s.d < 4 * k) (hx : x ≠ 0)
    (hg : g ∈ S \ excluded (12 * k) S l)
    (hu : child D k S idx t l x s z g u) (hv : child D k S idx t l x s z g v) :
    (edge k x g u).A * (edge k x g v).B = (edge k x g u).B * (edge k x g v).A := by
  obtain ⟨hl', hlS'⟩ := fresh_preserves hl hlS hg
  have he := edge_valid hu.2.1
  have hw := edge_valid hv.2.1
  have h := common hl' hlS' (hs.next hd he) (hs.next hd hw) hu.2.2 hv.2.2
  exact h.slope he hw (early hs hd) hx

open Classical in
theorem child_ratio {g' u' v' : F[X]}
    (hl : Through (12 * k) l) (hlS : ∀ f ∈ l, f ∈ S)
    (hs : s.Valid k l x) (hd : s.d < 4 * k)
    (hg : g ∈ S \ excluded (12 * k) S l)
    (hu : child D k S idx (g' :: t) l x s z g u) (hv : child D k S idx (g' :: t) l x s z g v)
    (hu' : child D k S idx t (g :: l) u (s.next (edge k x g u)) z g' u')
    (hv' : child D k S idx t (g :: l) v (s.next (edge k x g v)) z g' v') :
    ((edge k x g u).B * (edge k u g' u').A) * ((edge k x g v).C * (edge k v g' v').B) =
    ((edge k x g u).C * (edge k u g' u').B) * ((edge k x g v).B * (edge k v g' v').A) := by
  obtain ⟨hl', hlS'⟩ := fresh_preserves hl hlS hg
  obtain ⟨hdu, hg', _⟩ := split_run hu.2.2
  obtain ⟨hdv, _, _⟩ := split_run hv.2.2
  obtain ⟨hl'', hlS''⟩ := fresh_preserves hl' hlS' hg'
  have he := edge_valid hu.2.1
  have hw := edge_valid hv.2.1
  have he' := edge_valid hu'.2.1
  have hw' := edge_valid hv'.2.1
  have hsu := hs.next hd he
  have hsv := hs.next hd hw
  have h := common hl'' hlS'' (hsu.next hdu he') (hsv.next hdv hw') hu'.2.2 hv'.2.2
  exact h.adjacent hl' he hw he' hw' (early hs hd) (early hsu hdu) (early hsv hdv)

end
end FunctionFieldLRC.Quadratic.Track
