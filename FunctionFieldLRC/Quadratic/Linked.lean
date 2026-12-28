import FunctionFieldLRC.Quadratic.Edge

/-!
# Recovering local ratios from a common endpoint

Two continuations to the same endpoint give proportional coefficient
vectors at every earlier position. The arguments use polynomial identities
only. Before the first crossing a degree 5k representation is available,
so adding one unreduced edge still fits the 6k comparison bound.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial

variable {F : Type*} [Field F] {k L : ℕ} {x y g u v : F[X]}
  {l : List F[X]} {e w : Edge F}

structure Rep (L : ℕ) (l : List F[X]) (x : F[X]) where
  B : F[X]
  A : Fin l.length → F[X]
  ne : B ≠ 0
  deg : B.natDegree ≤ L
  short : ∀ i, (A i).natDegree ≤ L
  eqn : (∑ i, l.get i * A i) = x * B

theorem InDirections.rep (h : InDirections L l x) : Nonempty (Rep L l x) := by
  obtain ⟨B, A, hb, hd, ha, he⟩ := h
  exact ⟨⟨B, A, hb, hd, ha, he⟩⟩

set_option maxHeartbeats 800000 in
-- The dependent Fin.cons representation requires a larger reduction budget.
noncomputable def Rep.push (p : Rep (5 * k) l x) (h : e.Valid k x g u) :
    Rep (6 * k) (g :: l) u where
  B := e.C * p.B
  A := Fin.cons (e.B * p.B) (fun i => p.A i * e.A)
  ne := mul_ne_zero h.C_ne p.ne
  deg := natDegree_mul_le.trans (by have := h.C_le; have := h.lt; have := p.deg; omega)
  short := by
    intro i
    have := h.lt
    refine Fin.cases ?_ (fun t => ?_) i
    · change (e.B * p.B).natDegree ≤ _
      exact natDegree_mul_le.trans (by have := h.B_le; have := p.deg; omega)
    · change (p.A t * e.A).natDegree ≤ _
      exact natDegree_mul_le.trans (by have := h.A_le; have := p.short t; omega)
  eqn := by
    let a : Fin (l.length + 1) → F[X] := Fin.cons (e.B * p.B) (fun j => p.A j * e.A)
    change (∑ i : Fin (l.length + 1), (g :: l).get i * a i) = u * (e.C * p.B)
    rw [Fin.sum_univ_succ]
    change g * (e.B * p.B) + (∑ i : Fin l.length, l.get i * (p.A i * e.A)) = u * (e.C * p.B)
    simp only [← mul_assoc, ← Finset.sum_mul, p.eqn, ← h.relation]
    ring

def Linked (k : ℕ) (l : List F[X]) (x y : F[X]) : Prop :=
  ∀ (p : Rep (6 * k) l x) (q : Rep (6 * k) l y),
    ∃ r t : F[X], r ≠ 0 ∧ t ≠ 0 ∧ ∀ i, p.A i * r = q.A i * t

theorem linked_self (hl : Through (12 * k) l) (x : F[X]) : Linked k l x x :=
  fun p q => ⟨q.B, p.B, q.ne, p.ne,
    hl.unique_ratio (by omega) p.short q.short p.deg q.deg p.eqn q.eqn⟩

theorem Linked.back (h : Linked k (g :: l) u v) (hl : Through (12 * k) l)
    (he : e.Valid k x g u) (hw : w.Valid k y g v)
    (hx : InDirections (5 * k) l x) (hy : InDirections (5 * k) l y) :
    Linked k l x y := by
  obtain ⟨p⟩ := hx.rep
  obtain ⟨q⟩ := hy.rep
  obtain ⟨r, t, hr, ht, hrt⟩ := h (p.push he) (q.push hw)
  intro a b
  have h₁ := hl.unique_ratio (d := 6 * k) (by omega) a.short
    (fun i => (p.short i).trans (show 5 * k ≤ 6 * k by omega)) a.deg
    (p.deg.trans (by omega)) a.eqn p.eqn
  have h₂ := hl.unique_ratio (d := 6 * k) (by omega) b.short
    (fun i => (q.short i).trans (show 5 * k ≤ 6 * k by omega)) b.deg
    (q.deg.trans (by omega)) b.eqn q.eqn
  refine ⟨p.B * e.A * r * b.B, q.B * w.A * t * a.B,
    mul_ne_zero (mul_ne_zero (mul_ne_zero p.ne he.A_ne) hr) b.ne,
    mul_ne_zero (mul_ne_zero (mul_ne_zero q.ne hw.A_ne) ht) a.ne, fun i => ?_⟩
  have h₃ : p.A i * e.A * r = q.A i * w.A * t := hrt i.succ
  calc
    _ = a.A i * p.B * (e.A * r * b.B) := by ring
    _ = p.A i * e.A * r * (a.B * b.B) := by rw [h₁]; ring
    _ = b.A i * q.B * (w.A * t * a.B) := by rw [h₃, h₂]; ring
    _ = _ := by ring

theorem Linked.slope (h : Linked k (g :: l) u v) (he : e.Valid k x g u)
    (hw : w.Valid k x g v) (hx : InDirections (5 * k) l x) (hx0 : x ≠ 0) :
    e.A * w.B = e.B * w.A := by
  obtain ⟨p⟩ := hx.rep
  obtain ⟨r, t, hr, _, hrt⟩ := h (p.push he) (p.push hw)
  have hs : e.B * p.B * r = w.B * p.B * t := hrt 0
  have hs' : e.B * r = w.B * t :=
    mul_right_cancel₀ p.ne (by rw [mul_right_comm e.B, mul_right_comm w.B]; exact hs)
  have ha : ∃ i, p.A i ≠ 0 := by
    by_contra! hn
    apply mul_ne_zero hx0 p.ne
    rw [← p.eqn]
    simp [hn]
  obtain ⟨i, hi⟩ := ha
  have hi' : p.A i * e.A * r = p.A i * w.A * t := hrt i.succ
  have hi'' : e.A * r = w.A * t := mul_left_cancel₀ hi (by rwa [← mul_assoc, ← mul_assoc])
  apply mul_right_cancel₀ hr
  rw [mul_right_comm e.A, mul_right_comm e.B, hi'', hs']
  ring

theorem Linked.coordinate (h : Linked k (g :: l) u v) (hl : Through (12 * k) l)
    (he : e.Valid k x g u) (hw : w.Valid k y g v)
    (hx : InDirections (5 * k) l x) (hy : InDirections (5 * k) l y)
    (a : Rep (6 * k) l x) (b : Rep (6 * k) l y) (i : Fin l.length) :
    a.A i * e.A * w.B * b.B = b.A i * w.A * e.B * a.B := by
  obtain ⟨p⟩ := hx.rep
  obtain ⟨q⟩ := hy.rep
  obtain ⟨r, t, hr, _, hrt⟩ := h (p.push he) (q.push hw)
  have h₁ := hl.unique_ratio (d := 6 * k) (by omega) a.short
    (fun j => (p.short j).trans (show 5 * k ≤ 6 * k by omega)) a.deg
    (p.deg.trans (by omega)) a.eqn p.eqn i
  have h₂ := hl.unique_ratio (d := 6 * k) (by omega) b.short
    (fun j => (q.short j).trans (show 5 * k ≤ 6 * k by omega)) b.deg
    (q.deg.trans (by omega)) b.eqn q.eqn i
  have h₃ : p.A i * e.A * r = q.A i * w.A * t := hrt i.succ
  have h₄ : e.B * p.B * r = w.B * q.B * t := hrt 0
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero p.ne q.ne) hr)
  calc
    _ = a.A i * p.B * (e.A * r * w.B * b.B * q.B) := by ring
    _ = p.A i * e.A * r * (w.B * b.B * q.B * a.B) := by rw [h₁]; ring
    _ = w.B * q.B * t * (q.A i * b.B * w.A * a.B) := by rw [h₃]; ring
    _ = _ := by rw [← h₂, ← h₄]; ring

theorem Linked.adjacent {e' w' : Edge F} {g' u' v' : F[X]}
    (h : Linked k (g' :: g :: l) u' v') (hl : Through (12 * k) (g :: l))
    (he : e.Valid k x g u) (hw : w.Valid k x g v)
    (he' : e'.Valid k u g' u') (hw' : w'.Valid k v g' v')
    (hx : InDirections (5 * k) l x)
    (hu : InDirections (5 * k) (g :: l) u) (hv : InDirections (5 * k) (g :: l) v) :
    (e.B * e'.A) * (w.C * w'.B) = (e.C * e'.B) * (w.B * w'.A) := by
  obtain ⟨p⟩ := hx.rep
  have ha := h.coordinate hl he' hw' hu hv (p.push he) (p.push hw) 0
  change e.B * p.B * e'.A * w'.B * (w.C * p.B) =
    w.B * p.B * w'.A * e'.B * (e.C * p.B) at ha
  apply mul_right_cancel₀ (mul_ne_zero p.ne p.ne)
  exact (show _ = e.B * p.B * e'.A * w'.B * (w.C * p.B) by ring).trans
    (ha.trans (by ring))

end FunctionFieldLRC.Quadratic
