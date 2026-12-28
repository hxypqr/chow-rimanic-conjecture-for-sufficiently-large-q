import FunctionFieldLRC.Quadratic.PackedModel
import FunctionFieldLRC.Quadratic.Directions

/-!
# Pulling rational directions back from a compressed model

A capture at degree at most `a` is a relation with one extra coefficient.
It therefore survives, in either direction, a model preserving relations
of degree strictly below `n` whenever `a < n`.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] {a n : ℕ} {I S : Finset F[X]}
    {τ : F[X] → F[X]} {g : F[X]} {u v : List F[X]}

private theorem Preserves.direction_relation (hp : Preserves n I τ) (ha : a < n)
    (hu : ∀ x ∈ u, x ∈ I) (hg : g ∈ I)
    {B : F[X]} {A : Fin u.length → F[X]} (hb : B.natDegree ≤ a)
    (hA : ∀ i, (A i).natDegree ≤ a) :
    (∑ i, τ (u.get i) * A i) = τ g * B ↔ (∑ i, u.get i * A i) = g * B := by
  have short {p : F[X]} (h : p.natDegree ≤ a) : p ∈ degreeLT F n :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (h.trans_lt ha)))
  let c : Fin (u.length + 1) → F[X] := Fin.cons (-B) A
  have hc : ∀ i, c i ∈ degreeLT F n :=
    Fin.cases ((degreeLT F n).neg_mem (short hb)) (fun i => short (hA i))
  have hv : ∀ i : Fin (u.length + 1), (g :: u).get i ∈ I :=
    Fin.cases hg (fun i => hu _ (List.get_mem u i))
  have h := hp (u.length + 1) (g :: u).get c hv hc
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  change (τ g * (-B) + (∑ i, τ (u.get i) * A i) = 0 ↔
    g * (-B) + (∑ i, u.get i * A i) = 0) at h
  rw [mul_neg, mul_neg, neg_add_eq_zero, neg_add_eq_zero] at h
  exact ⟨fun he => (h.mp he.symm).symm, fun he => (h.mpr he.symm).symm⟩

theorem Preserves.inDirections_iff (hp : Preserves n I τ) (ha : a < n)
    (hu : ∀ x ∈ u, x ∈ I) (hg : g ∈ I) :
    InDirections a (u.map τ) (τ g) ↔ InDirections a u g := by
  let e : Fin u.length ≃ Fin (u.map τ).length := finCongr (by simp)
  have he (i : Fin u.length) : (u.map τ).get (e i) = τ (u.get i) := by
    simp [List.get_eq_getElem, e]
  have hsum (A : Fin (u.map τ).length → F[X]) :
      (∑ i, τ (u.get i) * A (e i)) = (∑ j, (u.map τ).get j * A j) :=
    Fintype.sum_equiv e _ _ (fun i => by rw [he])
  constructor
  · rintro ⟨B, A, hb, hd, hc, h⟩
    refine ⟨B, fun i => A (e i), hb, hd, fun i => hc _, ?_⟩
    apply (hp.direction_relation ha hu hg hd (fun i => hc (e i))).mp
    exact (hsum A).trans h
  · rintro ⟨B, A, hb, hd, hc, h⟩
    refine ⟨B, fun j => A (e.symm j), hb, hd, fun j => hc _, ?_⟩
    rw [← hsum]
    simpa only [Equiv.symm_apply_apply] using (hp.direction_relation ha hu hg hd hc).mpr h

variable [DecidableEq F[X]]

/-- Every tuple in the model has a lift, with the order and repetitions intact. -/
private theorem lift_tuple (hv : ∀ x ∈ v, x ∈ I.image τ) :
    ∃ u : List F[X], u.length = v.length ∧ (∀ x ∈ u, x ∈ I) ∧ u.map τ = v := by
  induction v with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons x v ih =>
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hv x List.mem_cons_self)
    obtain ⟨u, hl, hu, he⟩ := ih (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: u, by simp [hl], by simpa using And.intro hy hu, by simp [he]⟩

theorem Preserves.excluded_image (hp : Preserves n I τ) (ha : a < n)
    (hu : ∀ x ∈ u, x ∈ I) :
    excluded a (I.image τ) (u.map τ) = (excluded a I u).image τ := by
  have hv : ∀ x ∈ u.map τ, x ∈ I.image τ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Finset.mem_image_of_mem τ (hu y hy)
  ext y
  rw [Finset.mem_image, excluded_spec]
  constructor
  · rintro ⟨hy, _, h⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, excluded_spec.mpr ⟨hx, hu, (hp.inDirections_iff ha hu hx).mp h⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx, _, h⟩ := excluded_spec.mp hx
    exact ⟨Finset.mem_image_of_mem τ hx, hv, (hp.inDirections_iff ha hu hx).mpr h⟩

/-- For an injective model a lifted tuple captures exactly as many retained speeds. -/
theorem Preserves.lift_excluded (hp : Preserves n I τ) (hi : Set.InjOn τ (I : Set F[X]))
    (ha : a < n) (hv : ∀ x ∈ v, x ∈ I.image τ) :
    ∃ u : List F[X], u.length = v.length ∧ (∀ x ∈ u, x ∈ I) ∧ u.map τ = v ∧
      (excluded a (I.image τ) v).card = (excluded a I u).card := by
  obtain ⟨u, hl, hu, rfl⟩ := lift_tuple hv
  refine ⟨u, hl, hu, rfl, ?_⟩
  rw [hp.excluded_image ha hu]
  exact Finset.card_image_of_injOn (hi.mono (fun _ hx => (excluded_spec.mp hx).1))

/-- The original family may contain further speeds captured by the lifted tuple. -/
theorem Preserves.lift_excluded_le (hp : Preserves n I τ) (hi : Set.InjOn τ (I : Set F[X]))
    (hI : I ⊆ S) (ha : a < n) (hv : ∀ x ∈ v, x ∈ I.image τ) :
    ∃ u : List F[X], u.length = v.length ∧ (∀ x ∈ u, x ∈ S) ∧ u.map τ = v ∧
      (excluded a (I.image τ) v).card ≤ (excluded a S u).card := by
  obtain ⟨u, hl, hu, he, hc⟩ := hp.lift_excluded hi ha hv
  have hs : ∀ x ∈ u, x ∈ S := fun x hx => hI (hu x hx)
  refine ⟨u, hl, hs, he, hc.trans_le (Finset.card_le_card ?_)⟩
  intro x hx
  obtain ⟨hx, _, hd⟩ := excluded_spec.mp hx
  exact excluded_spec.mpr ⟨hI hx, hs, hd⟩

end FunctionFieldLRC.Quadratic.LinearRange
