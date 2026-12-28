import FunctionFieldLRC.Quadratic.Cancel

/-!
# A weighted transition on a common rational direction

A reference output determines a reduced slope for the entire fiber.
If there is another edge, its adjacent ratio at the reference output
provides a single polynomial containing every surviving divisor. On the
last edge the surviving degree is zero and the fixed polynomial is one.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Transition

private theorem cutoff_rate {q : ℕ} (hq : 100000 ≤ q) (k : ℕ) :
    6 * (k : ℝ) / cutoff q ≤ 600 * (k : ℝ) / q := by
  have hmin : 1000 ≤ cutoff q := cutoff_lower hq
  have hbound : q ≤ 100 * cutoff q := by unfold cutoff; omega
  have hr : (q : ℝ) ≤ 100 * cutoff q := by exact_mod_cast hbound
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The common slope and adjacent coordinate ratio give the uniform
weighted mass bound, with no prior bound on individual denominator groups. -/
theorem fiber_step {F : Type*} [Field F] [Fintype F] {k D : ℕ} {S : Finset F[X]}
    {idx : F[X] → ℕ} {x g : F[X]} {U : Finset F[X]}
    (hk : 1 ≤ k) (hq : 100000 ≤ Fintype.card F)
    (hd : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X])) (hx : x ∈ S) (hg : g ∈ S)
    (hp : ∀ u ∈ U, 0 < (rationalKernel D k S idx).P x g u)
    (hslope : ∀ u ∈ U, ∀ v ∈ U,
      (edge k x g u).A * (edge k x g v).B = (edge k x g u).B * (edge k x g v).A)
    (s : State F) (δ : F[X] → ℕ)
    (hnext : (∀ u ∈ U, δ u = 0) ∨ ∃ (g' : F[X]) (Y : F[X] → F[X]),
      (∀ u ∈ U, 0 < (rationalKernel D k S idx).P u g' (Y u) ∧
        δ u = (s.next (edge k x g u)).delta (edge k u g' (Y u))) ∧
      (∀ u ∈ U, ∀ v ∈ U,
        ((edge k x g u).B * (edge k u g' (Y u)).A) *
          ((edge k x g v).C * (edge k v g' (Y v)).B) =
        ((edge k x g u).C * (edge k u g' (Y u)).B) *
          ((edge k x g v).B * (edge k v g' (Y v)).A))) :
    (∑ u ∈ U, ((Fintype.card F : ℝ) / ((3 * k : ℕ) : ℝ)) ^ δ u *
        (rationalKernel D k S idx).P x g u) ≤
      600 * (k : ℝ) / Fintype.card F := by
  rcases U.eq_empty_or_nonempty with h0 | ⟨v, hv⟩
  · rw [h0, Finset.sum_empty]
    positivity
  let E := edge k x g
  have he (u : F[X]) (hu : u ∈ U) : (E u).Valid k x g u := edge_valid (hp u hu)
  obtain ⟨a, b, ha, hb, hab, href⟩ := (he v hv).slope
  have hratio (u : F[X]) (hu : u ∈ U) : (E u).A * b = (E u).B * a :=
    (he v hv).transfer_slope (e' := E u) href (hslope u hu v hv)
  have hgroup (u : F[X]) (hu : u ∈ U) :
      Slope.InGroup x g a b (max a.natDegree b.natDegree) (E u).j (E u).C u := by
    obtain ⟨_, _, _, _, _, h⟩ := (he u hu).factor ha hb hab (hratio u hu)
    exact h
  have hfixed : ∃ R : F[X], R ≠ 0 ∧ R.natDegree ≤ 3 * k ∧ ∀ u ∈ U,
      δ u ≤ (E u).j ∧ SurvivingDenominator k (E u).j (δ u) R (E u).C := by
    rcases hnext with hzero | ⟨g', Y, hw, hcross⟩
    · refine ⟨1, one_ne_zero, by simp, ?_⟩
      intro u hu
      rw [hzero u hu]
      exact ⟨Nat.zero_le _, (he u hu).C_monic, (he u hu).C_le, 1, monic_one, dvd_refl _,
        by simp, by simp, one_dvd _, by simp⟩
    · let W := fun u => edge k u g' (Y u)
      have hw' (u : F[X]) (hu : u ∈ U) : (W u).Valid k u g' (Y u) :=
        edge_valid (hw u hu).1
      let P := (E v).C * (W v).B
      let T := (E v).B * (W v).A
      have hP : P ≠ 0 := mul_ne_zero (he v hv).C_ne (hw' v hv).B_ne
      have hT : T ≠ 0 := mul_ne_zero (he v hv).B_ne (hw' v hv).A_ne
      have hJ := (he v hv).lt
      have hJ' := (hw' v hv).lt
      have hpdeg : P.natDegree ≤ 2 * k :=
        natDegree_mul_le.trans
          ((Nat.add_le_add (he v hv).C_le (hw' v hv).B_le).trans (by omega))
      have htdeg : T.natDegree ≤ 2 * k :=
        natDegree_mul_le.trans
          ((Nat.add_le_add (he v hv).B_le (hw' v hv).A_le).trans (by omega))
      refine ⟨P * b, mul_ne_zero hP hb, (he v hv).fixed_degree ha hb hab href hpdeg, ?_⟩
      intro u hu
      rw [(hw u hu).2]
      exact ⟨s.next_delta_le (E u) (W u), s.surviving (he u hu) (hw' u hu)
        ha hb hab (hratio u hu) hP hpdeg hT htdeg (hcross v hv u hu)⟩
  obtain ⟨R, hR, hRd, hU⟩ := hfixed
  have hm : 1 ≤ cutoff (Fintype.card F) := (show 1 ≤ 1000 by decide).trans (cutoff_lower hq)
  exact (transition_weighted_direction (rationalKernel D k S idx) hk hm hd hi hx hg
    ha hb hab rfl (fun _ => R) (fun _ _ => ⟨hR, hRd⟩) (fun u => (E u).j) δ
    (fun u => (E u).C) (fun u hu => ⟨(he u hu).lt, hU u hu⟩) hgroup).trans (cutoff_rate hq k)

end FunctionFieldLRC.Quadratic
