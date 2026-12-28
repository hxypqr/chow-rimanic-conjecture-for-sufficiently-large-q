import FunctionFieldLRC.Quadratic.SecantSlopes

/-!
# Ratio incidences through a fixed exterior direction

For z = f - r • g, let a and a/r be slopes from f and g to x.
The corresponding points u and v lie on one line through z. If z is
exterior then u and v are distinct, without requiring f, g, x to be
noncollinear. For a fixed u the possible x are intermediate points on
the line from f to u. Their number is absorbed by the inverse line weight.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {S : Finset F[X]} {f g u x : F[X]} {a r : F}

theorem secant_slopePoint (hm : ∀ p ∈ S, p.Monic) (hf : f ∈ S) (hg : g ∈ S)
    (hfg : f ≠ g) (hr : r ≠ 0) (hmiss : ¬ Direction S (f - r • g))
    (ha : a ∈ slopes S f x) (hb : a / r ∈ slopes S g x) :
    slopePoint S f x a ∈ secants (f - r • g) S := by
  classical
  let u := slopePoint S f x a
  let v := slopePoint S g x (a / r)
  let z := f - r • g
  obtain ⟨hu, c, hc, he⟩ := slopePoint_spec ha
  obtain ⟨hv, d, hd, he'⟩ := slopePoint_spec hb
  have hrel : z = c • u - (r*d) • v := by
    dsimp [z, u, v]
    rw [← smul_smul, ← he, ← he', smul_sub, smul_smul, mul_div_cancel₀ _ hr]
    abel
  have hz : z ≠ 0 := by
    intro hz
    exact hfg (monic_smul_eq (hm _ hf) (hm _ hg) (sub_eq_zero.mp hz))
  have hne : u ≠ v := by
    intro h
    rw [← h, ← sub_smul] at hrel
    have h0 : c - r*d ≠ 0 := fun h' => hz (by rw [hrel,h',zero_smul])
    exact hmiss ⟨u,hu,_,h0,hrel⟩
  refine Finset.mem_filter.mpr ⟨hu,v,hv,hne,?_⟩
  have hd' := mul_ne_zero hr hd
  refine ⟨-((r*d)⁻¹), (r*d)⁻¹ * c, mul_ne_zero (inv_ne_zero hd') hc, ?_⟩
  change v = _ • z + _ • u
  rw [hrel, neg_smul, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hd', one_smul]
  abel

open Classical in
def intermediates (S : Finset F[X]) (f g : F[X]) :=
  (slopes S f g).image (slopePoint S f g)

theorem reverse_slope (hm : ∀ p ∈ S, p.Monic) (hf : f ∈ S) (hx : x ∈ S)
    (ha : a ∈ slopes S f x) :
    x ∈ intermediates S f (slopePoint S f x a) ∧
      (slopes S f x).card = (slopes S f (slopePoint S f x a)).card := by
  classical
  have hu := (slopePoint_spec ha).1
  obtain ⟨hl,huf,hux⟩ := slopePoint_ne hm hf hx ha
  exact ⟨Finset.mem_image.mpr (exists_slopePoint hm hu hx huf.symm hux.symm hl.symm),
    slopes_card_onLine hm hf hx hu (mem_slopes.mp ha).1 huf.symm hl⟩

open Classical in
private theorem row_point (hm : ∀ p ∈ S, p.Monic) (hf : f ∈ S) (hg : g ∈ S)
    (hfg : f ≠ g) (hr : r ≠ 0) (hmiss : ¬ Direction S (f - r • g))
    (hx : x ∈ S) :
    (∑ _a ∈ (slopes S f x).filter (fun a => a / r ∈ slopes S g x),
      ((slopes S f x).card : ℝ)⁻¹) ≤
      ∑ u ∈ secants (f - r • g) S,
        if x ∈ intermediates S f u then ((slopes S f u).card : ℝ)⁻¹ else 0 := by
  classical
  let T := (slopes S f x).filter (fun a => a / r ∈ slopes S g x)
  have hU : T.image (slopePoint S f x) ⊆ secants (f - r • g) S := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp ha
    exact secant_slopePoint hm hf hg hfg hr hmiss ha hb
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hU ?_)
  · have hi := (slopePoint_injOn hm hf hx).mono
      (show (T : Set F) ⊆ slopes S f x from fun _ ha => (Finset.mem_filter.mp ha).1)
    rw [Finset.sum_image hi]
    apply Finset.sum_le_sum
    intro a ha
    have hh := reverse_slope hm hf hx (Finset.mem_filter.mp ha).1
    rw [if_pos hh.1, hh.2]
  · intro u _ _
    split <;> positivity

open Classical in
theorem secant_row (hm : ∀ p ∈ S, p.Monic) (hf : f ∈ S) (hg : g ∈ S)
    (hfg : f ≠ g) (hr : r ≠ 0) (hmiss : ¬ Direction S (f - r • g)) :
    (∑ x ∈ S, ∑ _a ∈ (slopes S f x).filter (fun a => a / r ∈ slopes S g x),
      ((slopes S f x).card : ℝ)⁻¹) ≤ (secants (f - r • g) S).card := by
  classical
  refine (Finset.sum_le_sum fun x hx => row_point hm hf hg hfg hr hmiss hx).trans ?_
  rw [Finset.sum_comm]
  have hone (u : F[X]) :
      (∑ x ∈ S, if x ∈ intermediates S f u then ((slopes S f u).card : ℝ)⁻¹ else 0) ≤ 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : S.filter (fun x => x ∈ intermediates S f u) ⊆ intermediates S f u :=
      fun _ hx => (Finset.mem_filter.mp hx).2
    have hle : (S.filter (fun x => x ∈ intermediates S f u)).card ≤ (slopes S f u).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    rcases (slopes S f u).card.eq_zero_or_pos with hz | hp
    · simp [hz]
    · rw [← div_eq_mul_inv]
      exact (div_le_one (by exact_mod_cast hp : 0 < ((slopes S f u).card : ℝ))).mpr
        (by exact_mod_cast hle)
  simpa using Finset.sum_le_sum (s := secants (f - r • g) S) (fun u _ => hone u)

end
end FunctionFieldLRC.Quadratic.LinearRange
