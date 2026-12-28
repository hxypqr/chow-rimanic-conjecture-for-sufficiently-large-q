import FunctionFieldLRC.LinearQuadratic
import FunctionFieldLRC.Quadratic.ExponentSum

/-!
# The exact law on a fibre over a principal polynomial block

A simultaneous hit in the prescribed fibre makes all its joint hit sets
translates of vector spaces. The common numerator computation on the
unrestricted space then counts each of these vector spaces exactly.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial BlockIntersection Removal Association
noncomputable section

variable {F : Type*} [Field F] {n D k r : ℕ} {M : F[X]}
    {J : Finset F[X]} {B : F[X] → F[X]} {b : F[X] → ℕ}

private theorem block_degree (hn : M.natDegree + r ≤ n) :
    polynomialBlock r M ≤ degreeLT F n := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hp
  by_cases hM : M = 0
  · simp [hM]
  by_cases hz' : z = 0
  · simp [hz']
  rw [mem_degreeLT, degree_eq_natDegree hz'] at hz
  have hzlt : z.natDegree < r := WithBot.coe_lt_coe.mp hz
  rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero hM hz'), natDegree_mul hM hz']
  exact WithBot.coe_lt_coe.mpr (show M.natDegree + z.natDegree < n by omega)

theorem project_kills_iff (hn : M.natDegree + r ≤ n) (x : CoeffSpace F n) :
    kills (coeffSubspace n (polynomialBlock r M)) x ↔ event M r x := by
  have ha := agrees_polynomial_iff (block_degree hn) 0 x
  rw [agrees, sub_zero] at ha
  rw [ha, event_iff]
  simp only [coeffPairing, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  refine ⟨fun h p hp => h _ (mem_polynomialBlock.mpr ⟨p, hp, rfl⟩), ?_⟩
  intro h p hp
  obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hp
  exact h z hz

private theorem kills_sub_right {U : Submodule F (CoeffSpace F n)} {x y : CoeffSpace F n}
    (hy : kills U y) : kills U x ↔ kills U (x - y) := by
  unfold kills at hy ⊢
  rw [map_sub]
  exact ⟨fun hx => Submodule.sub_mem _ hx hy, fun h => by
    simpa only [sub_add_cancel] using Submodule.add_mem _ h hy⟩

variable [Fintype F]

open Classical in
def projectLaw (W : Submodule F F[X]) (x : CoeffSpace F n) : Law (CoeffSpace F n) :=
  Law.uniformOn (Finset.univ.filter (agrees (coeffSubspace n W) x))
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, agrees_iff.mpr (fun _ _ => rfl)⟩⟩

theorem project_prob_eq (W : Submodule F F[X]) (x : CoeffSpace F n)
    (E : CoeffSpace F n → Prop) :
    (projectLaw W x).prob E =
      (Nat.card {y // agrees (coeffSubspace n W) x y ∧ E y} : ℝ) /
      (Nat.card {y // agrees (coeffSubspace n W) x y} : ℝ) := by
  classical
  rw [projectLaw, Law.prob_uniformOn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, Finset.filter_filter]

variable {x : CoeffSpace F (D + k)}

theorem project_probability
    (hm : M ≠ 0) (hn : M.natDegree + r ≤ D + k) (hd : FamilyInDegree D J)
    (hb : ∀ g ∈ J, B g ≠ 0 ∧ B g ∣ M ∧ (B g).natDegree ≤ b g)
    (hs : ∀ g ∈ J, M.natDegree + r + (b g - (B g).natDegree) ≤ D + k)
    (hw : ∀ g ∈ J, polynomialBlock r M ⊔ polynomialBlock k g =
      polynomialBlock (r + b g) (M / B g))
    (hex : ∃ y, agrees (coeffSubspace (D + k) (polynomialBlock r M)) x y ∧
      ∀ g ∈ J, InKernel D k g y) :
    (projectLaw (polynomialBlock r M) x).prob (fun y => ∀ g ∈ J, InKernel D k g y) =
      ((Fintype.card F : ℝ)⁻¹) ^ Numerator.spanDegree M B b J := by
  classical
  obtain ⟨z, hz, hzg⟩ := hex
  let U := coeffSubspace (D + k) (polynomialBlock r M)
  have h1 : Nat.card {y // agrees U x y ∧ ∀ g ∈ J, InKernel D k g y} =
      Nat.card {y : CoeffSpace F (D + k) // event M r y ∧
        ∀ g ∈ J, event (M / B g) (r + b g) y} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.subRight z) ?_)
    intro y
    rw [Equiv.subRight_apply, agrees, kills_sub_right hz, sub_sub_sub_cancel_right,
      show kills U (y - z) ↔ event M r (y - z) from project_kills_iff hn (y - z)]
    refine and_congr_right fun h => forall_congr' fun g => forall_congr' fun hg => ?_
    have hz' := (inKernel_iff_kills _).mp (hzg g hg)
    rw [inKernel_iff_kills, kills_sub_right hz', ← inKernel_iff_kills,
      ← event_iff_inKernel (hd g hg).1 (hd g hg).2,
      ← event_sum (hw g hg), and_iff_right h]
  have h2 : Nat.card {y // agrees U x y} = Nat.card {y : CoeffSpace F (D+k) // event M r y} :=
    (agrees_card _ _).trans (Nat.card_congr (Equiv.subtypeEquivRight (project_kills_iff hn)))
  have hcount := Numerator.group_count hm hb hs hn
  rw [← h1, ← h2] at hcount
  have hpos := agrees_card_pos U x
  rw [project_prob_eq, inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
  exact_mod_cast hcount

theorem project_miss
    (hm : M ≠ 0) (hn : M.natDegree + r ≤ D + k) (hd : FamilyInDegree D J)
    (hb : ∀ g ∈ J, B g ≠ 0 ∧ B g ∣ M ∧ (B g).natDegree ≤ b g)
    (hs : ∀ g ∈ J, M.natDegree + r + (b g - (B g).natDegree) ≤ D + k)
    (hw : ∀ g ∈ J, polynomialBlock r M ⊔ polynomialBlock k g =
      polynomialBlock (r + b g) (M / B g))
    (hex : ∃ y, agrees (coeffSubspace (D + k) (polynomialBlock r M)) x y ∧
      ∀ g ∈ J, InKernel D k g y) :
    (∏ g ∈ J, (1 - (projectLaw (polynomialBlock r M) x).prob (InKernel D k g))) ≤
      (projectLaw (polynomialBlock r M) x).prob (fun y => ∀ g ∈ J, ¬ InKernel D k g y) := by
  classical
  obtain ⟨τ, fi, d, e, hde⟩ := Numerator.exponent_sum B b J
    (fun g hg => ⟨(hb g hg).1, (hb g hg).2.2⟩)
  have hq : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card.le
  refine Law.miss_of_maxima _ (r := (Fintype.card F : ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ hq) d e J (InKernel D k) ?_
  intro I hi
  rw [← hde I hi]
  obtain ⟨z, hz, hzg⟩ := hex
  exact project_probability (B := B) (b := b) hm hn (fun g hg => hd g (hi hg))
    (fun g hg => hb g (hi hg)) (fun g hg => hs g (hi hg)) (fun g hg => hw g (hi hg))
    ⟨z, hz, fun g hg => hzg g (hi hg)⟩

private theorem exp_upper {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1 / 2) : Real.exp (-(2 * t)) ≤ 1 - t := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * t))
    (by linarith : 0 ≤ 1 - t)
  nlinarith

theorem project_single
    (hm : M ≠ 0) (hn : M.natDegree + r ≤ D + k) (hd : FamilyInDegree D J)
    (hb : ∀ g ∈ J, B g ≠ 0 ∧ B g ∣ M ∧ (B g).natDegree ≤ b g)
    (hs : ∀ g ∈ J, M.natDegree + r + (b g - (B g).natDegree) ≤ D + k)
    (hw : ∀ g ∈ J, polynomialBlock r M ⊔ polynomialBlock k g =
      polynomialBlock (r + b g) (M / B g))
    (hex : ∃ y, agrees (coeffSubspace (D + k) (polynomialBlock r M)) x y ∧
      ∀ g ∈ J, InKernel D k g y) {g : F[X]} (hg : g ∈ J) :
    (projectLaw (polynomialBlock r M) x).prob (InKernel D k g) =
      ((Fintype.card F : ℝ)⁻¹) ^ b g := by
  classical
  obtain ⟨z, hz, hzg⟩ := hex
  have hi := Finset.singleton_subset_iff.mpr hg
  have hP := project_probability (B := B) (b := b) hm hn
    (J := {g}) (fun u hu => hd u (hi hu)) (fun u hu => hb u (hi hu))
    (fun u hu => hs u (hi hu)) (fun u hu => hw u (hi hu))
    ⟨z, hz, fun u hu => hzg u (hi hu)⟩
  have hl : ({g} : Finset F[X]).lcm B ∣ B g :=
    Finset.lcm_dvd (by simp)
  have hl' : B g ∣ ({g} : Finset F[X]).lcm B :=
    Finset.dvd_lcm (Finset.mem_singleton_self _)
  have h0 := (hb g hg).1
  have hdeg := le_antisymm (natDegree_le_of_dvd hl h0)
    (natDegree_le_of_dvd hl' (ne_zero_of_dvd_ne_zero h0 hl))
  rw [Numerator.spanDegree, hdeg, Finset.sup_singleton,
    Nat.add_sub_of_le (hb g hg).2.2] at hP
  simpa using hP

theorem project_miss_bound
    (hm : M ≠ 0) (hn : M.natDegree + r ≤ D + k) (hd : FamilyInDegree D J)
    (hb : ∀ g ∈ J, B g ≠ 0 ∧ B g ∣ M ∧ (B g).natDegree ≤ b g)
    (hs : ∀ g ∈ J, M.natDegree + r + (b g - (B g).natDegree) ≤ D + k)
    (hw : ∀ g ∈ J, polynomialBlock r M ⊔ polynomialBlock k g =
      polynomialBlock (r + b g) (M / B g))
    (hex : ∃ y, agrees (coeffSubspace (D + k) (polynomialBlock r M)) x y ∧
      ∀ g ∈ J, InKernel D k g y)
    (hpos : ∀ g ∈ J, 0 < b g)
    (hsum : (∑ g ∈ J, ((Fintype.card F : ℝ)⁻¹) ^ b g) ≤ 2) :
    1 / 100 ≤ (projectLaw (polynomialBlock r M) x).prob
      (fun y => ∀ g ∈ J, ¬ InKernel D k g y) := by
  have hq : (2 : ℝ) ≤ Fintype.card F :=
    by exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  let t (g : F[X]) := ((Fintype.card F : ℝ)⁻¹) ^ b g
  have ht (g) (hg : g ∈ J) : t g ≤ 1 / 2 := by
    unfold t
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (hq.trans (le_self_pow₀ (by linarith) (hpos g hg).ne'))
  calc
    (1 : ℝ) / 100 ≤ Real.exp (-4) := by
      have h4 : Real.exp 4 ≤ 100 := by
        rw [show (4 : ℝ) = ↑(4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _).trans
          (by norm_num)
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) h4
    _ ≤ ∏ g ∈ J, Real.exp (-(2 * t g)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, Real.exp_le_exp]
      change (∑ g ∈ J, t g) ≤ 2 at hsum
      linarith
    _ ≤ ∏ g ∈ J, (1 - (projectLaw (polynomialBlock r M) x).prob (InKernel D k g)) := by
      refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) ?_
      intro g hg
      rw [project_single hm hn hd hb hs hw hex hg]
      exact exp_upper (by unfold t; positivity) (ht g hg)
    _ ≤ _ := project_miss hm hn hd hb hs hw hex

end
end FunctionFieldLRC.Quadratic.LinearRange
