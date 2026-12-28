import FunctionFieldLRC.Quadratic.MarkRow
import FunctionFieldLRC.Quadratic.MarkSlope

/-! # Exact denominator budget for simultaneous marks -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Slope MarkRow
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J : ℕ} {S U : Finset F[X]}
    {x g : F[X]} {t : ℝ} {H : F[X] → CoeffSpace F (D + k) → Prop}
    {L : F[X] → F[X] → Prop}

def markWeight (q D k J : ℕ) : ℝ :=
  (J : ℝ) * (q : ℝ) ^ (2 * k) / (q : ℝ) ^ (D + k)

theorem markWeight_pos {q : ℕ} (hq : 0 < q) (hj : 0 < J) :
    0 < markWeight q D k J := by unfold markWeight; positivity

open Classical in
theorem mark_triple {v a c b : F[X]} {j : ℕ}
    (hd : FamilyInDegree D S) (hx : x ∈ S) (hg : g ∈ S) (hv : v ∈ S)
    (hfar : 2 * k ≤ pairHeight x g)
    (hv' : InGroup x g a b (max a.natDegree b.natDegree) j c v)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b) (hc : c ≠ 0) (hjk : j < k) :
    markWeight (Fintype.card F) D k J *
      mass (fun _ => 1) (fun w => (InKernel D k x w ∧ InKernel D k g w) ∧ InKernel D k v w) *
      (Fintype.card F : ℝ) ^ j = J := by
  classical
  obtain ⟨hx0,hxD⟩ := hd x hx
  obtain ⟨hg0,hgD⟩ := hd g hg
  obtain ⟨hv0,hvD⟩ := hd v hv
  have h := hv'.triple_count hx0 hxD hg0 hgD hv0 hvD hfar ha hb hab hc rfl hjk
  have hp := pairHits_mul_height hx0 hxD hg0 hgD k
  rw [min_eq_left (by omega), ← two_mul, ← h] at hp
  let q := Fintype.card F
  have hp' : (tripleHits D k x g v : ℝ) * (q : ℝ) ^ j * (q : ℝ) ^ (2 * k) =
      (q : ℝ) ^ (D + k) := by exact_mod_cast hp
  have he : mass (fun _ => 1) (fun w =>
      (InKernel D k x w ∧ InKernel D k g w) ∧ InKernel D k v w) = tripleHits D k x g v := by
    rw [mass, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, tripleHits,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [he, markWeight, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff (by positivity)]
  rw [show (Fintype.card F : ℝ) ^ (D + k) = _ from hp'.symm]
  ring

open Classical in
def markEntry (S : Finset F[X]) (J : ℕ) (t : ℝ)
    (H : F[X] → CoeffSpace F (D + k) → Prop) (L : F[X] → F[X] → Prop) :=
  MarkRow.P S (fun _ => 1) H L t (markWeight (Fintype.card F) D k J)

open Classical in
theorem mark_cell {j : ℕ} {c : F[X]}
    (hd : FamilyInDegree D S) (hx : x ∈ S) (hg : g ∈ S)
    (hjk : 0 < J) (hj : J ≤ Fintype.card F) (ht : 1 ≤ t)
    (hkern : ∀ u ∈ S, ∀ w, H u w →
      InKernel D k u w ∧ InKernel D k g w ∧ 2 * k ≤ pairHeight u g)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, ∀ w, H u w → H v w → pairHeight u v ≤ k → u = v)
    (hsub : U ⊆ S) (hpos : ∀ u ∈ U, 0 < markEntry S J t H L x u)
    (hvld : ∀ u ∈ U, (edge k x g u).Valid k x g u)
    (hs : ∀ u ∈ U, ∀ v ∈ U, (edge k x g u).A * (edge k x g v).B =
      (edge k x g u).B * (edge k x g v).A)
    (hπ : ∀ u ∈ U, (edge k x g u).j = j ∧ (edge k x g u).C = c) :
    (∑ u ∈ U, markEntry S J t H L x u) ≤
      (Fintype.card F : ℝ) / (Fintype.card F : ℝ) ^ j := by
  classical
  rcases U.eq_empty_or_nonempty with he|⟨v,hv⟩
  · rw [he, Finset.sum_empty]; positivity
  obtain ⟨a,b,ha,hb,hab,href⟩ := (hvld v hv).slope
  have hgroup (u) (hu : u ∈ U) : InGroup x g a b (max a.natDegree b.natDegree) j c u := by
    have hr := (hvld v hv).transfer_slope href (hs u hu v hv)
    obtain ⟨_,_,_,_,_,h⟩ := (hvld u hu).factor ha hb hab hr
    rw [(hπ u hu).1, (hπ u hu).2] at h
    exact h
  have hc : c ≠ 0 := (hπ v hv).2 ▸ (hvld v hv).C_ne
  have hjk' : j < k := (hπ v hv).1 ▸ (hvld v hv).lt
  obtain ⟨w,hw,_⟩ := MarkRow.positive (hpos v hv)
  have hfar := (hkern x hx w hw).2.2
  let E := fun w => (InKernel D k x w ∧ InKernel D k g w) ∧ InKernel D k v w
  have hone : ∀ w, ∀ u ∈ U, ∀ z ∈ U, H u w → H z w → u = z := by
    intro w u hu z hz h1 h2
    refine hsep u (hsub hu) z (hsub hz) w h1 h2 ?_
    exact ((hgroup u hu).height (hgroup z hz) hc (hd u (hsub hu)).1
      (hd z (hsub hz)).1).trans (by omega)
  have he : ∀ w, ∀ u ∈ U, H x w → H u w → E w := by
    intro w u hu h1 h2
    obtain ⟨h1,hg',_⟩ := hkern x hx w h1
    have hu' := hd u (hsub hu)
    have hv' := hd v (hsub hv)
    exact ⟨⟨h1,hg'⟩,(hgroup u hu).hit (hgroup v hv) hc rfl hjk'
      (hd x hx).1 (hd x hx).2 (hd g hg).1 (hd g hg).2 hu'.1 hu'.2 hv'.1 hv'.2
      h1 hg' (hkern u (hsub hu) w h2).1⟩
  have hW := markWeight_pos (D := D) (k := k) (Fintype.card_pos (α := F)) hjk
  refine (MarkRow.sparse (L := L) (μ := fun _ => 1) (fun _ => by norm_num)
    hW (zero_lt_one.trans_le ht) hsub hone he).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
    mark_triple hd hx hg (hsub hv) hfar (hgroup v hv) ha hb hab hc hjk']
  exact (show (J : ℝ) ≤ (Fintype.card F : ℝ) by exact_mod_cast hj).trans
    (le_mul_of_one_le_right (by positivity) ht)

end
end FunctionFieldLRC.Quadratic.LinearRange
