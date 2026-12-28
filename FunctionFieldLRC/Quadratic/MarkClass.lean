import FunctionFieldLRC.Quadratic.MarkLabel
import FunctionFieldLRC.Quadratic.MarkLabelCost

/-! # Parameters on a row with fixed denominator -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Removal Transition
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J N e h r t : ℕ}
    {S C G Y : Finset F[X]} {ν : F[X] → ℝ} {b : ℝ} {f x y z a : F[X]}

structure LabelRow (D k J : ℕ) (S C : Finset F[X]) (ν : F[X] → ℝ) (b : ℝ)
    (f x a : F[X]) (Y : Finset F[X]) : Prop where
  center_mem : f ∈ S
  start : x ∈ S
  near_start : TypicalNeighbor D k S C ν b f x
  sub : Y ⊆ S
  typical : ∀ y ∈ Y, TypicalNeighbor D k S C ν b f y
  low : ∀ y ∈ Y, lowPair k J f x y
  fixed : ∀ y ∈ Y, pairLabel k f x y = a

namespace LabelRow

variable (row : LabelRow D k J S C ν b f x a Y)
include row

theorem restrict {Z : Finset F[X]} (hz : Z ⊆ Y) : LabelRow D k J S C ν b f x a Z :=
  ⟨row.center_mem,row.start,row.near_start,hz.trans row.sub,
    fun y hy => row.typical y (hz hy),fun y hy => row.low y (hz hy),
    fun y hy => row.fixed y (hz hy)⟩

theorem far : 3 * k < pairHeight f x := lt_of_not_ge row.near_start.short.1.2

theorem degree (hd : FamilyInDegree D S) (hy : y ∈ Y) :
    (edge k x f y).j = a.natDegree := by
  rw [← row.fixed y hy]
  exact ((row.low y hy).label hd row.center_mem row.near_start).2.1.symm

theorem opp (hd : FamilyInDegree D S) (hy : y ∈ Y) :
    LabelAllowed (center f y) (pairLabel k f y x) ∧
    (pairLabel k f y x).natDegree = a.natDegree := by
  have h := row.low y hy
  have h' := h.flip hd row.start row.center_mem (row.sub hy) row.far
  obtain ⟨hm,he,hp,hc,hr⟩ := h'.label hd row.center_mem (row.typical y hy)
  refine ⟨⟨hm,hp,hc,hr⟩,he.trans ?_⟩
  rw [← mark_edge_symm hd row.start row.center_mem (row.sub hy) h.2.1 (by
    rw [pairHeight_comm (hd x row.start).1 (hd f row.center_mem).1]
    have := row.far
    omega)]
  exact row.degree hd hy

theorem output (hd : FamilyInDegree D S) (hy : y ∈ Y) :
    let A := pairLabel k f y x
    let L := labelNumerator k f x y
    let c := labelFactor k f x y
    c ≠ 0 ∧ c.natDegree = 0 ∧ L.natDegree ≤ a.natDegree ∧ IsCoprime A L ∧
      x * A + f * L = y * c * a := by
  rw [← row.fixed y hy]
  exact (row.low y hy).output hd row.start row.center_mem (row.sub hy) row.far

theorem same (hd : FamilyInDegree D S) (hs : Separated S)
    (hy : y ∈ Y) (hz : z ∈ Y)
    (ha : pairLabel k f y x = pairLabel k f z x)
    (hl : labelNumerator k f x y = labelNumerator k f x z) : y = z := by
  obtain ⟨hc,hdc,_,_,he⟩ := row.output hd hy
  obtain ⟨hc',hdc',_,_,he'⟩ := row.output hd hz
  have ha0 : a ≠ 0 := by
    rw [← row.fixed y hy]
    exact (edge_valid_of_related (row.low y hy).2.1).C_ne
  rw [ha,hl] at he
  exact separated_scalar hs hd (row.sub hy) (row.sub hz) hc hc' hdc hdc'
    (mul_right_cancel₀ ha0 (he.symm.trans he'))

theorem cross (hd : FamilyInDegree D S) (hs : Separated S)
    (hy : y ∈ Y) (hz : z ∈ Y) (hne : y ≠ z) :
    pairLabel k f y x * labelNumerator k f x z -
    pairLabel k f z x * labelNumerator k f x y ≠ 0 := by
  intro he
  have hh := sub_eq_zero.mp he
  obtain ⟨_,_,_,hc,_⟩ := row.output hd hy
  obtain ⟨_,_,_,hc',_⟩ := row.output hd hz
  have h₁ : pairLabel k f y x ∣ pairLabel k f z x :=
    hc.dvd_of_dvd_mul_right (by rw [← hh]; exact dvd_mul_right ..)
  have h₂ : pairLabel k f z x ∣ pairLabel k f y x :=
    hc'.dvd_of_dvd_mul_right (by rw [hh]; exact dvd_mul_right ..)
  have hmy := (row.opp hd hy).1.1
  have ha := eq_of_monic_of_associated hmy (row.opp hd hz).1.1 (associated_of_dvd_dvd h₁ h₂)
  rw [← ha] at hh
  exact hne (row.same hd hs hy hz ha (mul_left_cancel₀ hmy.ne_zero hh.symm))

theorem divisor (hd : FamilyInDegree D S) {p : F[X]} (hy : y ∈ Y) (hp : p ∣ y) :
    p ∣ x * pairLabel k f y x + f * labelNumerator k f x y := by
  rw [(row.output hd hy).2.2.2.2]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp _) _

theorem congruence (hd : FamilyInDegree D S) {p : F[X]} (hi : Irreducible p)
    (hp : ¬ p ∣ f) (hy : y ∈ Y) (hz : z ∈ Y) (hpy : p ∣ y) (hpz : p ∣ z)
    (ha : pairLabel k f y x = pairLabel k f z x) :
    p ∣ labelNumerator k f x y - labelNumerator k f x z := by
  have ht := dvd_sub (row.divisor hd hy hpy) (row.divisor hd hz hpz)
  rw [ha,add_sub_add_left_eq_sub,← mul_sub] at ht
  exact (hi.coprime_iff_not_dvd.mpr hp).dvd_of_dvd_mul_left ht

end LabelRow

end
end FunctionFieldLRC.Quadratic.LinearRange
