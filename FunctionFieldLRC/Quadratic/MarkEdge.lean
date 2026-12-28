import FunctionFieldLRC.Quadratic.MarkCount

/-! # Reversing a marked edge leaves its degree unchanged -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Removal
noncomputable section

variable {F : Type*} [Field F] {k J : ℕ} {x y f z a b p r s : F[X]} {e : Edge F}

variable {D : ℕ} {S : Finset F[X]}

theorem related_flip (h : related k x f y) : related k y f x := by
  obtain ⟨a,b,c,ha,hb,hc,⟨r,s,t,hp⟩,he,hj⟩ := h
  refine ⟨c,-b,a,hc,neg_ne_zero.mpr hb,ha,⟨t,-s,r,?_⟩,?_,?_⟩
  · linear_combination hp
  · linear_combination -he
  · rw [natDegree_neg]; omega

variable [Fintype F]

omit [Fintype F] in
theorem mark_edge_symm [Finite F] (hd : FamilyInDegree D S) (hx : x ∈ S) (hf : f ∈ S) (hy : y ∈ S)
    (h : related k x f y) (hfar : 2 * k ≤ pairHeight x f) :
    (edge k x f y).j = (edge k y f x).j := by
  letI := Fintype.ofFinite F
  obtain ⟨hx0,hxD⟩ := hd x hx
  obtain ⟨hf0,hfD⟩ := hd f hf
  obtain ⟨hy0,hyD⟩ := hd y hy
  have he := edge_valid_of_related h
  have ht := edge_valid_of_related (related_flip h)
  let a := edge k y f x
  have hp : PrimitiveRelation a.C (-a.B) a.A := by
    obtain ⟨r,s,t,h⟩ := ht.primitive
    refine ⟨t,-s,r,?_⟩
    unfold a
    linear_combination h
  have hr : x * a.C + f * -a.B = y * a.A := by
    unfold a
    linear_combination -ht.relation
  have hj : max a.C.natDegree (max (-a.B).natDegree a.A.natDegree) = a.j := by
    rw [natDegree_neg]
    unfold a
    have := ht.degree_eq
    omega
  have h1 := tripleHits_mul_of_primitive hx0 hxD hf0 hfD hy0 hyD hfar
    he.A_ne he.B_ne he.C_ne he.primitive he.relation he.degree_eq he.lt
  have h2 := tripleHits_mul_of_primitive hx0 hxD hf0 hfD hy0 hyD hfar
    ht.C_ne (neg_ne_zero.mpr ht.B_ne) ht.A_ne hp hr hj ht.lt
  have hh : 0 < tripleHits D k x f y * Fintype.card F ^ (edge k x f y).j := by
    rw [h1,pairHits_rank]
    exact pow_pos Fintype.card_pos _
  have hh' := Nat.pos_of_mul_pos_right hh
  exact (pow_right_strictMono₀ (show 1 < Fintype.card F from Fintype.one_lt_card)).injective
    (Nat.eq_of_mul_eq_mul_left hh' (h1.trans h2.symm))

omit [Fintype F] in
theorem separated_scalar (hs : Separated S) (hd : FamilyInDegree D S)
    (hx : x ∈ S) (hy : y ∈ S) (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : a.natDegree = 0) (h₂ : b.natDegree = 0) (h : x * a = y * b) :
    x = y := by
  by_contra hne
  have hs' := hs _ hx _ hy hne
  have he := short_relation_zero (k := 1) (hd x hx).1 (hd y hy).1 hs'
    ((mark_short ha).mpr (by omega)) ((mark_short hb).mpr (by omega)) h
  exact ha he.1

theorem mark_zero_slope (hne : x ≠ f) (hy : y ∈ S)
    (he : e.Valid k x f y) (hj : e.j = 0) :
    ∃ a ∈ slopes S x f, ∃ c : F, c ≠ 0 ∧ x - a • f = c • y := by
  have h := he.degree_eq
  have ha := eq_C_of_natDegree_eq_zero (show e.A.natDegree = 0 by omega)
  have hb := eq_C_of_natDegree_eq_zero (show e.B.natDegree = 0 by omega)
  have hc := eq_C_of_natDegree_eq_zero (show e.C.natDegree = 0 by omega)
  let u := e.A.coeff 0
  let v := e.B.coeff 0
  let w := e.C.coeff 0
  have hu : u ≠ 0 := fun h => he.A_ne (ha.trans ((congrArg C h).trans C_0))
  have hv : v ≠ 0 := fun h => he.B_ne (hb.trans ((congrArg C h).trans C_0))
  have hw : w ≠ 0 := fun h => he.C_ne (hc.trans ((congrArg C h).trans C_0))
  have hr : u • x + v • f = w • y := by
    rw [smul_eq_C_mul,smul_eq_C_mul,smul_eq_C_mul,mul_comm _ x,mul_comm _ f,mul_comm _ y]
    exact (by rw [← ha,← hb,← hc]; exact he.relation)
  have hh : x - (-(u⁻¹ * v)) • f = (u⁻¹ * w) • y := by
    rw [neg_smul,sub_neg_eq_add,← smul_smul,← smul_smul,← hr,smul_add,
      inv_smul_smul₀ hu]
  have hc' := mul_ne_zero (inv_ne_zero hu) hw
  exact ⟨_,mem_slopes.mpr ⟨hne,neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hu) hv),
    y,hy,_,hc',hh⟩,_,hc',hh⟩

theorem mark_zero_count {Y : Finset F[X]} (hs : Separated S)
    (hd : FamilyInDegree D S) (hne : x ≠ f) (hY : Y ⊆ S)
    (h : ∀ y ∈ Y, related k x f y ∧ (edge k x f y).j = 0) :
    Y.card ≤ (slopes S x f).card := by
  classical
  have hex (y) (hy : y ∈ Y) := mark_zero_slope hne (hY hy)
    (edge_valid_of_related (h y hy).1) (h y hy).2
  choose! a ha c hc he using hex
  apply Finset.card_le_card_of_injOn a (fun y hy => ha y hy)
  intro y hy w hw haw
  have he' := he y hy
  rw [haw,he w hw,smul_eq_C_mul,smul_eq_C_mul,mul_comm _ y,mul_comm _ w] at he'
  exact separated_scalar hs hd (hY hy) (hY hw) (C_ne_zero.mpr (hc y hy)) (C_ne_zero.mpr (hc w hw))
    (natDegree_C _) (natDegree_C _) he'.symm

end
end FunctionFieldLRC.Quadratic.LinearRange
