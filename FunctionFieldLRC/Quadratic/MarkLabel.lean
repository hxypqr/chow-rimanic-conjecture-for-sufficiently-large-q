import FunctionFieldLRC.Quadratic.MarkQuadratic

/-!
# Canonical labels of low pairs

At the first vertex the monic label is the denominator of the edge.
The monic label at the other vertex is associated to the numerator
coefficient. We change the corresponding output representative by a
nonzero constant, keeping both labels monic.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Removal Transition
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J N e h r t : ℕ}
    {S C G Y : Finset F[X]} {ν : F[X] → ℝ} {b : ℝ} {f x y z a : F[X]}

def pairLabel (k : ℕ) (f x y : F[X]) : F[X] := (edge k x f y).C

omit [Fintype F] in
theorem lowPair.flip [Finite F] (hd : FamilyInDegree D S)
    (hx : x ∈ S) (hf : f ∈ S) (hy : y ∈ S)
    (hfar : 3 * k < pairHeight f x) (h : lowPair k J f x y) :
    lowPair k J f y x := by
  have hs := mark_edge_symm hd hx hf hy h.2.1 (by
    rw [pairHeight_comm (hd x hx).1 (hd f hf).1]; omega)
  obtain ⟨hne,hr,hp,hj,⟨z,hz,hw⟩⟩ := h
  exact ⟨hne.symm,related_flip hr,by omega,by omega,⟨z,hw,hz⟩⟩

theorem lowPair.label (hd : FamilyInDegree D S) (hf : f ∈ S)
    (hn : TypicalNeighbor D k S C ν b f x) (h : lowPair k J f x y) :
    let B := pairLabel k f x y
    B.Monic ∧ B.natDegree = (edge k x f y).j ∧ 0 < B.natDegree ∧
      B ∣ center f x ∧ ∀ p : F[X], Irreducible p → p ∣ B → 3 ≤ p.natDegree := by
  classical
  obtain ⟨_,hr,hp,hj,⟨z,hz,hw⟩⟩ := h
  have h0 := (hd f hf).1
  obtain ⟨_,he,_,_,hc,_⟩ := mark_shape h0 hz.1 hz.2 hw.2 (edge_valid_of_related hr) hj
  refine ⟨(edge_valid_of_related hr).C_monic,he,hp.trans_eq he.symm,hc,?_⟩
  intro p hi hpd
  have hpm : normalize p ∈ primeSupport (center f x) :=
    (mem_primeSupport (center_ne h0 x)).mpr ⟨monic_normalize hi.ne_zero,
      (normalize_associated p).symm.irreducible hi,normalize_dvd_iff.mpr (hpd.trans hc)⟩
  exact (neighbor_high_prime hn (center_ne h0 x) hpm).trans
    (natDegree_le_of_dvd (normalize_associated p).dvd hi.ne_zero)

def labelFactor (k : ℕ) (f x y : F[X]) : F[X] :=
  pairLabel k f y x / (edge k x f y).A

def labelNumerator (k : ℕ) (f x y : F[X]) : F[X] :=
  (edge k x f y).B * labelFactor k f x y

omit [Fintype F] in
theorem lowPair.output [Finite F] (hd : FamilyInDegree D S)
    (hx : x ∈ S) (hf : f ∈ S) (hy : y ∈ S)
    (hfar : 3 * k < pairHeight f x) (h : lowPair k J f x y) :
    let A := pairLabel k f y x
    let B := pairLabel k f x y
    let L := labelNumerator k f x y
    let c := labelFactor k f x y
    c ≠ 0 ∧ c.natDegree = 0 ∧ L.natDegree ≤ B.natDegree ∧ IsCoprime A L ∧
      x * A + f * L = y * c * B := by
  let A := pairLabel k f y x
  let B := pairLabel k f x y
  let c := labelFactor k f x y
  let d := edge k x f y
  have h' := h.flip hd hx hf hy hfar
  have h₀ := (hd f hf).1
  have he := edge_valid_of_related h.2.1
  have he' := edge_valid_of_related h'.2.1
  obtain ⟨z,hz,hw⟩ := h.2.2.2.2
  obtain ⟨ha,hc,_,_,_,hab,_⟩ := mark_shape h₀ hz.1 hz.2 hw.2 he h.2.2.2.1
  have hc' := (mark_shape h₀ hz.1 hw.2 hz.2 he' h'.2.2.2.1).2.1
  let G := center (center f x) (center f y)
  have hG : G ≠ 0 := center_ne (center_ne h₀ x) _
  have hdv : d.A ∣ A := by
    have h1 := (mark_center_shape h₀ hz.1 hz.2 hw.2 he h.2.2.2.1).2.symm.dvd
    have h2 := (mark_center_shape h₀ hz.1 hw.2 hz.2 he' h'.2.2.2.1).1.dvd
    have hg : center (center f y) (center f x) ∣ G :=
      dvd_center.mpr ⟨center_right ..,center_left ..⟩
    exact (mul_dvd_mul_iff_right hG).mp ((h1.trans h2).trans (mul_dvd_mul_left A hg))
  have hd' : d.A * c = A := EuclideanDomain.mul_div_cancel' he.A_ne hdv
  have hcn : c ≠ 0 := (mul_ne_zero_iff.mp (hd'.symm ▸ (show A ≠ 0 from he'.C_ne) :
    d.A * c ≠ 0)).2
  have heq := mark_edge_symm hd hx hf hy h.2.1 (by
    rw [pairHeight_comm (hd x hx).1 h₀]; omega)
  have hcz : c.natDegree = 0 := by
    have hdeg := congrArg natDegree hd'
    rw [natDegree_mul he.A_ne hcn] at hdeg
    unfold A pairLabel at hdeg
    omega
  have hu : IsUnit c := by
    rw [eq_C_of_natDegree_eq_zero hcz] at hcn ⊢
    exact (isUnit_iff_ne_zero.mpr (fun h => hcn (by rw [h,C_0]))).map Polynomial.C
  change c ≠ 0 ∧ c.natDegree = 0 ∧ (d.B * c).natDegree ≤ d.C.natDegree ∧
    IsCoprime A (d.B * c) ∧ x * A + f * (d.B * c) = y * c * d.C
  refine ⟨hcn,hcz,?_,?_,?_⟩
  · rw [natDegree_mul he.B_ne hcn,hcz,add_zero]
    exact he.B_le.trans hc.ge
  · rw [← hd']
    exact (hab.of_isCoprime_of_dvd_left (associated_mul_unit_left d.A c hu).dvd
      ).of_isCoprime_of_dvd_right (associated_mul_unit_left d.B c hu).dvd
  · rw [← hd', ← mul_assoc, ← mul_assoc f, ← add_mul]
    change (x * (edge k x f y).A + f * (edge k x f y).B) * c = _
    rw [he.relation,mul_right_comm]

end
end FunctionFieldLRC.Quadratic.LinearRange
