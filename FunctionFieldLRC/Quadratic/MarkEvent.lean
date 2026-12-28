import FunctionFieldLRC.Quadratic.MarkJoint
import FunctionFieldLRC.Quadratic.MarkEdge
import FunctionFieldLRC.Quadratic.MarkUnion

/-! # Realizing marks on the model sample space -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Removal MarkRow
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J : ℕ} {S G Y : Finset F[X]}
    {x y f : F[X]} {w : CoeffSpace F (D + k)}

def marked (D k J : ℕ) (f x : F[X]) (w : CoeffSpace F (D + k)) : Prop :=
  ∃ z : degreeLT F D, chartMark k J f x z.val ∧ w = chartPoint f D k z.val

def keepMark (k J : ℕ) (f x y : F[X]) : Prop :=
  related k x f y ∧ J ≤ (edge k x f y).j ∧ related k y f x ∧ J ≤ (edge k y f x).j

omit [Fintype F] in
theorem keepMark_symm (k J : ℕ) (f x y : F[X]) :
    keepMark k J f x y ↔ keepMark k J f y x := by unfold keepMark; tauto

omit [Fintype F] in
theorem marked_hits (hf : f.natDegree = D) (hD : 0 < D)
    (h : marked D k J f x w) : InKernel D k x w ∧ InKernel D k f w := by
  subst D
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨hz.kernel hD,chartPoint_inKernel rfl hD _ _⟩

omit [Fintype F] in
theorem marked_both (hf : f.natDegree = D) (hD : 0 < D)
    (hx : marked D k J f x w) (hy : marked D k J f y w) :
    ∃ z : degreeLT F D, chartMark k J f x z.val ∧ chartMark k J f y z.val ∧
      w = chartPoint f D k z.val := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨u,hu,h⟩ := hy
  have he : z = u := Subtype.ext (chartPoint_injOn hf hD k z.property u.property h)
  subst u
  exact ⟨z,hz,hu,rfl⟩

open Classical in
theorem marked_mass (hf : f.natDegree = D) (hD : 0 < D) (x : F[X]) :
    mass (fun _ => 1) (marked D k J f x) =
      Nat.card {z : degreeLT F D // chartMark k J f x z.val} := by
  classical
  let φ : {z : degreeLT F D // chartMark k J f x z.val} →
      {w // marked D k J f x w} :=
    fun z => ⟨chartPoint f D k z.val.val,z.val,z.property,rfl⟩
  have hb : Function.Bijective φ := by
    constructor
    · exact fun z u h => Subtype.ext (Subtype.ext (chartPoint_injOn hf hD k
        z.val.property u.val.property (congrArg Subtype.val h)))
    · rintro ⟨w,z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective φ hb),mass,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card,Fintype.card_subtype]

open Classical in
theorem marked_joint (hf : f.natDegree = D) (hD : 0 < D) (x y : F[X]) :
    mass (fun _ => 1) (fun w => marked D k J f x w ∧ marked D k J f y w) =
      (Nat.card (jointMarks f x y k J) : ℝ) := by
  classical
  subst D
  let φ : jointMarks f x y k J →
      {w // marked f.natDegree k J f x w ∧ marked f.natDegree k J f y w} :=
    fun z => ⟨chartPoint f f.natDegree k z.val.val,⟨z.val,z.property.1,rfl⟩,
      ⟨z.val,z.property.2,rfl⟩⟩
  have hb : Function.Bijective φ := by
    constructor
    · exact fun z u h => Subtype.ext (Subtype.ext (chartPoint_injOn rfl hD k
        z.val.property u.val.property (congrArg Subtype.val h)))
    · rintro ⟨w,hx,hy⟩
      obtain ⟨z,h1,h2,rfl⟩ := marked_both rfl hD hx hy
      exact ⟨⟨z,h1,h2⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective φ hb), mass, ← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card,Fintype.card_subtype]

def liveMark (D k J : ℕ) (T : F[X] → Finset F[X]) (f x : F[X])
    (w : CoeffSpace F (D + k)) : Prop :=
  x ∈ T f ∧ marked D k J f x w

end
end FunctionFieldLRC.Quadratic.LinearRange
