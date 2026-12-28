import FunctionFieldLRC.Quadratic.MarkTag
import FunctionFieldLRC.Quadratic.MarkSpace
import FunctionFieldLRC.Quadratic.RoughSpaceSieve

/-!
# The roughness saving on a pair of chart marks

The subspace of chart parameters giving both hits maps onto a space
of reduced numerators. All its fibres are uniform. A mark requires
the numerator to be rough, so the sieve applies directly to this
image. For unrelated triples, independence gives the exact ambient
triple count.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal Transition
noncomputable section

/-- Translate a preimage by a chosen lift of the difference in targets. -/
private theorem mark_uniform {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Finite W] [Finite V]
    (L : W →ₗ[F] V) (hs : Function.Surjective L) (R : V → Prop) :
    Nat.card {w // R (L w)} * Nat.card V ≤ Nat.card {v // R v} * Nat.card W := by
  classical
  choose lift hl using hs
  let ψ : {w // R (L w)} × V → {v // R v} × W := fun p =>
    (⟨L p.1.val, p.1.property⟩, p.1.val + lift (p.2 - L p.1.val))
  have he (p) : L (ψ p).2 = p.2 := by
    simp [ψ, hl]
  rw [← Nat.card_prod, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective ψ
  intro p q hp
  have h₂ := (he p).symm.trans ((congrArg (fun t => L t.2) hp).trans (he q))
  have h₁ : L p.1.val = L q.1.val := congrArg (fun t => t.1.val) hp
  have heq : p.1.val + lift (p.2 - L p.1.val) = q.1.val + lift (q.2 - L q.1.val) :=
    congrArg Prod.snd hp
  rw [h₂, h₁] at heq
  exact Prod.ext (Subtype.ext (add_right_cancel heq)) h₂

variable {F : Type*} [Field F] {f x y z : F[X]} {J k : ℕ}

theorem chartMark.kernel (h : chartMark k J f x z) (hD : 0 < f.natDegree) :
    InKernel f.natDegree k x (chartPoint f f.natDegree k z) := by
  rw [chartPoint_inKernel_iff rfl hD h.2.degree, mark_short h.2.nz]
  have ht := h.2.top
  omega

theorem chartMark.rough (h : chartMark k J f x z) (hf : f ≠ 0) :
    ∀ p : F[X], Irreducible p → p ∣ numerator f x z → J ≤ p.natDegree := by
  obtain ⟨u, hu, hr⟩ := h.2.rough
  rw [mod_eq_center_mul_numerator hf] at hu
  rw [mul_left_cancel₀ (center_ne hf _) hu]
  exact hr

private def chartDomain (k : ℕ) (f x y : F[X]) : Submodule F F[X] :=
  degreeLT F f.natDegree ⊓
    ((degreeLT F (pairHeight f x - k)).comap (numerator f x) ⊓
      (degreeLT F (pairHeight f y - k)).comap (numerator f y))

private theorem mem_chartDomain (hD : 0 < f.natDegree) (hx : x ≠ 0)
    (hxD : x.natDegree ≤ f.natDegree) (hy : y ≠ 0) (hyD : y.natDegree ≤ f.natDegree) :
    z ∈ chartDomain k f x y ↔ z ∈ degreeLT F f.natDegree ∧
      InKernel f.natDegree k x (chartPoint f f.natDegree k z) ∧
      InKernel f.natDegree k y (chartPoint f f.natDegree k z) := by
  rw [chartPoint_numerator_iff rfl hD hx hxD, chartPoint_numerator_iff rfl hD hy hyD]
  rfl

private instance chartDomain_finite [Finite F] : Finite (chartDomain k f x y) := by
  letI := Submodule.finiteDimensional_of_le
    (show chartDomain k f x y ≤ degreeLT F f.natDegree from inf_le_left)
  exact Module.finite_of_finite F

private theorem chartDomain_card [Finite F] (hD : 0 < f.natDegree) (hx : x ≠ 0)
    (hxD : x.natDegree ≤ f.natDegree) (hy : y ≠ 0) (hyD : y.natDegree ≤ f.natDegree) :
    Nat.card (chartDomain k f x y) ≤ tripleHits f.natDegree k x f y := by
  have hm (z : chartDomain k f x y) := (mem_chartDomain hD hx hxD hy hyD).mp z.property
  unfold tripleHits
  refine Nat.card_le_card_of_injective (fun z =>
    ⟨chartPoint f f.natDegree k z.val, ⟨(hm z).2.1, chartPoint_inKernel rfl hD _ _⟩, (hm z).2.2⟩)
    (fun z w he => Subtype.ext ?_)
  exact chartPoint_injOn rfl hD k (hm z).1 (hm w).1 (congrArg Subtype.val he)

variable [Fintype F]

private theorem chart_joint_bound (hq : 64 ≤ Fintype.card F) (hJ : 2 ≤ J)
    (hJk : J ≤ k) (hkq : k ≤ Fintype.card F)
    (hD : 0 < f.natDegree) (hx : x ≠ 0) (hxD : x.natDegree ≤ f.natDegree)
    (hy : y ≠ 0) (hyD : y.natDegree ≤ f.natDegree) (hh : 3 * k < pairHeight f x) :
    J * Nat.card {z : degreeLT F f.natDegree //
      chartMark k J f x z.val ∧ chartMark k J f y z.val} ≤
      512 * tripleHits f.natDegree k x f y := by
  have hf : f ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨ξ, r, hr, hmap⟩ := mark_space rfl hD hx hxD hy hyD (show k < pairHeight f x by omega)
  let V := roughSpace ξ (pairHeight f x - k - 1) r
  let W := chartDomain k f x y
  have hm (z : W) := (mem_chartDomain hD hx hxD hy hyD).mp z.property
  let L : W →ₗ[F] V := ((numerator f x).domRestrict W).codRestrict V fun z =>
    (hmap _).mpr ⟨z.val, (hm z).1, (hm z).2.1, (hm z).2.2, rfl⟩
  have hs : Function.Surjective L := by
    intro u
    obtain ⟨z, hz, hxz, hyz, he⟩ := (hmap _).mp u.property
    exact ⟨⟨z, (mem_chartDomain hD hx hxD hy hyD).mpr ⟨hz, hxz, hyz⟩⟩, Subtype.ext he⟩
  let R (u : V) := ∀ p : F[X], Irreducible p → p ∣ u.val → J ≤ p.natDegree
  have hcnt : Nat.card {z : degreeLT F f.natDegree //
      chartMark k J f x z.val ∧ chartMark k J f y z.val} ≤ Nat.card {z : W // R (L z)} := by
    refine Nat.card_le_card_of_injective (fun z =>
      ⟨⟨z.val.val, (mem_chartDomain hD hx hxD hy hyD).mpr
        ⟨z.val.property, z.property.1.kernel hD, z.property.2.kernel hD⟩⟩,
        z.property.1.rough hf⟩) ?_
    exact fun z w he => Subtype.ext (Subtype.ext (congrArg (fun t => t.val.val) he))
  have hR : Nat.card {u : V // R u} * J ≤ 512 * Nat.card V :=
    rough_space_card ξ hq hJ hJk hkq hr (by omega)
  refine (Nat.mul_le_mul_left J hcnt).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left 512 (chartDomain_card hD hx hxD hy hyD))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card V from Nat.card_pos)
  calc
    _ = J * (Nat.card {z : W // R (L z)} * Nat.card V) := by ring
    _ ≤ J * (Nat.card {u : V // R u} * Nat.card W) :=
      Nat.mul_le_mul_left J (mark_uniform L hs R)
    _ = Nat.card {u : V // R u} * J * Nat.card W := by ring
    _ ≤ 512 * Nat.card V * Nat.card W := Nat.mul_le_mul_right _ hR
    _ = 512 * Nat.card W * Nat.card V := by ring

/-- Both marks impose the three ambient hits and a roughness test on
the first numerator. The second roughness condition is not needed. -/
theorem mark_joint (hq : 64 ≤ Fintype.card F) (hJ : 2 ≤ J)
    (hJk : J ≤ k) (hkq : k ≤ Fintype.card F) (hh : 3 * k < pairHeight f x) :
    J * Nat.card {z : degreeLT F f.natDegree //
      chartMark k J f x z.val ∧ chartMark k J f y z.val} ≤
      512 * tripleHits f.natDegree k x f y := by
  let Z := {z : degreeLT F f.natDegree // chartMark k J f x z.val ∧ chartMark k J f y z.val}
  by_cases hem : IsEmpty Z
  · change J * Nat.card Z ≤ _
    rw [Nat.card_of_isEmpty, mul_zero]
    exact Nat.zero_le _
  · let z : Z := Classical.choice (not_isEmpty_iff.mp hem)
    obtain ⟨hx, hy⟩ := z.property
    have ht := hx.2.top
    exact chart_joint_bound hq hJ hJk hkq (by omega) hx.2.nonzero hx.2.degree
      hy.2.nonzero hy.2.degree hh

theorem mark_joint_unrelated (hq : 64 ≤ Fintype.card F) (hJ : 2 ≤ J)
    (hJk : J ≤ k) (hkq : k ≤ Fintype.card F) (hhx : 3 * k < pairHeight f x)
    (hhy : 3 * k < pairHeight f y) (hxy : 0 < pairHeight x y) (hn : ¬ related k x f y) :
    J * Fintype.card F ^ (3 * k) * Nat.card {z : degreeLT F f.natDegree //
      chartMark k J f x z.val ∧ chartMark k J f y z.val} ≤
      512 * Fintype.card F ^ (f.natDegree + k) := by
  let Z := {z : degreeLT F f.natDegree // chartMark k J f x z.val ∧ chartMark k J f y z.val}
  by_cases hem : IsEmpty Z
  · change _ * Nat.card Z ≤ _
    rw [Nat.card_of_isEmpty, mul_zero]
    exact Nat.zero_le _
  let z : Z := Classical.choice (not_isEmpty_iff.mp hem)
  obtain ⟨hx, hy⟩ := z.property
  have ht := hx.2.top
  have hf : f ≠ 0 := by rintro rfl; simp at ht
  have hx0 := hx.2.nonzero
  have hy0 := hy.2.nonzero
  have hxy' : k < pairHeight x y :=
    lt_of_not_ge fun h => hxy.ne' (mark_separated hf hx.2 hy.2 h)
  have hxf : k ≤ pairHeight x f := by rw [pairHeight_comm hx0 hf]; omega
  have hp := pairHits_mul_of_disjoint hx0 hx.2.degree hf le_rfl
    (shiftBlock_inf_eq_bot hx0 hx.2.degree hf le_rfl hxf)
  have htr := tripleHits_mul_of_disjoint hy0 hy.2.degree
    (not_not.mp fun h => hn (related_of_intersection hx0 hx.2.degree hf le_rfl
      hy0 hy.2.degree hxy' (by omega) h))
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ (mark_joint hq hJ hJk hkq hhx)).trans ?_
  rw [mul_assoc, show 3 * k = k + 2 * k by omega, pow_add, ← mul_assoc _ (_ ^ k), htr, hp]

end
end FunctionFieldLRC.Quadratic.LinearRange
