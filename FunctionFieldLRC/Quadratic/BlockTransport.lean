import FunctionFieldLRC.Quadratic.ShiftSpan
import FunctionFieldLRC.Quadratic.BlockIntersection

/-!
# Transfer between direct block windows

Decode a polynomial in the first large window by a linear left inverse
and use the same coordinates in the second one. The resulting map
commutes with short polynomial multipliers on the small window. It
preserves every short shift relation and the rank of every subfamily.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Module BlockIntersection

variable {F ι : Type*} [Field F] [Fintype ι] {f b A : ι → F[X]} {w : ι → ℕ}
  {s L k : ℕ} {S J : Finset F[X]} {g z : F[X]}

private theorem short_lt {p : F[X]} {n : ℕ} (hp : p ≠ 0) :
    p ∈ degreeLT F n ↔ p.natDegree < n := by
  rw [mem_degreeLT, degree_eq_natDegree hp]
  exact WithBot.coe_lt_coe

private theorem block_product {n : ℕ} {p : F[X]} (hp : p ∈ degreeLT F (n + (s + 1)))
    (hz : z ∈ degreeLT F L) : p * z ∈ degreeLT F (n + (s + L)) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hz0 : z = 0
  · simp [hz0]
  rw [short_lt hp0] at hp
  rw [short_lt hz0] at hz
  rw [short_lt (mul_ne_zero hp0 hz0), natDegree_mul hp0 hz0]
  omega

private theorem short_one (F : Type*) [Field F] (hL : 1 ≤ L) :
    (1 : F[X]) ∈ degreeLT F L := by
  rw [short_lt one_ne_zero, natDegree_one]
  exact hL

private theorem block_mul_coordinates (f A : ι → F[X]) (z : F[X]) :
    ∑ i, f i * (A i * z) = (∑ i, f i * A i) * z := by
  simp only [Finset.sum_mul, mul_assoc]

/-- A change of generators is linear on the full window. It commutes
with short products on its inner window, including the product by 1. -/
theorem transport_space (hf : Function.Injective (blocks f w (s + L)))
    (hb : Function.Injective (blocks b w (s + L))) (hL : 1 ≤ L) :
    ∃ Φ : F[X] →ₗ[F] F[X], Set.InjOn Φ (space f w (s + L) : Set F[X]) ∧
      ∀ g ∈ space f w (s + 1), Φ g ∈ space b w (s + 1) ∧
        ∀ z ∈ degreeLT F L, g * z ∈ space f w (s + L) ∧ Φ (g * z) = Φ g * z := by
  let Φ := (blocks b w (s + L)).comp (blocks f w (s + L)).leftInverse
  have hΦ (V) : Φ (blocks f w (s + L) V) = blocks b w (s + L) V := by
    unfold Φ
    rw [LinearMap.comp_apply,
      LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hf)]
  refine ⟨Φ, ?_, ?_⟩
  · rintro _ ⟨V, rfl⟩ _ ⟨W, rfl⟩ he
    rw [hΦ, hΦ] at he
    rw [hb he]
  · intro g hg
    obtain ⟨A, hA, he⟩ := mem_space.mp hg
    have hm (z) (hz : z ∈ degreeLT F L) :
        g * z ∈ space f w (s + L) ∧ Φ (g * z) = (∑ i, b i * A i) * z := by
      let V : (i : ι) → degreeLT F (w i + (s + L)) :=
        fun i => ⟨A i * z, block_product (hA i) hz⟩
      have hv : blocks f w (s + L) V = g * z :=
        (block_mul_coordinates f A z).trans (congrArg (· * z) he)
      exact ⟨⟨V, hv⟩, by rw [← hv, hΦ]; exact block_mul_coordinates b A z⟩
    have heq := (hm 1 (short_one F hL)).2
    rw [mul_one, mul_one] at heq
    refine ⟨mem_space.mpr ⟨A, hA, heq.symm⟩, fun z hz => ?_⟩
    rw [heq]
    exact hm z hz

open Classical in
theorem transported_rank {W : Submodule F F[X]} {Φ : F[X] →ₗ[F] F[X]}
    (hi : Set.InjOn Φ (W : Set F[X]))
    (ht : ∀ g ∈ J, ∀ z ∈ degreeLT F L, g * z ∈ W ∧ Φ (g * z) = Φ g * z)
    (hk : k ≤ L) :
    (shifts k J).map Φ = shifts k (J.image Φ) ∧
    finrank F (shifts k J) = finrank F (shifts k (J.image Φ)) := by
  classical
  have hshift (g) (hg : g ∈ J) (j : Fin k) :
      X ^ j.val * g ∈ W ∧ Φ (X ^ j.val * g) = X ^ j.val * Φ g := by
    rw [mul_comm, mul_comm _ (Φ g)]
    apply ht g hg
    rw [short_lt (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    exact j.isLt.trans_le hk
  have hw : shifts k J ≤ W := shifts_le (fun g hg j => (hshift g hg j).1)
  have hm : (shifts k J).map Φ = shifts k (J.image Φ) := by
    refine le_antisymm ?_ (shifts_image_le Φ (fun g hg j => (hshift g hg j).2))
    apply Submodule.map_le_iff_le_comap.mpr
    apply shifts_le
    intro g hg j
    rw [Submodule.mem_comap, (hshift g hg j).2]
    exact shift_mem (Finset.mem_image_of_mem _ hg) j
  have hr : Function.Injective (Φ.domRestrict (shifts k J)) :=
    fun x y he => Subtype.ext (hi (hw x.property) (hw y.property) he)
  exact ⟨hm, by rw [← LinearMap.finrank_range_of_inj hr, LinearMap.range_domRestrict, hm]⟩

open Classical in
/-- One change of coordinates controls all subsets and all shift lengths
up to and including L. -/
theorem block_transport (hf : Function.Injective (blocks f w (s + L)))
    (hb : Function.Injective (blocks b w (s + L)))
    (hS : ∀ g ∈ S, g ∈ space f w (s + 1)) (hL : 1 ≤ L) :
    ∃ Φ : F[X] →ₗ[F] F[X], Set.InjOn Φ (S : Set F[X]) ∧
      (∀ g ∈ S, Φ g ∈ space b w (s + 1) ∧ (Φ g = 0 ↔ g = 0)) ∧
      (∀ J ⊆ S, ∀ k ≤ L, finrank F (shifts k J) = finrank F (shifts k (J.image Φ))) ∧
      Set.InjOn Φ (space f w (s + L) : Set F[X]) ∧
      ∀ g ∈ S, ∀ z ∈ degreeLT F L, g * z ∈ space f w (s + L) ∧ Φ (g * z) = Φ g * z := by
  classical
  obtain ⟨Φ, hi, ht⟩ := transport_space hf hb hL
  have hmem : (S : Set F[X]) ⊆ space f w (s + L) := by
    intro g hg
    have h := ((ht g (hS _ hg)).2 1 (short_one F hL)).1
    rwa [mul_one] at h
  refine ⟨Φ, hi.mono hmem, ?_, ?_, hi, fun g hg => (ht g (hS g hg)).2⟩
  · intro g hg
    refine ⟨(ht g (hS g hg)).1, fun he => ?_, fun he => by rw [he, map_zero]⟩
    exact hi (hmem hg) (Submodule.zero_mem _) (he.trans (map_zero Φ).symm)
  · intro J hJ k hk
    exact (transported_rank hi (J := J) (fun g hg => (ht g (hS g (hJ hg))).2) hk).2

/-- A relation in the transported family can be pulled back with exactly
the same coefficients. Repetitions in the indexed tuple are allowed. -/
theorem transport_relation_iff {κ : Type*} {W : Submodule F F[X]} {Φ : F[X] →ₗ[F] F[X]}
    (hi : Set.InjOn Φ (W : Set F[X]))
    (ht : ∀ g ∈ S, ∀ z ∈ degreeLT F L, g * z ∈ W ∧ Φ (g * z) = Φ g * z)
    {T : Finset κ} {p c : κ → F[X]} (hp : ∀ i ∈ T, p i ∈ S)
    (hc : ∀ i ∈ T, c i ∈ degreeLT F L) :
    (∑ i ∈ T, Φ (p i) * c i) = 0 ↔ (∑ i ∈ T, p i * c i) = 0 := by
  have he : Φ (∑ i ∈ T, p i * c i) = ∑ i ∈ T, Φ (p i) * c i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i h => (ht _ (hp i h) _ (hc i h)).2
  have hm : (∑ i ∈ T, p i * c i) ∈ W :=
    Submodule.sum_mem W fun i h => (ht _ (hp i h) _ (hc i h)).1
  rw [← he]
  exact ⟨fun h => hi hm (Submodule.zero_mem _) (h.trans (map_zero Φ).symm),
    fun h => by rw [h, map_zero]⟩

end FunctionFieldLRC.Quadratic.LinearRange

