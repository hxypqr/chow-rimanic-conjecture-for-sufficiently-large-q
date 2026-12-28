import FunctionFieldLRC.Quadratic.FrequencyLaw
import FunctionFieldLRC.Quadratic.FrequencyRestriction

/-!
# Transfer of the frequency test through a quadratic restriction

The event of hitting any element divisible by the quadratic depends only
on the restricted vector. For an outside polynomial the restriction is
bijective between the two kernels, so a subevent of the shorter kernel
costs only the two coordinates removed from the ambient space.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal

variable {F : Type*} [Field F] {D r : ℕ} {S : Finset F[X]} {R f : F[X]}

def frequencyTest (D r : ℕ) (S : Finset F[X]) (R : F[X]) (x : CoeffSpace F (D + r)) : Prop :=
  ∃ g ∈ homogeneousFibre D S R 0, event (g / R) (r + 2) x

variable [Fintype F]

theorem frequency_test_iff (hd : FamilyInDegree D S) (hR : R.natDegree = 2)
    (x : CoeffSpace F (D + (r + 2))) :
    hitSome D (r + 2) (homogeneousFibre D S R 0) x ↔
      frequencyTest D r S R (frequencyMap D r R x) := by
  refine exists_congr fun g => and_congr_right fun hg => ?_
  exact frequencyMap_fibre_iff hR (hd g (homogeneousFibre_subset hg)).1 hg x

private theorem frequency_power (F : Type*) [Field F] [Fintype F] (D r : ℕ) :
    (Fintype.card F : ℝ) ^ (D + (r + 2)) =
      (Fintype.card F : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (D + r) := by
  rw [← Nat.add_assoc, pow_add, mul_comm]

theorem frequency_test (r : ℕ) (hd : FamilyInDegree D S) (hR : R.natDegree = 2) :
    (coeffLaw F (D + r)).prob (frequencyTest D r S R) =
      (coeffLaw F (D + (r + 2))).prob (hitSome D (r + 2) (homogeneousFibre D S R 0)) := by
  have he := Nat.card_congr (Equiv.subtypeEquivRight (frequency_test_iff (r := r) hd hR))
  rw [coeffLaw_prob, coeffLaw_prob, he, frequencyMap_preimage hR,
    Nat.cast_mul, Nat.cast_pow, frequency_power, mul_div_mul_left _ _ (by positivity)]

open Classical in
theorem frequency_transfer (hd : FamilyInDegree D S) (hR : R.natDegree = 2)
    (hp : Irreducible R) (hf : f ∈ S \ homogeneousFibre D S R 0)
    (V : CoeffSpace F (D + r) → Prop) (hv : ∀ x, V x → event f r x) :
    ((Fintype.card F : ℝ)⁻¹) ^ 2 * (coeffLaw F (D + r)).prob
        (fun x => frequencyTest D r S R x ∧ V x) ≤
      (coeffLaw F (D + (r + 2))).prob
        (fun x => hitSome D (r + 2) (homogeneousFibre D S R 0) x ∧ InKernel D (r + 2) f x) := by
  classical
  obtain ⟨hfs, hfo⟩ := Finset.mem_sdiff.mp hf
  obtain ⟨hf0, hfd⟩ := hd f hfs
  have hcop : IsCoprime f R := (hp.coprime_iff_not_dvd.mpr fun h =>
    hfo (mem_homogeneousFibre.mpr ⟨hfs, h, hfd⟩)).symm
  have hcount := frequencyMap_count hR hf0 hfd hcop (fun z => frequencyTest D r S R z ∧ V z)
  have hle : Nat.card {z // frequencyTest D r S R z ∧ V z} ≤
      Nat.card {x // hitSome D (r + 2) (homogeneousFibre D S R 0) x ∧ InKernel D (r + 2) f x} := by
    have he := Nat.card_congr (Equiv.subtypeEquivRight
      (fun z => (and_iff_left_of_imp (fun h : frequencyTest D r S R z ∧ V z => hv z h.2)).symm))
    rw [he, ← hcount]
    refine Nat.card_le_card_of_injective (fun x =>
      ⟨x.val, (frequency_test_iff hd hR x.val).mpr x.property.1.1, x.property.2⟩) ?_
    intro u v h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  rw [coeffLaw_prob, coeffLaw_prob, frequency_power]
  field_simp
  exact_mod_cast hle

theorem hitSome_bound (k : ℕ) (hd : FamilyInDegree D S) :
    (coeffLaw F (D + k)).prob (hitSome D k S) ≤
      (S.card : ℝ) / (Fintype.card F : ℝ) ^ k := by
  rw [coeffLaw_prob, pow_add]
  field_simp
  rw [mul_comm]
  exact_mod_cast hitSome_upper k hd

end FunctionFieldLRC.Quadratic.LinearRange
