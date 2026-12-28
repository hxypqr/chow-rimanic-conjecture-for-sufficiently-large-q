import FunctionFieldLRC.Quadratic.RoughRatio

/-!
# A monic supply of squarefree sieve weights away from one modulus

Each prime of degree at least two in the exceptional modulus costs at
most q⁻² of a monic layer. The same bound holds for all squares of
primes at any one degree at least two.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {G f p : F[X]} {r d : ℕ}

open Classical in
def cleanLayer (G : F[X]) (r : ℕ) : Finset F[X] :=
  (roughLayer F 2 r).filter fun f => ∀ p ∈ primeSupport f, ¬ p ∣ G ∧ ¬ p ^ 2 ∣ f

open Classical in
theorem monic_multiple_bound (hm : p.Monic) (h : d + 2 ≤ p.natDegree) :
    ((monicLayer F r).filter fun f => p ∣ f).card * Fintype.card F ^ d ≤
      Fintype.card F ^ (r - 2) := by
  classical
  by_cases hp : p.natDegree ≤ r
  · have hs : ((monicLayer F r).filter fun f => p ∣ f) ⊆
        (monicLayer F (r - p.natDegree)).image (p * ·) := by
      intro f hf
      obtain ⟨hf,c,rfl⟩ := Finset.mem_filter.mp hf
      obtain ⟨hmc,hd⟩ := (mem_monicLayer F).mp hf
      have hc := hm.of_mul_monic_left hmc
      rw [natDegree_mul hm.ne_zero hc.ne_zero] at hd
      exact Finset.mem_image.mpr ⟨c,(mem_monicLayer F).mpr ⟨hc,by omega⟩,rfl⟩
    refine (Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans Finset.card_image_le)).trans ?_
    rw [card_monicLayer, ← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · have he : ((monicLayer F r).filter fun f => p ∣ f) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro f hf
      obtain ⟨hf,hpf⟩ := Finset.mem_filter.mp hf
      obtain ⟨hf',hd⟩ := (mem_monicLayer F).mp hf
      exact hp ((natDegree_le_of_dvd hpf hf'.ne_zero).trans hd.le)
    simp [he]

open Classical in
theorem rough_clean_loss (hG : G ≠ 0) :
    (roughLayer F 2 r).card ≤ (cleanLayer G r).card +
      (G.natDegree + r + 1) * Fintype.card F ^ (r - 2) := by
  classical
  let T := (primeSupport G).filter fun p => 2 ≤ p.natDegree
  let A := T.biUnion fun p => (monicLayer F r).filter fun f => p ∣ f
  let B (d : ℕ) := (roughPrimes F d).biUnion fun p =>
    (monicLayer F r).filter fun f => p ^ 2 ∣ f
  let R := Finset.Icc 2 r
  let q := Fintype.card F
  have hA : A.card ≤ G.natDegree * q ^ (r - 2) := by
    refine Finset.card_biUnion_le.trans ?_
    have hs : T.card ≤ G.natDegree := (Finset.card_filter_le _ _).trans (primeSupport_le hG)
    refine le_trans ?_ (Nat.mul_le_mul_right _ hs)
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hp
    simpa using monic_multiple_bound (r := r) (d := 0)
      ((mem_primeSupport hG).mp hp).1 hd
  have hB (d) (hd : d ∈ R) : (B d).card ≤ q ^ (r - 2) := by
    have hd' := (Finset.mem_Icc.mp hd).1
    have hq : 0 < q ^ d := pow_pos Fintype.card_pos d
    apply Nat.le_of_mul_le_mul_right _ hq
    refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul, mul_comm (q ^ (r - 2))]
    have hc : (roughPrimes F d).card ≤ q ^ d := monic_card_le (fun p hp =>
      ⟨(mem_roughPrimes.mp hp).1,(mem_roughPrimes.mp hp).2.2⟩)
    refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hm,_,he⟩ := mem_roughPrimes.mp hp
    exact monic_multiple_bound (hm.pow 2) (by rw [natDegree_pow, he]; omega)
  have hR : (R.biUnion B).card ≤ (r + 1) * q ^ (r - 2) := by
    have h := Finset.sum_le_sum hB
    rw [Finset.sum_const, smul_eq_mul] at h
    refine Finset.card_biUnion_le.trans (h.trans (Nat.mul_le_mul_right _ ?_))
    unfold R
    rw [Nat.card_Icc]
    omega
  have ht : roughLayer F 2 r ⊆ cleanLayer G r ∪ (A ∪ R.biUnion B) := by
    intro f hf
    obtain ⟨hm,hd,hr⟩ := mem_roughLayer.mp hf
    have hf' := (mem_monicLayer F).mpr ⟨hm,hd⟩
    rw [Finset.mem_union, or_iff_not_imp_left, cleanLayer, Finset.mem_filter]
    intro h
    have hb : ¬ ∀ p ∈ primeSupport f, ¬ p ∣ G ∧ ¬ p ^ 2 ∣ f := fun he => h ⟨hf,he⟩
    push Not at hb
    obtain ⟨p,hp,hb⟩ := hb
    obtain ⟨hm',hi,hpf⟩ := (mem_primeSupport hm.ne_zero).mp hp
    have hdeg := hr p hi hpf
    by_cases he : p ∣ G
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
        ⟨(mem_primeSupport hG).mpr ⟨hm',hi,he⟩,hdeg⟩,Finset.mem_filter.mpr ⟨hf',hpf⟩⟩)
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.natDegree,
      Finset.mem_Icc.mpr ⟨hdeg,(natDegree_le_of_dvd hpf hm.ne_zero).trans hd.le⟩,?_⟩)
    exact Finset.mem_biUnion.mpr ⟨p,mem_roughPrimes.mpr ⟨hm',hi,rfl⟩,
      Finset.mem_filter.mpr ⟨hf',hb he⟩⟩
  rw [add_assoc G.natDegree, add_mul]
  exact (Finset.card_le_card ht).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left ((Finset.card_union_le ..).trans (Nat.add_le_add hA hR)) _))

theorem cleanLayer_large (hG : G ≠ 0) (hd : G.natDegree ≤ 2 * Fintype.card F)
    (hr : 2 ≤ r) (hrq : r ≤ Fintype.card F) (hq : 64 ≤ Fintype.card F) :
    Fintype.card F ^ r ≤ 16 * (cleanLayer G r).card := by
  have hq' := (roughLayer_card_bounds F (by decide : 2 ≤ 2) (by omega) hr).1
  have h := rough_clean_loss (r := r) hG
  let q := Fintype.card F
  have he : 16 * ((G.natDegree + r + 1) * q ^ (r - 2)) ≤ q ^ r := by
    rw [← mul_assoc]
    calc
      _ ≤ q ^ 2 * q ^ (r - 2) := Nat.mul_le_mul_right _ <|
        le_trans (by omega : 16 * (G.natDegree + r + 1) ≤ 64 * q)
          (by rw [sq]; exact Nat.mul_le_mul_right _ hq)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hr]
  unfold q at he
  omega

omit [Fintype F] in
theorem support_reconstruct (hm : f.Monic) (hc : ∀ p ∈ primeSupport f, ¬ p ^ 2 ∣ f) :
    ∏ p ∈ primeSupport f, p = f := by
  classical
  let a := ∏ p ∈ primeSupport f, p
  have hp (p) (h : p ∈ primeSupport f) := (mem_primeSupport hm.ne_zero).mp h
  have ha : a.Monic := monic_prod_of_monic _ _ (fun p h => (hp p h).1)
  have hd : a ∣ f := by
    apply Finset.prod_dvd_of_coprime
    · intro p h q h' hne
      obtain ⟨hpm,hpi,_⟩ := hp p h
      obtain ⟨hqm,hqi,_⟩ := hp q h'
      exact hpi.coprime_iff_not_dvd.mpr fun h =>
        hne (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi h))
    exact fun p h => (hp p h).2.2
  obtain ⟨c,he⟩ := hd
  have hmc := ha.of_mul_monic_left (show (a * c).Monic by rw [← he]; exact hm)
  have hu : IsUnit c := by
    by_contra hn
    obtain ⟨p,hi,hpc⟩ := WfDvdMonoid.exists_irreducible_factor hn hmc.ne_zero
    have hmp : normalize p ∈ primeSupport f :=
      (mem_primeSupport hm.ne_zero).mpr
        ⟨monic_normalize hi.ne_zero, (normalize_associated p).symm.irreducible hi, by
          rw [normalize_dvd_iff, he]
          exact dvd_mul_of_dvd_right hpc _⟩
    apply hc _ hmp
    rw [he, sq]
    exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun p => p) hmp)
      (normalize_dvd_iff.mpr hpc)
  change a = f
  exact eq_of_monic_of_associated ha hm (he.symm ▸ (associated_mul_unit_left a c hu).symm)

end
end FunctionFieldLRC.Quadratic.LinearRange
