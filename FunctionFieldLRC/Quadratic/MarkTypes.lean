import FunctionFieldLRC.Quadratic.MarkAux

/-!
# Counting labels by cubic multiplicity and support

Cubic primes are chosen as a distinct support first, with their
multiplicities recorded by a symmetric power. Higher primes are counted
with repetition and padded by units up to the remaining degree budget.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial UniqueFactorizationMonoid
noncomputable section

variable {F : Type*} [Field F] {a H : F[X]} {e h r : ℕ}

open Classical in
/-- Number of cubic factors, counted with multiplicity. -/
def cubeCount (a : F[X]) : ℕ :=
  ((normalizedFactors a).filter (fun p => p.natDegree = 3)).card

variable [Fintype F]

open Classical in
def labelType (H : F[X]) (e h r : ℕ) : Finset F[X] :=
  (monicLayer F e).filter fun a => a ∣ H ∧ cubeCount a = h ∧ markOmega 3 a = r ∧
    ∀ p : F[X], Irreducible p → p ∣ a → 3 ≤ p.natDegree

theorem mem_labelType :
    a ∈ labelType H e h r ↔ a.Monic ∧ a.natDegree = e ∧ a ∣ H ∧ cubeCount a = h ∧
      markOmega 3 a = r ∧ ∀ p : F[X], Irreducible p → p ∣ a → 3 ≤ p.natDegree := by
  classical
  rw [labelType, Finset.mem_filter, mem_monicLayer, and_assoc]

open Classical in
private theorem label_decompose (hH : H ≠ 0) (ha : a ∈ labelType H e h r) :
    ∃ A B : Multiset F[X], A.prod * B.prod = a ∧ A.card = h ∧ A.toFinset.card = r ∧
      A.toFinset ⊆ (primeSupport H).filter (fun p => min p.natDegree 4 = 3) ∧
      (∀ p ∈ B, p ∈ (primeSupport H).filter (fun p => min p.natDegree 4 = 4)) ∧
      3 * h + 4 * B.card ≤ e ∧ (B.card = 0 → e = 3 * h) := by
  classical
  obtain ⟨hm, he, hd, hh, hr, hp⟩ := mem_labelType.mp ha
  let M := normalizedFactors a
  let A := M.filter fun p => p.natDegree = 3
  let B := M.filter fun p => ¬ p.natDegree = 3
  have hAB : A + B = M := Multiset.filter_add_not _ _
  have hprod : A.prod * B.prod = a := by
    rw [← Multiset.prod_add, hAB]
    exact (prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have hP (p) (h : p ∈ M) : p ∈ primeSupport H ∧ 3 ≤ p.natDegree := by
    obtain ⟨hm', hi, hd'⟩ := (mem_primeSupport hm.ne_zero).mp (Multiset.mem_toFinset.mpr h)
    exact ⟨(mem_primeSupport hH).mpr ⟨hm', hi, hd'.trans hd⟩, hp p hi hd'⟩
  have hA (p) (h : p ∈ A) : p.natDegree = 3 := (Multiset.mem_filter.mp h).2
  have hB (p) (h : p ∈ B) : 4 ≤ p.natDegree := by
    obtain ⟨hp, hd⟩ := Multiset.mem_filter.mp h
    have := (hP p hp).2
    omega
  have hR : A.toFinset.card = r := by
    have hT : A.toFinset = (primeSupport a).filter fun p => min p.natDegree 4 = 3 := by
      ext p
      simp only [A, M, primeSupport, Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_filter]
      exact and_congr_right fun _ => by omega
    rw [hT]
    exact hr
  have hsum : e = 3 * h + (B.map natDegree).sum := by
    have heq : A.map natDegree = A.map (fun _ => (3 : ℕ)) := Multiset.map_congr rfl hA
    have hz : 0 ∉ A + B := by rw [hAB]; exact zero_notMem_normalizedFactors _
    have hprod' : (A + B).prod = a := (Multiset.prod_add _ _).trans hprod
    have hcard : A.card = h := hh
    rw [← he, ← hprod', natDegree_multiset_prod _ hz, Multiset.map_add, Multiset.sum_add,
      heq, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, hcard, Nat.mul_comm h]
  refine ⟨A, B, hprod, hh, hR, ?_, ?_, ?_, ?_⟩
  · intro p h
    have ha := Multiset.mem_toFinset.mp h
    exact Finset.mem_filter.mpr ⟨(hP p (Multiset.mem_filter.mp ha).1).1, by rw [hA p ha]; rfl⟩
  · intro p h
    exact Finset.mem_filter.mpr ⟨(hP p (Multiset.mem_filter.mp h).1).1, min_eq_right (hB p h)⟩
  · have hb := Multiset.sum_map_le_sum_map (fun _ => 4) natDegree hB
    rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul] at hb
    omega
  · intro hb
    simpa only [Multiset.card_eq_zero.mp hb, Multiset.map_zero, Multiset.sum_zero,
      add_zero] using hsum

theorem labelType_spec (hH : H ≠ 0) (ha : a ∈ labelType H e h r) :
    r ≤ h ∧ 3 * h ≤ e ∧ (r = 0 ↔ h = 0) ∧
    (3 * h < e → 3 * h + 4 ≤ e ∧ 0 < markOmega 4 H) ∧ (0 < h → 0 < markOmega 3 H) := by
  classical
  obtain ⟨A, B, _, hc, hr, hA, hB, he, he'⟩ := label_decompose hH ha
  have hl := Multiset.toFinset_card_le A
  have ha' (hh : 0 < h) : 0 < A.toFinset.card := by
    obtain ⟨p, hp⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < A.card by omega)
    exact Finset.card_pos.mpr ⟨p, Multiset.mem_toFinset.mpr hp⟩
  refine ⟨by omega, by omega, ?_, ?_, fun hh => (ha' hh).trans_le (Finset.card_le_card hA)⟩
  · constructor
    · intro h0
      by_contra! hh
      have := ha' (Nat.pos_of_ne_zero hh)
      omega
    · omega
  · intro hlt
    have hp : 0 < B.card := by omega
    obtain ⟨p, hmem⟩ := Multiset.card_pos_iff_exists_mem.mp hp
    exact ⟨by omega, Finset.card_pos.mpr ⟨p, hB p hmem⟩⟩

section Products

variable {M : Type*} [CommMonoid M]

open Classical in
private def markProducts (S : Finset M) (n : ℕ) : Finset M :=
  Finset.univ.image (fun v : Sym S n => (v.val.map Subtype.val).prod)

private theorem mem_markProducts {S : Finset M} {n : ℕ} {A : Multiset M}
    (hA : ∀ x ∈ A, x ∈ S) (hc : A.card = n) : A.prod ∈ markProducts S n := by
  classical
  let g := fun x : {x // x ∈ A} => (⟨x.val, hA x.val x.property⟩ : S)
  let v : Sym S n := ⟨A.attach.map g, by rw [Multiset.card_map, Multiset.card_attach, hc]⟩
  have he : v.val.map Subtype.val = A := by
    change (A.attach.map g).map Subtype.val = A
    rw [Multiset.map_map]
    exact A.attach_map_val
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, congrArg Multiset.prod he⟩

private theorem markProducts_le (S : Finset M) (n : ℕ) :
    (markProducts S n).card ≤ (S.card + n - 1).choose n := by
  classical
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]

private theorem markProducts_pow (S : Finset M) (n : ℕ) :
    (markProducts S n).card ≤ S.card ^ n := by
  refine (markProducts_le S n).trans ?_
  rcases n with _ | n
  · simp
  · refine (Nat.choose_le_sub_pow _ _).trans ?_
    exact Nat.pow_le_pow_left (by omega) _

private theorem padded_markProducts {S : Finset M} {n : ℕ} {A : Multiset M}
    (hA : ∀ x ∈ A, x ∈ S) (hc : A.card ≤ n) [DecidableEq M] :
    A.prod ∈ markProducts (insert 1 S) n := by
  let B := A + Multiset.replicate (n - A.card) 1
  have hB : B.card = n := by
    unfold B
    rw [Multiset.card_add, Multiset.card_replicate]
    omega
  have he : B.prod = A.prod := by simp [B, Multiset.prod_add, Multiset.prod_replicate]
  rw [← he]
  refine mem_markProducts ?_ hB
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · exact Finset.mem_insert_of_mem (hA x hx)
  · rw [(Multiset.mem_replicate.mp hx).2]
    exact Finset.mem_insert_self _ _

end Products

/-- Count monic labels after fixing the two cubic statistics. A factor r!
is saved by first selecting the unordered support of the cubic factors. -/
theorem labelType_card (hH : H ≠ 0) (hn : (labelType H e h r).Nonempty) :
    (labelType H e h r).card * r.factorial ≤
      100 ^ e * (markOmega 3 H) ^ r * (markOmega 4 H) ^ ((e - 3 * h) / 4) := by
  classical
  let S := (primeSupport H).filter fun p => min p.natDegree 4 = 3
  let T := (primeSupport H).filter fun p => min p.natDegree 4 = 4
  let N := (e - 3 * h) / 4
  let U := (S.powersetCard r).biUnion (fun s => markProducts s h)
  let V := markProducts (insert 1 T) N
  obtain ⟨a, ha⟩ := hn
  obtain ⟨hr, hh, _, ht, _⟩ := labelType_spec hH ha
  have hu : U.card ≤ S.card.choose r * 2 ^ (r + h) := by
    refine Finset.card_biUnion_le.trans ?_
    rw [← Finset.card_powersetCard, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun s hs => (markProducts_le s h).trans ?_
    rw [(Finset.mem_powersetCard.mp hs).2]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hv : V.card ≤ 2 ^ N * T.card ^ N := by
    refine (markProducts_pow _ _).trans ?_
    rw [← mul_pow]
    by_cases h0 : N = 0
    · simp [h0]
    have hp : 0 < T.card := (ht (by unfold N at h0; omega)).2
    exact Nat.pow_le_pow_left ((Finset.card_insert_le _ _).trans (by omega)) _
  have hs : labelType H e h r ⊆ (U ×ˢ V).image (fun z => z.1 * z.2) := by
    intro b hb
    obtain ⟨A, B, he, hc, hd, hA, hB, hdeg, _⟩ := label_decompose hH hb
    refine Finset.mem_image.mpr ⟨(A.prod, B.prod), Finset.mem_product.mpr ⟨?_, ?_⟩, he⟩
    · exact Finset.mem_biUnion.mpr ⟨A.toFinset, Finset.mem_powersetCard.mpr ⟨hA, hd⟩,
        mem_markProducts (fun _ hp => Multiset.mem_toFinset.mpr hp) hc⟩
    · exact padded_markProducts hB (by unfold N; omega)
  have hcard : (labelType H e h r).card ≤ U.card * V.card := by
    rw [← Finset.card_product]
    exact (Finset.card_le_card hs).trans Finset.card_image_le
  have hf : r.factorial * S.card.choose r ≤ S.card ^ r := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have hp : 2 ^ (r + h) * 2 ^ N ≤ (100 : ℕ) ^ e := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show r + h + N ≤ e by unfold N; omega)).trans (Nat.pow_le_pow_left (by decide) e)
  calc
    _ ≤ (S.card.choose r * 2 ^ (r + h)) * (2 ^ N * T.card ^ N) * r.factorial :=
      Nat.mul_le_mul_right _ (hcard.trans (Nat.mul_le_mul hu hv))
    _ = (2 ^ (r + h) * 2 ^ N) * (r.factorial * S.card.choose r) * T.card ^ N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hf)

end
end FunctionFieldLRC.Quadratic.LinearRange
