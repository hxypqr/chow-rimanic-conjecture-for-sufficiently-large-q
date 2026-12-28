import FunctionFieldLRC.Quadratic.RemovalEvents

/-!
# Common numerator and least common multiple of the denominators

For each denominator, its assigned degree may exceed the degree of its
affine polynomial. The maximum of these differences accounts for the
factor at infinity in the homogeneous least common multiple.

The sum of the shift blocks is computed before passing to annihilators.
We keep a separate numerator block in the sum to include the empty family.
-/

namespace FunctionFieldLRC.Quadratic.Numerator

open Polynomial Removal

variable {F ι : Type*} [Field F] {M a d : F[X]} {A : ι → F[X]} {b : ι → ℕ}
  {J : Finset ι} {r n : ℕ}

noncomputable section

open Classical in
/-- The degree of the homogeneous least common multiple. M specifies
the common numerator in applications and does not affect this degree. -/
def spanDegree (_M : F[X]) (A : ι → F[X]) (b : ι → ℕ) (J : Finset ι) : ℕ :=
  (J.lcm A).natDegree + J.sup (fun i ↦ b i - (A i).natDegree)

private theorem quot_dvd (hm : M ≠ 0) (ha : a ∣ M) : M / a ∣ M := by
  have h := EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero hm ha) ha
  exact ⟨a, by rw [mul_comm]; exact h.symm⟩

private theorem quot_ne (hm : M ≠ 0) (ha : a ∣ M) : M / a ≠ 0 :=
  ne_zero_of_dvd_ne_zero hm (quot_dvd hm ha)

private theorem degree_quot (hm : M ≠ 0) (ha : a ∣ M) :
    a.natDegree + (M / a).natDegree = M.natDegree := by
  have ha0 := ne_zero_of_dvd_ne_zero hm ha
  rw [← natDegree_mul ha0 (quot_ne hm ha), EuclideanDomain.mul_div_cancel' ha0 ha]

private theorem dvd_quot_iff (hm : M ≠ 0) (ha : a ∣ M) :
    d ∣ M / a ↔ a * d ∣ M := by
  have ha0 := ne_zero_of_dvd_ne_zero hm ha
  rw [← mul_dvd_mul_iff_left ha0, EuclideanDomain.mul_div_cancel' ha0 ha]

private theorem reverse_dvd (hm : M ≠ 0) (ha : a ∣ M) (hd : d ∣ M) :
    d ∣ M / a ↔ a ∣ M / d := by
  rw [dvd_quot_iff hm ha, dvd_quot_iff hm hd, mul_comm]

open Classical in
/-- Common divisors of the quotient polynomials are exactly the divisors
of the quotient by the least common multiple. -/
theorem dvd_quot_lcm (hm : M ≠ 0) (h : ∀ i ∈ J, A i ∣ M) (hd : d ∣ M) :
    d ∣ M / J.lcm A ↔ ∀ i ∈ J, d ∣ M / A i := by
  rw [reverse_dvd hm (Finset.lcm_dvd h) hd, Finset.lcm_dvd_iff]
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ (reverse_dvd hm (h i hi) hd).symm

open Classical in
private theorem center_quot_insert {i : ι} (hm : M ≠ 0)
    (h : ∀ j ∈ insert i J, A j ∣ M) :
    Associated (center (M / J.lcm A) (M / A i)) (M / (insert i J).lcm A) := by
  have hJ : ∀ j ∈ J, A j ∣ M := fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
  have he (t : F[X]) (ht : t ∣ M) :
      t ∣ center (M / J.lcm A) (M / A i) ↔ t ∣ M / (insert i J).lcm A := by
    rw [dvd_center, dvd_quot_lcm hm hJ ht, dvd_quot_lcm hm h ht,
      Finset.forall_mem_insert, and_comm]
  exact associated_of_dvd_dvd
    ((he _ ((center_left _ _).trans (quot_dvd hm (Finset.lcm_dvd hJ)))).mp dvd_rfl)
    ((he _ (quot_dvd hm (Finset.lcm_dvd h))).mpr dvd_rfl)

open Classical in
private theorem merge_insert {i : ι} (hm : M ≠ 0)
    (h : ∀ j ∈ insert i J, A j ≠ 0 ∧ A j ∣ M ∧ (A j).natDegree ≤ b j) (r : ℕ) :
    polynomialBlock (r + spanDegree M A b J) (M / J.lcm A) ⊔
        polynomialBlock (r + b i) (M / A i) =
      polynomialBlock (r + spanDegree M A b (insert i J)) (M / (insert i J).lcm A) := by
  have hd : ∀ j ∈ insert i J, A j ∣ M := fun j hj ↦ (h j hj).2.1
  have hJ : J.lcm A ∣ M := Finset.lcm_dvd fun j hj ↦ hd j (Finset.mem_insert_of_mem hj)
  obtain ⟨_, hi, hb⟩ := h i (Finset.mem_insert_self _ _)
  have hL := Finset.lcm_dvd hd
  have ht := center_quot_insert hm hd
  have hC := center_ne (quot_ne hm hJ) (M / A i)
  have he : (center (M / J.lcm A) (M / A i)).natDegree =
      (M / (insert i J).lcm A).natDegree :=
    Nat.le_antisymm (natDegree_le_of_dvd ht.dvd (quot_ne hm hL))
      (natDegree_le_of_dvd ht.symm.dvd hC)
  let p := J.sup fun j ↦ b j - (A j).natDegree
  let q := b i - (A i).natDegree
  have hsum := merge_blocks hm (quot_dvd hm hJ) (quot_dvd hm hi)
    (Nat.le_add_right _ p) (Nat.le_add_right _ q) r
  have h₁ := degree_quot hm hJ
  have h₂ := degree_quot hm hi
  have h₃ := degree_quot hm hL
  have e₁ : M.natDegree + p - (M / J.lcm A).natDegree = spanDegree M A b J := by
    unfold spanDegree p
    omega
  have e₂ : M.natDegree + q - (M / A i).natDegree = b i := by unfold q; omega
  have e₃ : max (M.natDegree + p) (M.natDegree + q) -
      (center (M / J.lcm A) (M / A i)).natDegree = spanDegree M A b (insert i J) := by
    rw [spanDegree, Finset.sup_insert]
    change _ = (Finset.lcm (insert i J) A).natDegree + max q p
    omega
  rw [e₁, e₂, e₃, block_associated hC (quot_ne hm hL) ht] at hsum
  exact hsum

open Classical in
/-- Equation (16) with the numerator block included, valid even when J
is empty. The lengths r + b i need not be constant. -/
theorem block_span (hm : M ≠ 0)
    (h : ∀ i ∈ J, A i ≠ 0 ∧ A i ∣ M ∧ (A i).natDegree ≤ b i) (r : ℕ) :
    polynomialBlock r M ⊔ J.sup (fun i ↦ polynomialBlock (r + b i) (M / A i)) =
      polynomialBlock (r + spanDegree M A b J) (M / J.lcm A) := by
  induction J using Finset.induction_on with
  | empty => simp [spanDegree, EuclideanDomain.div_one]
  | @insert i J _ ih =>
    have hh := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sup_insert, ← sup_assoc, sup_right_comm, hh]
    exact merge_insert hm h r

theorem anchor_le (hm : M ≠ 0) (ha : a ∣ M) {j : ℕ} (hb : a.natDegree ≤ j) (r : ℕ) :
    polynomialBlock r M ≤ polynomialBlock (r + j) (M / a) := by
  have ha0 := ne_zero_of_dvd_ne_zero hm ha
  intro p hp
  obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hp
  apply mem_polynomialBlock.mpr
  refine ⟨a * z, ?_, ?_⟩
  · by_cases hz0 : z = 0
    · simp [hz0]
    rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero ha0 hz0), natDegree_mul ha0 hz0]
    rw [mem_degreeLT, degree_eq_natDegree hz0] at hz
    have hz' : z.natDegree < r := WithBot.coe_lt_coe.mp hz
    exact WithBot.coe_lt_coe.mpr (show a.natDegree + z.natDegree < r + j by omega)
  · rw [← mul_assoc, mul_comm (M / a), EuclideanDomain.mul_div_cancel' ha0 ha]

open Classical in
/-- The unanchored sum in (16) for a nonempty family. In particular,
when b i = b and r = k - b, each original block has length k. -/
theorem block_span_of_nonempty (hm : M ≠ 0)
    (h : ∀ i ∈ J, A i ≠ 0 ∧ A i ∣ M ∧ (A i).natDegree ≤ b i)
    (hJ : J.Nonempty) (r : ℕ) :
    J.sup (fun i ↦ polynomialBlock (r + b i) (M / A i)) =
      polynomialBlock (r + spanDegree M A b J) (M / J.lcm A) := by
  obtain ⟨i, hi⟩ := hJ
  rw [← block_span hm h r]
  exact (sup_eq_right.mpr ((anchor_le hm (h i hi).2.1 (h i hi).2.2 r).trans
    (Finset.le_sup (f := fun j ↦ polynomialBlock (r + b j) (M / A j)) hi))).symm

private theorem kills_blocks (U : ι → Submodule F F[X]) (J : Finset ι)
    (x : CoeffSpace F n) :
    kills ((J.sup U).map (Compression.coeffVectorLinear n)) x ↔
      ∀ i ∈ J, kills ((U i).map (Compression.coeffVectorLinear n)) x := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Submodule.map_bot]
    simp [kills]
  | @insert i J _ ih =>
    rw [Finset.sup_insert, Submodule.map_sup, kills_sup, ih, Finset.forall_mem_insert]

open Classical in
/-- A common numerator and all its denominator tests give one event.
No dimension bound on the coefficient window is needed for this identity. -/
theorem group_iff (hm : M ≠ 0)
    (h : ∀ i ∈ J, A i ≠ 0 ∧ A i ∣ M ∧ (A i).natDegree ≤ b i) (x : CoeffSpace F n) :
    (event M r x ∧ ∀ i ∈ J, event (M / A i) (r + b i) x) ↔
      event (M / J.lcm A) (r + spanDegree M A b J) x := by
  unfold event
  rw [← block_span hm h r, Submodule.map_sup, kills_sup, kills_blocks]

open Classical in
/-- The total degree needed for the combined event is the maximum
of the total degrees of the individual tests and the anchor. -/
theorem span_size (hm : M ≠ 0) (h : ∀ i ∈ J, A i ∣ M)
    (hs : ∀ i ∈ J, M.natDegree + r + (b i - (A i).natDegree) ≤ n)
    (hn : M.natDegree + r ≤ n) :
    (M / J.lcm A).natDegree + (r + spanDegree M A b J) ≤ n := by
  have hdeg := degree_quot hm (Finset.lcm_dvd h)
  have hu : J.sup (fun i ↦ b i - (A i).natDegree) ≤ n - (M.natDegree + r) := by
    apply Finset.sup_le
    intro i hi
    have := hs i hi
    omega
  unfold spanDegree
  omega

/-- Conditional on the numerator event, all denominator tests in J
hold with probability q to the negative homogeneous lcm degree. -/
theorem group_count [Fintype F] (hm : M ≠ 0)
    (h : ∀ i ∈ J, A i ≠ 0 ∧ A i ∣ M ∧ (A i).natDegree ≤ b i)
    (hs : ∀ i ∈ J, M.natDegree + r + (b i - (A i).natDegree) ≤ n)
    (hn : M.natDegree + r ≤ n) :
    Nat.card {x : CoeffSpace F n // event M r x ∧ ∀ i ∈ J, event (M / A i) (r + b i) x} *
        Fintype.card F ^ spanDegree M A b J =
      Nat.card {x : CoeffSpace F n // event M r x} := by
  classical
  have hd : ∀ i ∈ J, A i ∣ M := fun i hi ↦ (h i hi).2.1
  have hw := span_size hm hd hs hn
  rw [Nat.card_congr (Equiv.subtypeEquivRight (group_iff hm h)),
    event_card (quot_ne hm (Finset.lcm_dvd hd)) hw, event_card hm hn, ← pow_add]
  congr 1
  omega

/-- The fixed homogeneous degree case in the coefficient kernel model.
Here j is the common assigned denominator degree and r = k - j. -/
theorem group_kernel_count [Fintype F] {j k D : ℕ} (hm : M ≠ 0) (hj : j ≤ k)
    (h : ∀ i ∈ J, A i ≠ 0 ∧ A i ∣ M ∧ (A i).natDegree ≤ j ∧ (M / A i).natDegree ≤ D)
    (hn : M.natDegree ≤ D + j) :
    Nat.card {x : CoeffSpace F (D + k) //
        event M (k - j) x ∧ ∀ i ∈ J, InKernel D k (M / A i) x} *
        Fintype.card F ^ spanDegree M A (fun _ ↦ j) J =
      Nat.card {x : CoeffSpace F (D + k) // event M (k - j) x} := by
  have ht : ∀ i ∈ J, A i ≠ 0 ∧ A i ∣ M ∧ (A i).natDegree ≤ j :=
    fun i hi ↦ ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1⟩
  have hs : ∀ i ∈ J, M.natDegree + (k - j) + (j - (A i).natDegree) ≤ D + k := by
    intro i hi
    obtain ⟨_, ha, hdeg, hd⟩ := h i hi
    have := degree_quot hm ha
    omega
  have hc := group_count (b := fun _ ↦ j) (r := k - j) hm ht hs (by omega)
  rw [Nat.sub_add_cancel hj] at hc
  refine Eq.trans ?_ hc
  apply congrArg (· * Fintype.card F ^ spanDegree M A (fun _ ↦ j) J)
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  exact (event_iff_inKernel (quot_ne hm (h i hi).2.1) (h i hi).2.2.2 x).symm

end

end FunctionFieldLRC.Quadratic.Numerator
