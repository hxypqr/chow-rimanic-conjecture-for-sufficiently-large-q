import FunctionFieldLRC.Quadratic.Blocks

/-!
# Direct decomposition by iterated contraction

The operator X is multiplication by the indeterminate, and Y becomes
the identity in the affine chart. For W, contract to the space of u
for which u and Xu both belong to W. The expansion of this smaller
space has a complement in W. Its basis contributes blocks of width zero.

We use the resulting dimension identity recursively. At each step we
record the total dimension and the sum of the widths, avoiding a separate
choice of bases indexed by all the contraction levels.
-/

namespace FunctionFieldLRC.Quadratic.ShiftDecomposition

open Polynomial Module

variable {F : Type*} [Field F] {W V : Submodule F F[X]} {D n L : ℕ}

noncomputable section

/-- The next space in the descending sequence. -/
def contract (W : Submodule F F[X]) : Submodule F F[X] :=
  W ⊓ W.comap (LinearMap.mulLeft F X)

/-- The sum W + XW. -/
def expand (W : Submodule F F[X]) : Submodule F F[X] :=
  W ⊔ W.map (LinearMap.mulLeft F X)

theorem mem_contract {p : F[X]} : p ∈ contract W ↔ p ∈ W ∧ X * p ∈ W := Iff.rfl

theorem contract_le (W : Submodule F F[X]) : contract W ≤ W := inf_le_left

theorem expand_contract_le (W : Submodule F F[X]) : expand (contract W) ≤ W :=
  sup_le (contract_le _) (Submodule.map_le_iff_le_comap.mpr inf_le_right)

theorem intersection_X (W : Submodule F F[X]) :
    W ⊓ W.map (LinearMap.mulLeft F X) = (contract W).map (LinearMap.mulLeft F X) := by
  ext p
  constructor
  · rintro ⟨hw, q, hq, rfl⟩
    exact ⟨q, ⟨hq, hw⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.2, q, hq.1, rfl⟩

private theorem X_rank (W : Submodule F F[X]) :
    finrank F (W.map (LinearMap.mulLeft F X)) = finrank F W := by
  have hi : Function.Injective (LinearMap.mulLeft F (X : F[X])) :=
    fun _ _ h ↦ mul_left_cancel₀ X_ne_zero h
  exact (Submodule.equivMapOfInjective _ hi W).finrank_eq.symm

private instance finite_contract (W : Submodule F F[X]) [FiniteDimensional F W] :
    FiniteDimensional F (contract W) := Submodule.finiteDimensional_of_le (contract_le W)

theorem expand_rank (W : Submodule F F[X]) [FiniteDimensional F W] :
    finrank F (expand W) + finrank F (contract W) = 2 * finrank F W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (W.map (LinearMap.mulLeft F X))
  rw [intersection_X, X_rank, X_rank, ← two_mul] at h
  exact h

/-- The recursion a₀ + a₂ = dim C + 2 a₁ for a complement C. -/
theorem complement_step (W : Submodule F F[X]) [FiniteDimensional F W] :
    ∃ C : Submodule F F[X], C ≤ W ∧ Disjoint (expand (contract W)) C ∧
      expand (contract W) ⊔ C = W ∧
      finrank F W + finrank F (contract (contract W)) =
        finrank F C + 2 * finrank F (contract W) := by
  let A := expand (contract W)
  have hA : A ≤ W := expand_contract_le _
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl A
  let C := Q ⊓ W
  have hC : C ≤ W := inf_le_right
  have hdis : Disjoint A C := hQ.disjoint.mono_right inf_le_left
  have hsup : A ⊔ C = W := by
    rw [show C = Q ⊓ W from rfl, ← sup_inf_assoc_of_le Q hA, hQ.sup_eq_top, top_inf_eq]
  refine ⟨C, hC, hdis, hsup, ?_⟩
  letI := Submodule.finiteDimensional_of_le hA
  letI := Submodule.finiteDimensional_of_le hC
  have hr := Submodule.finrank_sup_add_finrank_inf_eq A C
  rw [hsup, hdis.eq_bot, finrank_bot, add_zero] at hr
  change finrank F W = finrank F (expand (contract W)) + finrank F C at hr
  rw [hr, ← expand_rank (contract W)]
  omega

/-- W at level j. -/
def level (W : Submodule F F[X]) : ℕ → Submodule F F[X]
  | 0 => W
  | j + 1 => contract (level W j)

theorem level_le (W : Submodule F F[X]) (j : ℕ) : level W j ≤ W := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (contract_le _).trans ih

private theorem short_iff {p : F[X]} (hp : p ≠ 0) :
    p ∈ degreeLT F n ↔ p.natDegree < n := by
  rw [mem_degreeLT, degree_eq_natDegree hp]
  exact WithBot.coe_lt_coe

theorem contract_degree (h : W ≤ degreeLT F (n + 1)) : contract W ≤ degreeLT F n := by
  intro p hp
  by_cases hp0 : p = 0
  · simp [hp0]
  have hX := h (mem_contract.mp hp).2
  rw [short_iff (mul_ne_zero X_ne_zero hp0), natDegree_mul X_ne_zero hp0, natDegree_X] at hX
  rw [short_iff hp0]
  omega

theorem level_degree (h : W ≤ degreeLT F (n + L)) : level W L ≤ degreeLT F n := by
  induction L generalizing n with
  | zero => exact h
  | succ L ih =>
    apply contract_degree
    exact ih (by rw [show n + 1 + L = n + (L + 1) by omega]; exact h)

theorem mem_level {p : F[X]} (h : ∀ i ≤ L, X ^ i * p ∈ W) : p ∈ level W L := by
  induction L generalizing p with
  | zero => simpa [level] using h 0 le_rfl
  | succ L ih =>
    apply mem_contract.mpr
    refine ⟨ih fun i hi ↦ h i (by omega), ih fun i hi ↦ ?_⟩
    rw [← mul_assoc, ← pow_succ]
    exact h _ (by omega)

/-- Telescoping the convexity of the dimensions gives the lower bound
needed to prove independence after re-expanding by L shifts. -/
theorem level_bound (W : Submodule F F[X]) [FiniteDimensional F W] (L : ℕ) :
    (L + 1) * finrank F (level W L) ≤ finrank F W + L * finrank F (level W (L + 1)) := by
  induction L with
  | zero => simp only [level, zero_add, one_mul, zero_mul, add_zero]; exact le_rfl
  | succ L ih =>
    letI := Submodule.finiteDimensional_of_le (level_le W L)
    obtain ⟨C, _, _, _, hC⟩ := complement_step (level W L)
    change finrank F (level W L) + finrank F (level W (L + 2)) =
      finrank F C + 2 * finrank F (level W (L + 1)) at hC
    have hstep : 2 * finrank F (level W (L + 1)) ≤
        finrank F (level W L) + finrank F (level W (L + 2)) := by omega
    nlinarith only [ih, Nat.mul_le_mul_left (L + 1) hstep]

section Coefficients

variable {ι : Type*} [Fintype ι] {b : ι → F[X]} {w : ι → ℕ}

theorem block_term (i : ι) {p : F[X]} (hp : p ∈ degreeLT F (w i + n)) :
    b i * p ∈ LinearMap.range (blocks b w n) := by
  classical
  let v : (j : ι) → degreeLT F (w j + n) := fun j ↦
    if h : j = i then ⟨p, h.symm ▸ hp⟩ else 0
  refine ⟨v, ?_⟩
  change ∑ j, b j * (v j).val = b i * p
  rw [Finset.sum_eq_single i]
  · simp [v]
  · intro j _ h
    simp [v, h]
  · simp

private theorem short_coeff {p : F[X]} (hp : p ∈ degreeLT F (n + 1)) : p.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le] at hp
  exact hp

/-- Shifting every coefficient extends the block representation. -/
theorem shift_range_le {p : F[X]} (hp : p ∈ LinearMap.range (blocks b w 1))
    (j : Fin (L + 1)) (hV : ∀ i : ι, ∀ q ∈ degreeLT F (w i + (L + 1)), b i * q ∈ V) :
    X ^ j.val * p ∈ V := by
  obtain ⟨A, rfl⟩ := hp
  change X ^ j.val * (∑ i, b i * (A i).val) ∈ V
  rw [Finset.mul_sum]
  apply V.sum_mem
  intro i _
  rw [mul_left_comm]
  exact hV i _ (shift_mem_degreeLT (short_coeff (A i).property) j)

theorem expand_range_le (hW : W ≤ LinearMap.range (blocks b w 1))
    (hV : ∀ i : ι, ∀ q ∈ degreeLT F (w i + (1 + 1)), b i * q ∈ V) :
    expand W ≤ V := by
  apply sup_le
  · intro p hp
    simpa using shift_range_le (hW hp) (L := 1) ⟨0, by decide⟩ hV
  · rintro _ ⟨p, hp, rfl⟩
    change X * p ∈ V
    simpa using shift_range_le (hW hp) (L := 1) ⟨1, by decide⟩ hV

private theorem basis_le (C : Submodule F F[X]) [FiniteDimensional F C]
    (h : ∀ j, ((finBasis F C) j).val ∈ V) : C ≤ V := by
  intro p hp
  let x : C := ⟨p, hp⟩
  have he := congrArg C.subtype ((finBasis F C).sum_repr x)
  rw [map_sum] at he
  change C.subtype x ∈ V
  rw [← he]
  apply V.sum_mem
  intro j _
  rw [map_smul]
  exact V.smul_mem _ (h j)

end Coefficients

/-- The induction maintains two exact dimension counts. A block of width
d contributes d+1 to W and d to the next contraction. -/
theorem generate (W : Submodule F F[X]) (hW : W ≤ degreeLT F n) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → F[X]) (w : ι → ℕ),
      (∀ i, b i ≠ 0 ∧ (b i).natDegree + w i < n) ∧
      W ≤ LinearMap.range (blocks b w 1) ∧
      (∑ i, (w i + 1)) = finrank F W ∧ (∑ i, w i) = finrank F (contract W) := by
  classical
  induction n generalizing W with
  | zero =>
    letI := Submodule.finiteDimensional_of_le hW
    have hd := Submodule.finrank_mono hW
    rw [dim_degreeLT] at hd
    have hw0 := (Nat.eq_zero_of_le_zero hd)
    have hc0 := Nat.eq_zero_of_le_zero ((Submodule.finrank_mono (contract_le W)).trans hd)
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i ↦ i.elim, ?_, ?_, ?_⟩
    · exact (Submodule.finrank_eq_zero.mp hw0).le.trans bot_le
    · simp [hw0]
    · simp [hc0]
  | succ n ih =>
    letI := Submodule.finiteDimensional_of_le hW
    obtain ⟨C, hCW, _, hsup, hdim⟩ := complement_step W
    letI := Submodule.finiteDimensional_of_le hCW
    obtain ⟨ι, fi, b, w, hb, hw, hw₁, hw₂⟩ := ih (contract W) (contract_degree hW)
    let J := Fin (finrank F C)
    let B : ι ⊕ J → F[X] := Sum.elim b (fun j ↦ ((finBasis F C) j).val)
    let d : ι ⊕ J → ℕ := Sum.elim (fun i ↦ w i + 1) (fun _ ↦ 0)
    refine ⟨ι ⊕ J, inferInstance, B, d, ?_, ?_, ?_, ?_⟩
    · rintro (i | j)
      · change b i ≠ 0 ∧ (b i).natDegree + (w i + 1) < n + 1
        exact ⟨(hb i).1, by have := (hb i).2; omega⟩
      · let z := (finBasis F C) j
        change z.val ≠ 0 ∧ z.val.natDegree + 0 < n + 1
        have hz : z.val ≠ 0 := fun h ↦ (finBasis F C).ne_zero j (Subtype.ext h)
        exact ⟨hz, by rw [add_zero]; exact (short_iff hz).mp (hW (hCW z.property))⟩
    · rw [← hsup]
      apply sup_le
      · apply expand_range_le hw
        intro i q hq
        exact block_term (b := B) (w := d) (n := 1) (.inl i) (by
          change q ∈ degreeLT F (w i + 1 + 1)
          exact hq)
      · apply basis_le
        intro j
        have h₁ : (1 : F[X]) ∈ degreeLT F (d (.inr j) + 1) := by
          change (1 : F[X]) ∈ degreeLT F 1
          rw [short_iff one_ne_zero, natDegree_one]
          decide
        change B (.inr j) ∈ LinearMap.range (blocks B d 1)
        simpa only [mul_one] using block_term (b := B) (w := d) (.inr j) h₁
    · rw [Fintype.sum_sum_type]
      change (∑ i, (w i + 1 + 1)) + (∑ _j : Fin (finrank F C), (0 + 1)) = finrank F W
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_fin, zero_add] at hw₁ ⊢
      omega
    · rw [Fintype.sum_sum_type]
      change (∑ i, (w i + 1)) + (∑ _j : Fin (finrank F C), 0) = _
      rw [hw₁, Finset.sum_const_zero, add_zero]

variable {ι : Type*} [Fintype ι] {b : ι → F[X]} {w : ι → ℕ} {S : Finset F[X]}

private theorem rank_inputs (w : ι → ℕ) (r : ℕ) :
    finrank F ((i : ι) → degreeLT F (w i + r)) = ∑ i, (w i + r) := by
  rw [finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ dim_degreeLT _ _

/-- Directness persists when each input coefficient is restricted to
a smaller degree window. -/
theorem injective_mono {l r : ℕ} (hle : l ≤ r) (hi : Function.Injective (blocks b w r)) :
    Function.Injective (blocks b w l) := by
  let lift : ((i : ι) → degreeLT F (w i + l)) → ((i : ι) → degreeLT F (w i + r)) :=
    fun p i ↦ ⟨(p i).val, by
      have h := mem_degreeLT.mp (p i).property
      exact mem_degreeLT.mpr (h.trans_le (WithBot.coe_le_coe.mpr (Nat.add_le_add_left hle _)))⟩
  intro p q he
  have he' : lift p = lift q := hi (show blocks b w r (lift p) = blocks b w r (lift q) from he)
  funext i
  have h := congrArg Subtype.val (congrFun he' i)
  exact Subtype.ext h

/-- The number of inputs in the re-expanded blocks is bounded by the
dimension of the initial space, by telescoping the contraction inequality. -/
private theorem input_bound (W : Submodule F F[X]) [FiniteDimensional F W] (L : ℕ)
    (hw₁ : (∑ i, (w i + 1)) = finrank F (level W L))
    (hw₂ : (∑ i, w i) = finrank F (contract (level W L))) :
    (∑ i, (w i + (L + 1))) ≤ finrank F W := by
  have h := level_bound W L
  rw [show level W (L + 1) = contract (level W L) from rfl, ← hw₂, ← hw₁] at h
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_univ] at h ⊢
  nlinarith only [h]

private theorem shifts_rank_le (S : Finset F[X]) (n : ℕ) :
    finrank F (shifts n S) ≤ S.card * n := by
  classical
  let b : S → F[X] := fun i ↦ i.val
  let w : S → ℕ := fun _ ↦ 0
  have hr : Represented S b w := by
    refine ⟨1, one_ne_zero, ?_⟩
    intro f hf
    let i : S := ⟨f, hf⟩
    refine ⟨fun j ↦ if j = i then 1 else 0, fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i <;> simp [w, hj]
    · rw [Finset.sum_eq_single i]
      · simp [i, b]
      · intro j _ h
        simp [h]
      · simp
  simpa [w] using hr.dimension n

/-- The initial tuple lies at level L because the initial space contains
all of its first L+1 shifts. -/
theorem mem_last_level {p : F[X]} (hp : p ∈ S) (L : ℕ) :
    p ∈ level (shifts (L + 1) S) L := by
  exact mem_level fun j hj ↦ shift_mem hp ⟨j, by omega⟩

/-- Formula (12) for a finite family of polynomial representatives.
The same generators work for every window up to L. -/
theorem decomposition (hS : FamilyInDegree D S) (L : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → F[X]) (w : ι → ℕ),
      (∀ i, b i ≠ 0 ∧ (b i).natDegree + w i ≤ D) ∧
      (∀ p ∈ S, p ∈ LinearMap.range (blocks b w 1)) ∧
      (∀ l ≤ L, Function.Injective (blocks b w (l + 1))) ∧
      LinearMap.range (blocks b w (L + 1)) = shifts (L + 1) S ∧
      (∑ i, (w i + (L + 1))) = finrank F (shifts (L + 1) S) ∧
      (∑ i, (w i + (L + 1))) ≤ S.card * (L + 1) := by
  let W := shifts (L + 1) S
  have hW : W ≤ degreeLT F (D + 1 + L) := by
    rw [show D + 1 + L = D + (L + 1) by omega]
    exact shifts_bound hS _
  letI := Submodule.finiteDimensional_of_le hW
  obtain ⟨I, fi, B, d, hB, hgen, hd₁, hd₂⟩ := generate (level W L) (level_degree hW)
  have hmem : ∀ p ∈ S, p ∈ LinearMap.range (blocks B d 1) :=
    fun p hp ↦ hgen (mem_last_level hp L)
  have hle : W ≤ LinearMap.range (blocks B d (L + 1)) := by
    apply shifts_le
    intro p hp j
    exact shift_range_le (hmem p hp) j (fun i _ hq ↦ block_term i hq)
  have hu := input_bound W L hd₁ hd₂
  have he : LinearMap.range (blocks B d (L + 1)) = W :=
    (Submodule.eq_of_le_of_finrank_le hle ((dim_blocks B d _).trans hu)).symm
  have heq := Nat.le_antisymm hu
    ((Submodule.finrank_mono hle).trans (dim_blocks B d _))
  have hi : Function.Injective (blocks B d (L + 1)) := by
    have hr := (blocks B d (L + 1)).finrank_range_add_finrank_ker
    rw [he, rank_inputs, heq] at hr
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    omega
  refine ⟨I, fi, B, d, fun i ↦ ⟨(hB i).1, Nat.le_of_lt_succ (hB i).2⟩, hmem,
    fun l hl ↦ injective_mono (Nat.succ_le_succ hl) hi, he, heq, ?_⟩
  exact hu.trans (shifts_rank_le S _)

/-- The original family can be used with the common-denominator estimates,
taking the denominator equal to one. -/
theorem represented_of_mem (h : ∀ p ∈ S, p ∈ LinearMap.range (blocks b w 1)) :
    Represented S b w := by
  refine ⟨1, one_ne_zero, ?_⟩
  intro p hp
  obtain ⟨A, rfl⟩ := h p hp
  exact ⟨fun i ↦ (A i).val, fun i ↦ short_coeff (A i).property, one_mul _⟩

/-- The cardinality bound follows even if some of the allowed widths are zero. -/
theorem card_le_of_width {r : ℕ} (hw : (∑ i, (w i + (L + 1))) ≤ r * (L + 1)) :
    Fintype.card ι ≤ r := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hw
  exact Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_left _ _) hw) (Nat.succ_pos _)

/-- Formula (12) for an arbitrary indexed tuple, allowing repetitions and
zero entries. The number of summands does not exceed the tuple length. -/
theorem decomposition_tuple {κ : Type*} [Fintype κ] (v : κ → F[X])
    (hv : ∀ j, (v j).natDegree ≤ D) (L : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → F[X]) (w : ι → ℕ),
      (∀ i, b i ≠ 0 ∧ (b i).natDegree + w i ≤ D) ∧
      (∀ j, v j ∈ LinearMap.range (blocks b w 1)) ∧
      (∀ l ≤ L, Function.Injective (blocks b w (l + 1))) ∧
      (∑ i, (w i + (L + 1))) ≤ Fintype.card κ * (L + 1) ∧
      Fintype.card ι ≤ Fintype.card κ := by
  classical
  let T := (Finset.univ.image v).erase 0
  have hT : FamilyInDegree D T := by
    intro p hp
    obtain ⟨h0, h⟩ := Finset.mem_erase.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨h0, hv j⟩
  have hcard : T.card ≤ Fintype.card κ :=
    Finset.card_erase_le.trans (Finset.card_image_le.trans (le_of_eq Finset.card_univ))
  obtain ⟨I, fi, B, d, hB, hmem, hinj, _, _, hw⟩ := decomposition hT L
  have hw' := hw.trans (Nat.mul_le_mul_right _ hcard)
  refine ⟨I, fi, B, d, hB, ?_, hinj, hw', card_le_of_width hw'⟩
  intro j
  by_cases hj : v j = 0
  · rw [hj]
    exact Submodule.zero_mem _
  exact hmem _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_image_of_mem v (Finset.mem_univ _)⟩)

end

end FunctionFieldLRC.Quadratic.ShiftDecomposition
