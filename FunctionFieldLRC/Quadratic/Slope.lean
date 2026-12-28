import FunctionFieldLRC.Quadratic.Transition
import FunctionFieldLRC.Quadratic.Upper

/-!
# One rational slope in the growth argument

Fix the two coprime coefficients a, b of the slope. Separate a relation
by its homogeneous degree j and a monic representative c of its denominator.
Within this group, a hit of one speed forces all the original hits given
the two endpoints. At most one survives the ordered deletion. The count
over all j and c is the integer form of (9).
-/

namespace FunctionFieldLRC.Quadratic.Slope

open Polynomial Module Rank Cleaning

variable {F : Type*} [Field F] {D k j e : ℕ} {a b c h h' f g w u v : F[X]}

private theorem mem_short {n : ℕ} {p : F[X]} (hp : p ≠ 0) :
    p ∈ degreeLT F n ↔ p.natDegree < n := by
  rw [mem_degreeLT, degree_eq_natDegree hp]
  exact WithBot.coe_lt_coe

private theorem product_bound {n m : ℕ} {p q : F[X]}
    (hp : p.natDegree + n ≤ m) (hq : q ∈ degreeLT F n) :
    p * q ∈ degreeLT F m := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hq0 : q = 0
  · simp [hq0]
  rw [mem_short (mul_ne_zero hp0 hq0), natDegree_mul hp0 hq0]
  rw [mem_short hq0] at hq
  omega

private theorem block_bound {n m : ℕ} {p : F[X]} (hp : p.natDegree + n ≤ m) :
    polynomialBlock n p ≤ degreeLT F m := by
  intro q hq
  obtain ⟨r, hr, rfl⟩ := mem_polynomialBlock.mp hq
  exact product_bound hp hr

/-- The overlap of the two blocks consists of common multiples, with
degree loss j coming from the larger of the two homogeneous constraints. -/
theorem coprime_inf_le (hc : c ≠ 0) (hh : h ≠ 0) (hcp : IsCoprime h c)
    (hj : max (e + h.natDegree) c.natDegree = j) (hjk : j < k) :
    polynomialBlock (k - e) c ⊓ polynomialBlock k h ≤ polynomialBlock (k - j) (c * h) := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := mem_polynomialBlock.mp hp.1
  obtain ⟨s, hs, he⟩ := mem_polynomialBlock.mp hp.2
  have hdr : h ∣ r := hcp.dvd_of_dvd_mul_right
    (show h ∣ r * c by rw [mul_comm, ← he]; exact dvd_mul_right _ _)
  obtain ⟨t, rfl⟩ := hdr
  have hst : s = c * t := mul_left_cancel₀ hh (he.trans (mul_left_comm c h t))
  subst s
  refine mem_polynomialBlock.mpr ⟨t, ?_, mul_assoc _ _ _⟩
  by_cases ht : t = 0
  · simp [ht]
  rw [mem_short (mul_ne_zero hh ht), natDegree_mul hh ht] at hr
  rw [mem_short (mul_ne_zero hc ht), natDegree_mul hc ht] at hs
  rw [mem_short ht]
  omega

/-- C S_(k-e-1) + H S_(k-1) = S_(k+j-e-1), dehomogenized. -/
theorem coprime_sum (hc : c ≠ 0) (hh : h ≠ 0) (hcp : IsCoprime h c)
    (hj : max (e + h.natDegree) c.natDegree = j) (hjk : j < k) :
    polynomialBlock (k - e) c ⊔ polynomialBlock k h = degreeLT F (k + j - e) := by
  have h₁ : polynomialBlock (k - e) c ≤ degreeLT F (k + j - e) := block_bound (by omega)
  have h₂ : polynomialBlock k h ≤ degreeLT F (k + j - e) := block_bound (by omega)
  letI := Submodule.finiteDimensional_of_le h₁
  letI := Submodule.finiteDimensional_of_le h₂
  letI : FiniteDimensional F (polynomialBlock (k - j) (c * h)) :=
    Submodule.finiteDimensional_of_le (block_bound (le_refl _))
  have hi := Submodule.finrank_mono (coprime_inf_le hc hh hcp hj hjk)
  rw [finrank_polynomialBlock (mul_ne_zero hc hh)] at hi
  have hd := Submodule.finrank_sup_add_finrank_inf_eq
    (polynomialBlock (k - e) c) (polynomialBlock k h)
  rw [finrank_polynomialBlock hc, finrank_polynomialBlock hh] at hd
  apply Submodule.eq_of_le_of_finrank_le (sup_le h₁ h₂)
  have hr : finrank F (degreeLT F (k + j - e)) = k + j - e := by
    simpa using finrank_eq_card_basis (degreeLT.basis F (k + j - e))
  rw [hr]
  omega

/-- A representative of a fixed slope, with the common factor H retained. -/
def InGroup (f g a b : F[X]) (e j : ℕ) (c u : F[X]) : Prop :=
  ∃ h : F[X], h ≠ 0 ∧ IsCoprime h c ∧ max (e + h.natDegree) c.natDegree = j ∧
    (f * a + g * b) * h = u * c

/-- The divisibility of the common numerator is forced by coprimality. -/
theorem InGroup.factor (hu : InGroup f g a b e j c u) (hc : c ≠ 0) :
    ∃ w h : F[X], f * a + g * b = w * c ∧ u = w * h ∧ h ≠ 0 ∧
      IsCoprime h c ∧ max (e + h.natDegree) c.natDegree = j := by
  obtain ⟨h, hh, hp, hj, he⟩ := hu
  have hd : c ∣ f * a + g * b :=
    hp.symm.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_left _ _)
  obtain ⟨w, hw⟩ := hd
  rw [mul_comm c w] at hw
  refine ⟨w, h, hw, ?_, hh, hp, hj⟩
  apply mul_right_cancel₀ hc
  rw [← he, hw]
  ring

theorem pairHeight_mul_le (hu : u ≠ 0) (hv : v ≠ 0)
    (hu' : u = w * h) (hv' : v = w * h') (hh : h ≠ 0) (hh' : h' ≠ 0)
    (h₁ : h.natDegree ≤ j) (h₂ : h'.natDegree ≤ j) : pairHeight u v ≤ j := by
  by_contra! hhigh
  have he : u * h' = v * h := by rw [hu', hv']; ring
  have hz := short_relation_zero (k := j + 1) hu hv hhigh
    ((mem_short hh').mpr (by omega)) ((mem_short hh).mpr (by omega)) he
  exact hh' hz.1

theorem InGroup.height (hu : InGroup f g a b e j c u) (hv : InGroup f g a b e j c v)
    (hc : c ≠ 0) (hu0 : u ≠ 0) (hv0 : v ≠ 0) : pairHeight u v ≤ j - e := by
  obtain ⟨w, h, hw, hu', hh, _, hj⟩ := hu.factor hc
  obtain ⟨w', h', hw', hv', hh', _, hj'⟩ := hv.factor hc
  have he : w' = w := mul_right_cancel₀ hc (hw'.symm.trans hw)
  subst w'
  exact pairHeight_mul_le hu0 hv0 hu' hv' hh hh' (by omega) (by omega)

/-- A shift of any other group member belongs to the span of the
two endpoint blocks and the chosen representative's block. -/
theorem InGroup.block_le (hu : InGroup f g a b e j c u) (hv : InGroup f g a b e j c v)
    (hc : c ≠ 0) (he : max a.natDegree b.natDegree = e) (hjk : j < k) :
    polynomialBlock k v ≤ polynomialBlock k f ⊔ polynomialBlock k g ⊔ polynomialBlock k u := by
  obtain ⟨w, h, hw, hu', hh, hcp, hj⟩ := hu.factor hc
  obtain ⟨w', h', hw', hv', _, _, hj'⟩ := hv.factor hc
  have heq : w' = w := mul_right_cancel₀ hc (hw'.symm.trans hw)
  subst w'
  intro p hp
  obtain ⟨t, ht, rfl⟩ := mem_polynomialBlock.mp hp
  have hmem : h' * t ∈ degreeLT F (k + j - e) := product_bound (by omega) ht
  rw [← coprime_sum hc hh hcp hj hjk] at hmem
  obtain ⟨r', hr', s', hs', hsum⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨r, hr, rfl⟩ := mem_polynomialBlock.mp hr'
  obtain ⟨s, hs, rfl⟩ := mem_polynomialBlock.mp hs'
  have hr₁ : a * r ∈ degreeLT F k := product_bound (by omega) hr
  have hr₂ : b * r ∈ degreeLT F k := product_bound (by omega) hr
  refine Submodule.mem_sup.mpr ⟨f * (a * r) + g * (b * r), Submodule.mem_sup.mpr
    ⟨_, mem_polynomialBlock.mpr ⟨_, hr₁, rfl⟩, _, mem_polynomialBlock.mpr ⟨_, hr₂, rfl⟩, rfl⟩,
    u * s, mem_polynomialBlock.mpr ⟨s, hs, rfl⟩, ?_⟩
  rw [hv', hu', mul_assoc w h' t, ← hsum, ← mul_assoc f, ← mul_assoc g, ← add_mul, hw]
  ring

variable {S : Finset F[X]} {idx : F[X] → ℕ} {x : CoeffSpace F (D + k)}

theorem InGroup.hit (hu : InGroup f g a b e j c u) (hv : InGroup f g a b e j c v)
    (hc : c ≠ 0) (he : max a.natDegree b.natDegree = e) (hjk : j < k)
    (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0) (hDg : g.natDegree ≤ D)
    (hu0 : u ≠ 0) (hDu : u.natDegree ≤ D) (hv0 : v ≠ 0) (hDv : v.natDegree ≤ D)
    (hfx : InKernel D k f x) (hgx : InKernel D k g x) (hux : InKernel D k u x) :
    InKernel D k v x := by
  have hle : shiftBlock D k v ≤ shiftBlock D k f ⊔ shiftBlock D k g ⊔ shiftBlock D k u := by
    apply (Submodule.map_le_map_iff_of_injective
      (coefficientPolynomialLinear_injective (D + k)) _ _).mp
    rw [Submodule.map_sup, Submodule.map_sup, map_shiftBlock hv0 hDv, map_shiftBlock hf hDf,
      map_shiftBlock hg hDg, map_shiftBlock hu0 hDu]
    exact hu.block_le hv hc he hjk
  have hall : kills (shiftBlock D k f ⊔ shiftBlock D k g ⊔ shiftBlock D k u) x := by
    rw [kills_sup, kills_sup, ← inKernel_iff_kills, ← inKernel_iff_kills, ← inKernel_iff_kills]
    exact ⟨⟨hfx, hgx⟩, hux⟩
  rw [inKernel_iff_kills, kills, Submodule.mem_dualAnnihilator]
  rw [kills, Submodule.mem_dualAnnihilator] at hall
  exact fun p hp ↦ hall p (hle hp)

/-- The relation for u has the required primitive Bézout certificate
and true homogeneous degree j. -/
theorem InGroup.triple_count [Fintype F] (hu : InGroup f g a b e j c u)
    (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0) (hDg : g.natDegree ≤ D)
    (hu0 : u ≠ 0) (hDu : u.natDegree ≤ D) (hfar : 2 * k ≤ pairHeight f g)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b) (hc : c ≠ 0)
    (he : max a.natDegree b.natDegree = e) (hjk : j < k) :
    tripleHits D k f g u * Fintype.card F ^ j = pairHits D k f g := by
  obtain ⟨h, hh, hcp, hj, hrel⟩ := hu
  have hp : PrimitiveRelation (a * h) (b * h) c := by
    obtain ⟨r, s, hrs⟩ := hab
    obtain ⟨p, q, hpq⟩ := hcp
    refine ⟨p * r, p * s, q, ?_⟩
    linear_combination p * h * hrs + hpq
  refine tripleHits_mul_of_primitive hf hDf hg hDg hu0 hDu hfar
    (mul_ne_zero ha hh) (mul_ne_zero hb hh) hc hp ?_ ?_ hjk
  · rwa [← mul_assoc, ← mul_assoc g, ← add_mul]
  · rw [natDegree_mul ha hh, natDegree_mul hb hh]
    omega

/-- The same neighbourhood as in the ordered cleaning step. -/
def nearby (k : ℕ) (u v : F[X]) : Prop := pairHeight u v ≤ k

/-- A group of speeds surviving at the given coefficient vector. -/
noncomputable def liveGroup (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (f g a b : F[X]) (e j : ℕ) (c : F[X]) (x : CoeffSpace F (D + k)) : Finset F[X] := by
  classical
  exact (survivors D k S idx (nearby k) x).filter (InGroup f g a b e j c)

@[simp] theorem mem_liveGroup : u ∈ liveGroup D k S idx f g a b e j c x ↔
    u ∈ survivors D k S idx (nearby k) x ∧ InGroup f g a b e j c u := by
  classical
  exact Finset.mem_filter

/-- Restricting the comparison to mutual neighbours can only enlarge
the survivor set. This allows the general separation lemma to apply
without requiring a height convention for the zero polynomial. -/
private theorem survivors_mutual (hu : u ∈ survivors D k S idx (nearby k) x) :
    u ∈ survivors D k S idx (fun p q ↦ nearby k p q ∧ nearby k q p) x := by
  obtain ⟨h₁, h₂⟩ := mem_survivors.mp hu
  exact mem_survivors.mpr ⟨h₁, fun p hp hl h ↦ h₂ p hp hl h.1⟩

theorem liveGroup_le_one (hS : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hjk : j < k) (hc : c ≠ 0) (x : CoeffSpace F (D + k)) :
    (liveGroup D k S idx f g a b e j c x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu', hum⟩ := mem_liveGroup.mp hu
  obtain ⟨hv', hvm⟩ := mem_liveGroup.mp hv
  have hu0 := (hS u (mem_hits.mp (survivors_subset hu')).1).1
  have hv0 := (hS v (mem_hits.mp (survivors_subset hv')).1).1
  by_contra hne
  have hsep := survivors_separated hi (fun _ _ h ↦ And.symm h)
    (survivors_mutual hu') (survivors_mutual hv') hne
  exact hsep ⟨(hum.height hvm hc hu0 hv0).trans (by omega),
    (hvm.height hum hc hv0 hu0).trans (by omega)⟩

section Count

variable [Fintype F]

/-- Times when both endpoints are hit, before cleaning. -/
noncomputable def pairSamples (D k : ℕ) (f g : F[X]) : Finset (CoeffSpace F (D + k)) := by
  classical
  exact Finset.univ.filter fun y ↦ InKernel D k f y ∧ InKernel D k g y

@[simp] theorem mem_pairSamples : x ∈ pairSamples D k f g ↔
    InKernel D k f x ∧ InKernel D k g x := by
  classical
  simp [pairSamples]

/-- Total surviving incidences, summed only over simultaneous endpoint hits. -/
noncomputable def groupMass (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (f g a b : F[X]) (e j : ℕ) (c : F[X]) : ℕ :=
  ∑ x ∈ pairSamples D k f g, (liveGroup D k S idx f g a b e j c x).card

theorem groupMass_le_triple (hS : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0) (hDg : g.natDegree ≤ D)
    (hc : c ≠ 0) (he : max a.natDegree b.natDegree = e) (hjk : j < k)
    (hu : u ∈ S) (hum : InGroup f g a b e j c u) :
    groupMass D k S idx f g a b e j c ≤ tripleHits D k f g u := by
  classical
  have htriple :
      tripleHits D k f g u = ((pairSamples D k f g).filter (InKernel D k u)).card := by
    rw [tripleHits, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext y
    simp
  rw [htriple, Finset.card_filter, groupMass]
  apply Finset.sum_le_sum
  intro y hy
  obtain ⟨hfy, hgy⟩ := mem_pairSamples.mp hy
  split
  · exact liveGroup_le_one hS hi hjk hc y
  · rename_i hn
    apply le_of_not_gt
    intro hpos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    obtain ⟨hvy, hvm⟩ := mem_liveGroup.mp hv
    obtain ⟨hvS, hvhit⟩ := mem_hits.mp (survivors_subset hvy)
    exact hn (hvm.hit hum hc he hjk hf hDf hg hDg (hS v hvS).1 (hS v hvS).2
      (hS u hu).1 (hS u hu).2 hfy hgy hvhit)

/-- For fixed j and c the conditional mass is at most q^(-j). -/
theorem groupMass_mul_le (hS : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0) (hDg : g.natDegree ≤ D)
    (hfar : 2 * k ≤ pairHeight f g)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b) (hc : c ≠ 0)
    (he : max a.natDegree b.natDegree = e) (hjk : j < k) :
    groupMass D k S idx f g a b e j c * Fintype.card F ^ j ≤ pairHits D k f g := by
  classical
  by_cases h : ∃ u ∈ S, InGroup f g a b e j c u
  · obtain ⟨u, hu, hum⟩ := h
    have hbnd := groupMass_le_triple hS hi hf hDf hg hDg hc he hjk hu hum
    exact (Nat.mul_le_mul_right _ hbnd).trans_eq
      (hum.triple_count hf hDf hg hDg (hS u hu).1 (hS u hu).2 hfar ha hb hab hc he hjk)
  · have hz : groupMass D k S idx f g a b e j c = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨huy, hum⟩ := mem_liveGroup.mp hu
      exact h ⟨u, (mem_hits.mp (survivors_subset huy)).1, hum⟩
    rw [hz, zero_mul]
    exact Nat.zero_le _

end Count

/-- Membership for a fixed coprime slope, allowing every nonzero denominator. -/
def OnSlope (k : ℕ) (f g a b : F[X]) (e : ℕ) (u : F[X]) : Prop :=
  ∃ j < k, ∃ c : F[X], c ≠ 0 ∧ InGroup f g a b e j c u

theorem InGroup.normalize (hu : InGroup f g a b e j c u) (hc : c ≠ 0) :
    ∃ d : F[X], d.Monic ∧ d.natDegree ≤ j ∧ InGroup f g a b e j d u := by
  obtain ⟨h, hh, hp, hj, hrel⟩ := hu
  let r : F[X] := C c.leadingCoeff
  let s : F[X] := C c.leadingCoeff⁻¹
  have hrs : r * s = 1 := by
    rw [show r = C c.leadingCoeff from rfl, show s = C c.leadingCoeff⁻¹ from rfl, ← C_mul,
      mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hc), C_1]
  have hs : s ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hrs
    exact zero_ne_one hrs
  have hd : s.natDegree = 0 := natDegree_C _
  have hcs : (c * s).natDegree = c.natDegree := by rw [natDegree_mul hc hs, hd, add_zero]
  refine ⟨c * s, monic_mul_leadingCoeff_inv hc, by omega,
    h * s, mul_ne_zero hh hs, ?_, ?_, ?_⟩
  · obtain ⟨v, z, hvz⟩ := hp
    refine ⟨v * r, z * r, ?_⟩
    calc
      v * r * (h * s) + z * r * (c * s) = (v * h + z * c) * (r * s) := by ring
      _ = 1 := by rw [hrs, hvz, one_mul]
  · rw [natDegree_mul hh hs, hd, add_zero, hcs, hj]
  · rw [← mul_assoc, hrel, mul_assoc]

/-- These are actual surviving speeds, counted once even if they admit
more than one presentation. -/
noncomputable def liveSlope (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (f g a b : F[X]) (e : ℕ) (x : CoeffSpace F (D + k)) : Finset F[X] := by
  classical
  exact (survivors D k S idx (nearby k) x).filter (OnSlope k f g a b e)

@[simp] theorem mem_liveSlope : u ∈ liveSlope D k S idx f g a b e x ↔
    u ∈ survivors D k S idx (nearby k) x ∧ OnSlope k f g a b e u := by
  classical
  exact Finset.mem_filter

variable [Fintype F]

theorem liveSlope_card_le (x : CoeffSpace F (D + k)) :
    (liveSlope D k S idx f g a b e x).card ≤
      ∑ j ∈ Finset.range k, ∑ c ∈ standardCover F j,
        (liveGroup D k S idx f g a b e j c x).card := by
  classical
  let B (j : ℕ) (c : F[X]) := liveGroup D k S idx f g a b e j c x
  have hsub : liveSlope D k S idx f g a b e x ⊆
      (Finset.range k).biUnion fun j ↦ (standardCover F j).biUnion (B j) := by
    intro u hu
    obtain ⟨hl, j, hj, c, hc, hum⟩ := mem_liveSlope.mp hu
    obtain ⟨d, hdm, hdd, hud⟩ := hum.normalize hc
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_biUnion.mpr
      ⟨d, (mem_standardCover F).mpr ⟨hdm, hdd⟩, mem_liveGroup.mpr ⟨hl, hud⟩⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))

private theorem threshold_bound {q : ℕ} (hq : 2 ≤ q) (j : ℕ) :
    projectiveThreshold q j ≤ 2 * q ^ j := by
  apply (Nat.mul_le_mul_right_iff (show 0 < q - 1 by omega)).mp
  rw [projectiveThreshold, geom_sum_mul_of_one_le (show 1 ≤ q by omega),
    pow_succ, mul_comm 2, mul_assoc]
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (by omega))

/-- Counting the Q_j monic denominator directions costs at most twice
the total of the original endpoint hits for each degree j. -/
theorem sum_groupMass_le (hS : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0) (hDg : g.natDegree ≤ D)
    (hfar : 2 * k ≤ pairHeight f g)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    (he : max a.natDegree b.natDegree = e) (hjk : j < k) :
    (∑ c ∈ standardCover F j, groupMass D k S idx f g a b e j c) ≤
      2 * pairHits D k f g := by
  apply (Nat.mul_le_mul_right_iff (show 0 < Fintype.card F ^ j by positivity)).mp
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _c ∈ standardCover F j, pairHits D k f g := by
      apply Finset.sum_le_sum
      intro c hc
      exact groupMass_mul_le hS hi hf hDf hg hDg hfar ha hb hab
        ((mem_standardCover F).mp hc).1.ne_zero he hjk
    _ = projectiveThreshold (Fintype.card F) j * pairHits D k f g := by
      rw [Finset.sum_const, smul_eq_mul, card_standardCover]
    _ ≤ (2 * Fintype.card F ^ j) * pairHits D k f g :=
      Nat.mul_le_mul_right _ (threshold_bound Fintype.one_lt_card j)
    _ = _ := by ring

/-- Equation (9) with the conditional denominator cleared.
Only the third point is required to survive, so the estimate also holds
if the two original endpoint hits are required to survive. -/
theorem one_slope_bound (hS : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0) (hDg : g.natDegree ≤ D)
    (hfar : 2 * k ≤ pairHeight f g)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    (he : max a.natDegree b.natDegree = e) :
    (∑ x ∈ pairSamples D k f g, (liveSlope D k S idx f g a b e x).card) ≤
      2 * k * pairHits D k f g := by
  calc
    _ ≤ ∑ x ∈ pairSamples D k f g, ∑ j ∈ Finset.range k, ∑ c ∈ standardCover F j,
        (liveGroup D k S idx f g a b e j c x).card :=
      Finset.sum_le_sum fun x _ ↦ liveSlope_card_le x
    _ = ∑ j ∈ Finset.range k, ∑ c ∈ standardCover F j,
        groupMass D k S idx f g a b e j c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.range k, 2 * pairHits D k f g :=
      Finset.sum_le_sum fun _ hj ↦ sum_groupMass_le hS hi hf hDf hg hDg hfar ha hb hab he
        (Finset.mem_range.mp hj)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

section TransitionBound

variable (A : Transition F D k) {T : Finset F[X]}

open Classical in
/-- The threshold m absorbs the weight of any active surviving point. -/
private theorem weight_indicator_le (hl : ∀ u ∈ T, OnSlope k f g a b e u)
    (y : CoeffSpace F (D + k)) :
    (A.m : ℝ) * (∑ u ∈ T, A.weight f g u y) ≤
      (if y ∈ pairSamples D k f g then
        ((liveSlope D k A.S A.idx f g a b e y).card : ℝ) else 0) := by
  classical
  let L := liveSlope D k A.S A.idx f g a b e y
  rw [Finset.mul_sum]
  split
  · calc
      _ ≤ ∑ u ∈ T, if u ∈ L then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro u hu
        unfold Transition.weight
        split
        · rename_i h
          have hul : u ∈ L := mem_liveSlope.mpr ⟨h.2.1, hl u hu⟩
          rw [if_pos hul, ← mul_div_assoc, mul_one]
          have hpos : (0 : ℝ) < ((A.live y).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨u, h.2.1⟩
          apply (div_le_iff₀ hpos).mpr
          rw [one_mul]
          exact_mod_cast h.1.2.2.2
        · rw [mul_zero]
          split <;> norm_num
      _ ≤ (L.card : ℝ) := by
        rw [Finset.sum_boole]
        exact_mod_cast Finset.card_le_card (show T.filter (· ∈ L) ⊆ L from
          fun _ h ↦ (Finset.mem_filter.mp h).2)
  · rename_i hy
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro u _
    unfold Transition.weight
    split
    · rename_i h
      exact (hy (mem_pairSamples.mpr ⟨A.live_hit h.1.2.1, A.live_hit h.1.2.2.1⟩)).elim
    · rw [mul_zero]

/-- The bound on the actual transition (10) for any subfamily of one slope. -/
theorem transition_on_slope (hS : FamilyInDegree D A.S) (hi : Set.InjOn A.idx (A.S : Set F[X]))
    (hf : f ∈ A.S) (hg : g ∈ A.S)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    (he : max a.natDegree b.natDegree = e) (hl : ∀ u ∈ T, OnSlope k f g a b e u) :
    (A.m : ℝ) * (∑ u ∈ T, A.P f g u) ≤ 2 * (k : ℝ) := by
  classical
  by_cases hfar : Transition.far k f g
  · obtain ⟨hf0, hDf⟩ := hS f hf
    obtain ⟨hg0, hDg⟩ := hS g hg
    have h2 := hfar.2.le
    have hs : Transition.scale F D k * (pairHits D k f g : ℝ) = 1 := by
      have h := Transition.scaled_pair hf0 hDf hg0 hDg (show k ≤ pairHeight f g by omega)
      rw [Finset.sum_boole] at h
      rw [pairHits, Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact h
    have hbound := one_slope_bound hS hi hf0 hDf hg0 hDg h2 ha hb hab he
    unfold Transition.P
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
    calc
      _ ≤ Transition.scale F D k *
          ∑ y : CoeffSpace F (D + k), (if y ∈ pairSamples D k f g then
            ((liveSlope D k A.S A.idx f g a b e y).card : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ weight_indicator_le A hl y)
          Transition.scale_pos.le
      _ ≤ Transition.scale F D k * (2 * (k : ℝ) * (pairHits D k f g : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ Transition.scale_pos.le
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact_mod_cast hbound
      _ = 2 * (k : ℝ) := by rw [mul_left_comm, hs, mul_one]
  · simp [Transition.P, Transition.weight, Transition.active, hfar]

end TransitionBound

end FunctionFieldLRC.Quadratic.Slope

