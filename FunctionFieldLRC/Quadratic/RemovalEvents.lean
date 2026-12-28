import FunctionFieldLRC.Quadratic.Pair
import FunctionFieldLRC.Compression.ModularTransform

/-!
# The common-centre events in ordered removal

For a list of witnesses near a fixed speed f, the simultaneous hit event is
the annihilator of one polynomial block. Its generator is the common gcd.
Its width is k plus the largest degree among f and the witnesses minus the
degree of this gcd. Retaining that largest degree includes the prime at
infinity when a homogeneous polynomial is dehomogenized.
-/

namespace FunctionFieldLRC.Quadratic.Removal

open Polynomial Module Rank Compression

attribute [local instance] coeffPolyGCD

variable {F : Type*} [Field F] {D k m n i j : ℕ} {f g u a b d : F[X]}

/-- This is the same affine gcd used in pairHeight. No normalization of
the nonzero scalar factor is needed. -/
noncomputable def center (f g : F[X]) : F[X] := GCDMonoid.gcd f g

theorem center_left (f g : F[X]) : center f g ∣ f := gcd_dvd_left _ _
theorem center_right (f g : F[X]) : center f g ∣ g := gcd_dvd_right _ _
theorem dvd_center : d ∣ center f g ↔ d ∣ f ∧ d ∣ g :=
  ⟨fun h ↦ ⟨h.trans (center_left _ _), h.trans (center_right _ _)⟩,
    fun h ↦ dvd_gcd h.1 h.2⟩

theorem center_ne (hf : f ≠ 0) (g : F[X]) : center f g ≠ 0 := gcd_ne_zero_of_left hf

private theorem mem_short {p : F[X]} (hp : p ≠ 0) :
    p ∈ degreeLT F n ↔ p.natDegree < n := by
  rw [mem_degreeLT, degree_eq_natDegree hp]
  exact WithBot.coe_lt_coe

private theorem product_bound {p q : F[X]} (hp : p.natDegree + n ≤ m)
    (hq : q ∈ degreeLT F n) : p * q ∈ degreeLT F m := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hq0 : q = 0
  · simp [hq0]
  rw [mem_short (mul_ne_zero hp0 hq0), natDegree_mul hp0 hq0]
  rw [mem_short hq0] at hq
  omega

private theorem block_le (hn : a.natDegree + n ≤ m) :
    polynomialBlock n (d * a) ≤ polynomialBlock m d := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := mem_polynomialBlock.mp hp
  exact mem_polynomialBlock.mpr ⟨_, product_bound hn hr, (mul_assoc _ _ _).symm⟩

private instance finiteBlock (n : ℕ) (p : F[X]) :
    FiniteDimensional F (polynomialBlock n p) := by
  unfold polynomialBlock
  infer_instance

private theorem inf_bound (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b) :
    polynomialBlock n (d * a) ⊓ polynomialBlock m (d * b) ≤
      polynomialBlock (min (n - b.natDegree) (m - a.natDegree)) (d * a * b) := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := mem_polynomialBlock.mp hp.1
  obtain ⟨s, hs, he⟩ := mem_polynomialBlock.mp hp.2
  have he' : b * s = a * r := by
    apply mul_left_cancel₀ hd
    rwa [← mul_assoc, ← mul_assoc]
  have hbr : b ∣ r := hab.symm.dvd_of_dvd_mul_left (by rw [← he']; exact dvd_mul_right _ _)
  obtain ⟨t, rfl⟩ := hbr
  have hst : s = a * t := mul_left_cancel₀ hb (he'.trans (mul_left_comm a b t))
  subst s
  refine mem_polynomialBlock.mpr ⟨t, ?_, mul_assoc _ _ _⟩
  by_cases ht : t = 0
  · simp [ht]
  rw [mem_short (mul_ne_zero hb ht), natDegree_mul hb ht] at hr
  rw [mem_short (mul_ne_zero ha ht), natDegree_mul ha ht] at hs
  rw [mem_short ht]
  omega

/-- Two blocks of possibly different lengths. Equality at the endpoint
is included, even if the intersection is zero. -/
theorem block_sum (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    (hbn : b.natDegree ≤ n) (ham : a.natDegree ≤ m) :
    polynomialBlock n (d * a) ⊔ polynomialBlock m (d * b) =
      polynomialBlock (max (n + a.natDegree) (m + b.natDegree)) d := by
  apply Submodule.eq_of_le_of_finrank_le (sup_le (block_le (by omega)) (block_le (by omega)))
  have hi := Submodule.finrank_mono (inf_bound (n := n) (m := m) hd ha hb hab)
  rw [finrank_polynomialBlock (mul_ne_zero (mul_ne_zero hd ha) hb)] at hi
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    (polynomialBlock n (d * a)) (polynomialBlock m (d * b))
  rw [finrank_polynomialBlock (mul_ne_zero hd ha),
    finrank_polynomialBlock (mul_ne_zero hd hb)] at hs
  rw [finrank_polynomialBlock hd]
  omega

theorem height_add_center (hf : f ≠ 0) (hg : g ≠ 0) :
    pairHeight f g + (center f g).natDegree = max f.natDegree g.natDegree := by
  have hd := center_ne hf g
  have h₁ := congrArg natDegree (EuclideanDomain.mul_div_cancel' hd (center_left f g))
  have h₂ := congrArg natDegree (EuclideanDomain.mul_div_cancel' hd (center_right f g))
  have ha : f / center f g ≠ 0 := left_div_gcd_ne_zero hf
  rw [natDegree_mul hd ha] at h₁
  have hb : g / center f g ≠ 0 := right_div_gcd_ne_zero hg
  rw [natDegree_mul hd hb] at h₂
  change max (f / center f g).natDegree (g / center f g).natDegree + _ = _
  omega

/-- The identity used in cleaning an earlier witness of height at most k. -/
theorem near_block_sum (hf : f ≠ 0) (hg : g ≠ 0) (hnear : pairHeight f g ≤ k) :
    polynomialBlock k f ⊔ polynomialBlock k g =
      polynomialBlock (k + pairHeight f g) (center f g) := by
  have hd := center_ne hf g
  have ha : f / center f g ≠ 0 := left_div_gcd_ne_zero hf
  have hb : g / center f g ≠ 0 := right_div_gcd_ne_zero hg
  have h := block_sum hd ha hb (isCoprime_div_gcd_div_gcd hg)
    ((le_max_right _ _).trans hnear) ((le_max_left _ _).trans hnear)
  rw [EuclideanDomain.mul_div_cancel' hd (center_left _ _),
      EuclideanDomain.mul_div_cancel' hd (center_right _ _), Nat.add_max_add_left] at h
  exact h

/-- Associated generators give the very same polynomial block. -/
theorem block_associated (hf : f ≠ 0) (hg : g ≠ 0) (h : Associated f g) (n : ℕ) :
    polynomialBlock n f = polynomialBlock n g := by
  obtain ⟨a, ha⟩ := h.dvd
  have ha0 : a ≠ 0 := (mul_ne_zero_iff.mp (ha ▸ hg : f * a ≠ 0)).2
  have hdeg := natDegree_le_of_dvd h.symm.dvd hf
  rw [ha, natDegree_mul hf ha0] at hdeg
  apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
  · rw [ha]
    exact block_le (by omega)
  · rw [finrank_polynomialBlock hg, finrank_polynomialBlock hf]

/-- The annihilator event on the actual coefficient sample space. -/
def event (p : F[X]) (r : ℕ) (x : CoeffSpace F n) : Prop :=
  kills ((polynomialBlock r p).map (coeffVectorLinear n)) x

theorem event_iff (p : F[X]) (r : ℕ) (x : CoeffSpace F n) :
    event p r x ↔ ∀ z ∈ degreeLT F r, coeffPairing x (coeffVector n (p * z)) = 0 := by
  rw [event, kills, Submodule.mem_dualAnnihilator]
  constructor
  · intro h z hz
    exact h _ ⟨_, mem_polynomialBlock.mpr ⟨z, hz, rfl⟩, rfl⟩
  · rintro h _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hy
    exact h z hz

theorem event_iff_inKernel (hf : f ≠ 0) (hD : f.natDegree ≤ D) (x : CoeffSpace F (D + k)) :
    event f k x ↔ InKernel D k f x := by
  have hcomp : (coeffVectorLinear (F := F) (D + k)).comp
      (coefficientPolynomialLinear (D + k)) = LinearMap.id := by
    exact LinearMap.ext fun z ↦ coeffVector_coefficientPolynomialLinear (D + k) z
  rw [event, ← map_shiftBlock hf hD, ← Submodule.map_comp, hcomp,
    Submodule.map_id, inKernel_iff_kills]

theorem event_sum {p : F[X]} {r : ℕ} (h : polynomialBlock i f ⊔ polynomialBlock j g =
    polynomialBlock r p) (x : CoeffSpace F n) :
    (event f i x ∧ event g j x) ↔ event p r x := by
  rw [event, event, event, ← h, Submodule.map_sup, kills_sup]

theorem removed_iff (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0)
    (hDg : g.natDegree ≤ D) (hnear : pairHeight f g ≤ k) (x : CoeffSpace F (D + k)) :
    (InKernel D k f x ∧ InKernel D k g x) ↔
      event (center f g) (k + pairHeight f g) x := by
  rw [← event_iff_inKernel hf hDf, ← event_iff_inKernel hg hDg]
  exact event_sum (near_block_sum hf hg hnear) x

/-- A single witness suffices for each centre up to associates and each
height. Both pieces of information matter at the prime at infinity. -/
theorem removed_congr (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0)
    (hDg : g.natDegree ≤ D) (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hnear : pairHeight f g ≤ k) (hassoc : Associated (center f g) (center f u))
    (hht : pairHeight f g = pairHeight f u) (x : CoeffSpace F (D + k)) :
    (InKernel D k f x ∧ InKernel D k g x) ↔ (InKernel D k f x ∧ InKernel D k u x) := by
  rw [removed_iff hf hDf hg hDg hnear, removed_iff hf hDf hu hDu (hht ▸ hnear),
    hht, event, event, block_associated (center_ne hf _) (center_ne hf _) hassoc]

/-- The degree cost of merging two divisors of f. -/
theorem quotient_dvd (ha : a ≠ 0) (hb : b ≠ 0) (hfa : a ∣ f) (hfb : b ∣ f) :
    a / center a b ∣ f / b ∧ b / center a b ∣ f / a := by
  let d := center a b
  have hd : d ≠ 0 := center_ne ha _
  have ha' : d * (a / d) = a := EuclideanDomain.mul_div_cancel' hd (center_left _ _)
  have hb' : d * (b / d) = b := EuclideanDomain.mul_div_cancel' hd (center_right _ _)
  have hcop : IsCoprime (a / d) (b / d) := isCoprime_div_gcd_div_gcd hb
  constructor
  · apply hcop.dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left hd).mp
    rwa [ha', ← mul_assoc, hb', EuclideanDomain.mul_div_cancel' hb hfb]
  · apply hcop.symm.dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left hd).mp
    rwa [hb', ← mul_assoc, ha', EuclideanDomain.mul_div_cancel' ha hfa]

private theorem quotient_ne (hf : f ≠ 0) (ha : a ≠ 0) (hfa : a ∣ f) : f / a ≠ 0 := by
  intro hz
  have h := EuclideanDomain.mul_div_cancel' ha hfa
  rw [hz, mul_zero] at h
  exact hf h.symm

private theorem degree_quot (hf : f ≠ 0) (ha : a ≠ 0) (hfa : a ∣ f) :
    a.natDegree + (f / a).natDegree = f.natDegree := by
  rw [← natDegree_mul ha (quotient_ne hf ha hfa), EuclideanDomain.mul_div_cancel' ha hfa]

/-- Combining centres a and b replaces them by their gcd, and takes
the larger of their two original upper degree bounds. -/
theorem merge_blocks (hf : f ≠ 0) (hfa : a ∣ f) (hfb : b ∣ f)
    (hm : f.natDegree ≤ m) (hn : f.natDegree ≤ n) (k : ℕ) :
    polynomialBlock (k + (m - a.natDegree)) a ⊔ polynomialBlock (k + (n - b.natDegree)) b =
      polynomialBlock (k + (max m n - (center a b).natDegree)) (center a b) := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hf hfa
  have hb : b ≠ 0 := ne_zero_of_dvd_ne_zero hf hfb
  have hd := center_ne ha b
  have ha' := quotient_ne ha hd (center_left a b)
  have hb' := quotient_ne hb hd (center_right a b)
  obtain ⟨h₁, h₂⟩ := quotient_dvd ha hb hfa hfb
  have hi := natDegree_le_of_dvd h₁ (quotient_ne hf hb hfb)
  have hj := natDegree_le_of_dvd h₂ (quotient_ne hf ha hfa)
  have hda := degree_quot ha hd (center_left a b)
  have hdb := degree_quot hb hd (center_right a b)
  have hga := degree_quot hf ha hfa
  have hgb := degree_quot hf hb hfb
  have h := block_sum (n := k + (m - a.natDegree)) (m := k + (n - b.natDegree))
    hd ha' hb' (isCoprime_div_gcd_div_gcd hb) (by omega) (by omega)
  rw [EuclideanDomain.mul_div_cancel' hd (center_left a b),
    EuclideanDomain.mul_div_cancel' hd (center_right a b)] at h
  rw [h]
  congr 1
  omega

/-- A simultaneous removal by two witnesses has this single annihilator.
In the homogeneous notation its additional rank is the lcm degree. -/
theorem two_removals (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0)
    (hDg : g.natDegree ≤ D) (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hgk : pairHeight f g ≤ k) (huk : pairHeight f u ≤ k)
    (x : CoeffSpace F (D + k)) :
    ((InKernel D k f x ∧ InKernel D k g x) ∧ (InKernel D k f x ∧ InKernel D k u x)) ↔
      event (center (center f g) (center f u))
        (k + (max (max f.natDegree g.natDegree) (max f.natDegree u.natDegree) -
          (center (center f g) (center f u)).natDegree)) x := by
  have h₁ := height_add_center hf hg
  have h₂ := height_add_center hf hu
  rw [removed_iff hf hDf hg hDg hgk, removed_iff hf hDf hu hDu huk,
    show pairHeight f g = max f.natDegree g.natDegree - (center f g).natDegree by omega,
    show pairHeight f u = max f.natDegree u.natDegree - (center f u).natDegree by omega]
  exact event_sum (merge_blocks hf (center_left f g) (center_left f u)
    (le_max_left _ _) (le_max_left _ _) k) x

/-- A common divisor of f and a list of witnesses, allowing repetitions. -/
noncomputable def common (f : F[X]) : List F[X] → F[X]
  | [] => f
  | g :: L => center (center f g) (common f L)

def peak (f : F[X]) : List F[X] → ℕ
  | [] => f.natDegree
  | g :: L => max (max f.natDegree g.natDegree) (peak f L)

noncomputable def loss (f : F[X]) (L : List F[X]) : ℕ :=
  peak f L - (common f L).natDegree

variable {L : List F[X]}

theorem dvd_common : d ∣ common f L ↔ d ∣ f ∧ ∀ g ∈ L, d ∣ g := by
  induction L with
  | nil => simp [common]
  | cons g L ih =>
    simp only [common, dvd_center, ih, List.forall_mem_cons]
    tauto

theorem common_dvd (f : F[X]) (L : List F[X]) : common f L ∣ f :=
  (dvd_common.mp (dvd_refl _)).1

theorem le_peak (f : F[X]) (L : List F[X]) : f.natDegree ≤ peak f L := by
  cases L with
  | nil => exact le_rfl
  | cons g L => exact (le_max_left _ _).trans (le_max_left _ _)

theorem peak_le_iff : peak f L ≤ D ↔ f.natDegree ≤ D ∧ ∀ g ∈ L, g.natDegree ≤ D := by
  induction L with
  | nil => simp [peak]
  | cons g L ih =>
    simp only [peak, max_le_iff, ih, List.forall_mem_cons]
    tauto

/-- The affine lcm degree and the largest infinity multiplicity add up
to the homogeneous lcm degree. -/
theorem loss_eq (hf : f ≠ 0) (L : List F[X]) :
    loss f L = (f / common f L).natDegree + (peak f L - f.natDegree) := by
  have hd := common_dvd f L
  have hq := degree_quot hf (ne_zero_of_dvd_ne_zero hf hd) hd
  have hp := le_peak f L
  unfold loss
  omega

/-- All the removal tests at one centre combine into a single event,
with no pairwise independence assumption. -/
theorem all_removals (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hL : ∀ g ∈ L, g ≠ 0 ∧ g.natDegree ≤ D ∧ pairHeight f g ≤ k)
    (x : CoeffSpace F (D + k)) :
    (InKernel D k f x ∧ ∀ g ∈ L, InKernel D k g x) ↔
      event (common f L) (k + loss f L) x := by
  induction L with
  | nil => simp [common, loss, peak, event_iff_inKernel hf hDf]
  | cons g L ih =>
    obtain ⟨hg, hDg, hnear⟩ := hL g List.mem_cons_self
    have hL' : ∀ p ∈ L, p ≠ 0 ∧ p.natDegree ≤ D ∧ pairHeight f p ≤ k :=
      fun p hp ↦ hL p (List.mem_cons_of_mem _ hp)
    have h := height_add_center hf hg
    rw [List.forall_mem_cons, show InKernel D k f x ∧ InKernel D k g x ∧
      (∀ p ∈ L, InKernel D k p x) ↔
      (InKernel D k f x ∧ InKernel D k g x) ∧ (InKernel D k f x ∧ ∀ p ∈ L, InKernel D k p x)
      by tauto, removed_iff hf hDf hg hDg hnear, ih hL',
      show pairHeight f g = max f.natDegree g.natDegree - (center f g).natDegree by omega]
    exact event_sum (merge_blocks hf (center_left f g) (common_dvd f L)
      (le_max_left _ _) (le_peak f L) k) x

/-- Scalar multiples commute with taking a common divisor, up to
associates. Only the divisibility test is needed. -/
theorem dvd_center_mul {r : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    d ∣ center a b * r ↔ d ∣ a * r ∧ d ∣ b * r := by
  constructor
  · exact fun h ↦ ⟨h.trans (mul_dvd_mul (center_left _ _) dvd_rfl),
      h.trans (mul_dvd_mul (center_right _ _) dvd_rfl)⟩
  · rintro ⟨h₁, h₂⟩
    have hc := center_ne ha b
    obtain ⟨p, q, he⟩ : IsCoprime (a / center a b) (b / center a b) :=
      isCoprime_div_gcd_div_gcd hb
    have h : center a b * r = p * (a * r) + q * (b * r) := by
      calc
        _ = (p * (a / center a b) + q * (b / center a b)) * (center a b * r) := by
          rw [he, one_mul]
        _ = p * (center a b * (a / center a b) * r) +
              q * (center a b * (b / center a b) * r) := by ring
        _ = _ := by rw [EuclideanDomain.mul_div_cancel' hc (center_left _ _),
          EuclideanDomain.mul_div_cancel' hc (center_right _ _)]
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right h₁ p) (dvd_mul_of_dvd_right h₂ q)

private theorem cofactor_dvd {r : F[X]} (hf : f ≠ 0) (hd : d ∣ f) :
    f / d ∣ r ↔ f ∣ d * r := by
  have hn := ne_zero_of_dvd_ne_zero hf hd
  rw [← mul_dvd_mul_iff_left hn, EuclideanDomain.mul_div_cancel' hn hd]

/-- The affine part has exactly the divisibility property of the least
common multiple of the individual reduced denominators. -/
theorem lcm_dvd {r : F[X]} (hf : f ≠ 0) (L : List F[X]) :
    f / common f L ∣ r ↔ ∀ g ∈ L, f / center f g ∣ r := by
  induction L with
  | nil =>
    rw [cofactor_dvd hf (common_dvd f _)]
    simp [common]
  | cons g L ih =>
    rw [List.forall_mem_cons, ← ih, cofactor_dvd hf (common_dvd f (g :: L)),
      cofactor_dvd hf (center_left f g), cofactor_dvd hf (common_dvd f L), common]
    exact dvd_center_mul (center_ne hf g) (ne_zero_of_dvd_ne_zero hf (common_dvd f L))

theorem infinity_le_iff (f : F[X]) (L : List F[X]) (m : ℕ) :
    peak f L - f.natDegree ≤ m ↔
      ∀ g ∈ L, max f.natDegree g.natDegree - f.natDegree ≤ m := by
  rw [Nat.sub_le_iff_le_add, peak_le_iff]
  simp only [Nat.sub_le_iff_le_add, max_le_iff, Nat.le_add_left, true_and]

/-- Divisibility of the affine part together with the valuation at infinity
is exactly divisibility of the homogeneous least common multiple. -/
theorem homogeneous_lcm {r : F[X]} (hf : f ≠ 0) (L : List F[X]) (m : ℕ) :
    (f / common f L ∣ r ∧ peak f L - f.natDegree ≤ m) ↔
      ∀ g ∈ L, f / center f g ∣ r ∧ max f.natDegree g.natDegree - f.natDegree ≤ m := by
  rw [lcm_dvd hf, infinity_le_iff]
  exact ⟨fun h g hg ↦ ⟨h.1 g hg, h.2 g hg⟩,
    fun h ↦ ⟨fun g hg ↦ (h g hg).1, fun g hg ↦ (h g hg).2⟩⟩

variable [Fintype F]

theorem event_card (hd : d ≠ 0) (hsize : d.natDegree + i ≤ n) :
    Nat.card {x : CoeffSpace F n // event d i x} = Fintype.card F ^ (n - i) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + i := ⟨n - i, by omega⟩
  have hd' : d.natDegree ≤ r := by omega
  rw [Nat.add_sub_cancel]
  exact (Nat.card_congr (Equiv.subtypeEquivRight (event_iff_inKernel hd hd'))).trans
    (inKernel_card hd hd')

/-- Conditional on the anchor hit, the intersection probability for any
list of near witnesses is q raised to minus the homogeneous lcm degree. -/
theorem intersection_count (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hL : ∀ g ∈ L, g ≠ 0 ∧ g.natDegree ≤ D ∧ pairHeight f g ≤ k) :
    Nat.card {x : CoeffSpace F (D + k) // InKernel D k f x ∧ ∀ g ∈ L, InKernel D k g x} *
      Fintype.card F ^ loss f L = Fintype.card F ^ D := by
  have hp : peak f L ≤ D := peak_le_iff.mpr ⟨hDf, fun g hg ↦ (hL g hg).2.1⟩
  have hd := common_dvd f L
  have hc : (common f L).natDegree ≤ peak f L :=
    (natDegree_le_of_dvd hd hf).trans (le_peak _ _)
  have hs : (common f L).natDegree + (k + loss f L) ≤ D + k := by unfold loss; omega
  rw [Nat.card_congr (Equiv.subtypeEquivRight (all_removals hf hDf hL)),
    event_card (ne_zero_of_dvd_ne_zero hf hd) hs, ← pow_add]
  congr 1
  omega

/-- Finite set form of the same conditional count. -/
theorem intersection_count_finset {J : Finset F[X]} (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hJ : ∀ g ∈ J, g ≠ 0 ∧ g.natDegree ≤ D ∧ pairHeight f g ≤ k) :
    Nat.card {x : CoeffSpace F (D + k) // InKernel D k f x ∧ ∀ g ∈ J, InKernel D k g x} *
      Fintype.card F ^ loss f J.toList = Fintype.card F ^ D := by
  simpa only [Finset.mem_toList] using
    (intersection_count (k := k) (L := J.toList) hf hDf (by simpa using hJ))

end FunctionFieldLRC.Quadratic.Removal

