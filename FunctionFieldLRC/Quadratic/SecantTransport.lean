import FunctionFieldLRC.Quadratic.SecantSlopes
import FunctionFieldLRC.LinearProjection

/-!
# Short lines survive transport to the model

A relation with scalar coefficients lifts through any positive
preservation window. Thus long secants in the image are accounted
for by long secants of the original cover. Discarding these, nearby
pairs, and pairs sharing a small prime leaves two fifths of all
ordered pairs in the model.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] {D d k n L : ℕ} {S I E : Finset F[X]}
    {τ : F[X] → F[X]} {f g u : F[X]}

theorem Preserves.scalar_triple (hp : Preserves n I τ) (hn : 0 < n)
    (hf : f ∈ I) (hg : g ∈ I) (hu : u ∈ I) {a c : F}
    (he : τ f - a • τ g = c • τ u) : f - a • g = c • u := by
  have h := hp 3 ![f, g, u] ![1, -C a, -C c] (by
    intro i
    fin_cases i <;> simp [hf, hg, hu]) (by
    intro i
    apply mem_degreeLT.mpr
    apply degree_le_natDegree.trans_lt
    apply WithBot.coe_lt_coe.mpr
    fin_cases i <;> simp [hn])
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, mul_neg] at h
  rw [smul_eq_C_mul, smul_eq_C_mul, mul_comm (C a), mul_comm (C c)] at he ⊢
  rw [← sub_eq_zero, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
  apply h.mp
  simpa only [sub_eq_add_neg, add_assoc] using sub_eq_zero.mpr he

variable [Fintype F]

open Classical in
theorem Preserves.pull_slopes (hp : Preserves n I τ) (hn : 0 < n) (hI : I ⊆ S)
    (hf : f ∈ I) (hg : g ∈ I) :
    slopes (I.image τ) (τ f) (τ g) ⊆ slopes S f g := by
  intro a ha
  obtain ⟨hne,ha0,w,hw,c,hc,he⟩ := mem_slopes.mp ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
  exact mem_slopes.mpr ⟨ne_of_apply_ne τ hne, ha0, u, hI hu, c, hc,
    hp.scalar_triple hn hf hg hu he⟩


open Classical in
theorem Preserves.pull_long (hp : Preserves n I τ) (hn : 0 < n) (hI : I ⊆ S) (L : ℕ) :
    (((I.image τ) ×ˢ (I.image τ)).filter (fun z =>
      L ≤ (slopes (I.image τ) z.1 z.2).card)).card ≤
      ((S ×ˢ S).filter (fun z => L ≤ (slopes S z.1 z.2).card)).card := by
  refine le_trans ?_ (Finset.card_image_le (f := fun z : F[X] × F[X] => (τ z.1, τ z.2)))
  refine Finset.card_le_card ?_
  rintro ⟨x, y⟩ h
  obtain ⟨hm,hl⟩ := Finset.mem_filter.mp h
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  obtain ⟨f,hf,ex⟩ := Finset.mem_image.mp hx
  obtain ⟨g,hg,ey⟩ := Finset.mem_image.mp hy
  change τ f = x at ex
  change τ g = y at ey
  subst x y
  exact Finset.mem_image.mpr ⟨(f, g), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hI hf, hI hg⟩, hl.trans
      (Finset.card_le_card (hp.pull_slopes hn hI hf hg))⟩, rfl⟩

def shortEdge (L d k : ℕ) (E : Finset F[X]) (f g : F[X]) : Prop :=
  cleanEdge d k f g ∧ (slopes E f g).card < 32 * L

open Classical in
def shortEdges (L d k : ℕ) (E : Finset F[X]) : Prop :=
  2 * E.card ^ 2 ≤ 5 * ((E ×ˢ E).filter (fun z => shortEdge L d k E z.1 z.2)).card

open Classical in
def shortCore (L d k : ℕ) (E : Finset F[X]) : Prop :=
  ∃ C ⊆ E, C.Nonempty ∧ ∀ x ∈ C, E.card ≤ 10 * (C.filter (shortEdge L d k E x)).card

variable {N : ℕ}

open Classical in
private theorem image_close (h : Screened d k N E) (hq : 10 ^ 40 ≤ Fintype.card F) :
    100 * ((E ×ˢ E).filter (fun z => pairHeight z.1 z.2 ≤ 3 * k)).card ≤ E.card ^ 2 := by
  classical
  have hs := near_full_size h.near (by omega)
  have hr (f) (hf : f ∈ E) : 100 * (E.filter (fun g => pairHeight f g ≤ 3 * k)).card ≤
      E.card := by
    have hm := (Nat.mul_le_mul_right _ (by omega : 200 ≤ Fintype.card F / 1000)).trans
      (h.balls f hf).le
    refine le_trans (Nat.mul_le_mul_left 100 (Finset.card_le_card
      (show E.filter (fun g => pairHeight f g ≤ 3 * k) ⊆
        E.filter (fun g => pairHeight f g ≤ 2048 * k) from ?_))) ?_
    · intro g hg
      obtain ⟨hg,hg'⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨hg, by omega⟩
    · omega
  have hsum := Finset.sum_le_sum hr
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, ← sq] at hsum
  simpa only [Finset.card_filter, Finset.sum_product] using hsum

private theorem short_density {α : Type*} {P A B C : Finset (α × α)} {U : Finset α} {H : ℕ}
    (hn : H ≤ N) (he : 99 * N ≤ 100 * U.card)
    (ha : 100 * A.card ≤ 52 * H ^ 2)
    (hb : 100 * B.card ≤ U.card ^ 2) (hc : 40 * C.card < N ^ 2)
    (h : ∀ z ∈ U ×ˢ U, z ∈ P ∨ z ∈ A ∨ z ∈ B ∨ z ∈ C) :
    2 * U.card ^ 2 ≤ 5 * P.card := by
  classical
  have hsub : U ×ˢ U ⊆ P ∪ (A ∪ (B ∪ C)) := by
    intro z hz
    simpa only [Finset.mem_union] using h z hz
  have hsize := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  rw [Finset.card_product, ← sq] at hsize
  have hs := Nat.pow_le_pow_left he 2
  rw [mul_pow, mul_pow] at hs
  have hu := Nat.pow_le_pow_left hn 2
  omega

open Classical in
theorem screened_short_edges (h : Screened d k N E) (hq : 10 ^ 40 ≤ Fintype.card F)
    (hn : Fintype.card F ^ k ≤ N) (hN : N ≤ projectiveThreshold (Fintype.card F) k)
    (hlong : 40 * ((E ×ˢ E).filter (fun z => 32 * L ≤ (slopes E z.1 z.2).card)).card <
      N ^ 2) : shortEdges L d k E := by
  classical
  have hprime := frequency_pairs h.near.degree hq hN h.rare h.quadratic
  unfold shortEdges
  apply short_density hn (near_full_size h.near (by omega)) hprime (image_close h hq) hlong
  intro z hz
  simp only [Finset.mem_filter, hz, true_and, shortEdge, cleanEdge]
  rw [lt_iff_not_ge]
  tauto

theorem shortEdge_symm (hf : f ≠ 0) (hg : g ≠ 0) (h : shortEdge L d k E f g) :
    shortEdge L d k E g f :=
  ⟨cleanEdge_symm hf hg h.1, by rw [slopes_card_comm]; exact h.2⟩

theorem short_core (hd : FamilyInDegree d E) (hne : 0 < E.card) (h : shortEdges L d k E) :
    shortCore L d k E := by
  classical
  unfold shortEdges at h
  unfold shortCore
  refine frequency_core (L := shortEdge L d k E) ?_ hne h
  exact fun _ hf _ hg => shortEdge_symm (hd _ hf).1 (hd _ hg).1

open Classical in
theorem secant_transport (h : DescentData k D d S) (hq : 10 ^ 40 ≤ Fintype.card F)
    (_hlin : 8200000000 * k ≤ Fintype.card F)
    (hlong : 40 * ((S ×ˢ S).filter (fun z =>
      32 * L ≤ (slopes S z.1 z.2).card)).card < S.card ^ 2) :
    ∃ (I : Finset F[X]) (τ : F[X] → F[X]), I ⊆ S ∧ Set.InjOn τ (I : Set F[X]) ∧
      Preserves (2048 * k + 1) I τ ∧ Screened d k S.card (I.image τ) ∧
      shortEdges L d k (I.image τ) ∧ shortCore L d k (I.image τ) := by
  classical
  obtain ⟨J,σ,hJ,hi,hp,hs⟩ := h.image
  have hl := (Nat.mul_le_mul_left 40 (hp.pull_long (by omega) hJ (32 * L))).trans_lt hlong
  have he := screened_short_edges hs hq h.original.large.le h.original.small.le hl
  refine ⟨J, σ, hJ, hi, hp, hs, he, short_core hs.near.degree ?_ he⟩
  have := near_full_size hs.near (by omega)
  have hh := h.original.large
  omega

end FunctionFieldLRC.Quadratic.LinearRange
