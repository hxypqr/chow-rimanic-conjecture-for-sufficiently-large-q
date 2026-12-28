import FunctionFieldLRC.Quadratic.SecantClosure

/-!
# Approximate additive closure for stars of arbitrary density

Only the exceptional pairs and exceptional directions are counted against S.
For the two quotient tests we count the candidate pairs directly in C × C,
so that their costs are independent of the inverse density P.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
open Association Association.Law
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S I J : Finset F[X]}
    {x z f g : F[X]}

variable {L M : ℕ} {C E : Finset F[X]} {o w : F[X]}

private theorem secant_ledger_any {M C N A E B P W W₁ W₂ W₃ W₄ : ℕ}
    (hp : 1 ≤ P) (hN : N ≤ 200 * P * C) (hA : M * C ≤ 2 * A)
    (hE : 10 ^ 15 * P ^ 2 * E ≤ N) (hB : 10 ^ 20 * P ^ 3 * B ≤ N ^ 2)
    (hW : W ≤ W₁ + W₂ + W₃ + W₄)
    (h₁ : W₁ ≤ B * (2 * M) ^ 2)
    (h₂ : 10 ^ 12 * W₂ ≤ C ^ 2 * (2 * M) ^ 2)
    (h₃ : W₃ ≤ (B + N * E) * (2 * M) * (4 * M))
    (h₄ : 10 ^ 12 * W₄ ≤ C ^ 2 * (2 * M) * (4 * M)) :
    10000 * W ≤ A ^ 2 := by
  have hsize : N ^ 2 ≤ P ^ 2 * (40000 * C ^ 2) :=
    (Nat.pow_le_pow_left hN 2).trans_eq (by ring)
  have hb : 10 ^ 20 * B ≤ 40000 * C ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < P ^ 2 by positivity)
    calc
      _ = 10 ^ 20 * P ^ 2 * B := by ring
      _ ≤ 10 ^ 20 * P ^ 3 * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hp (by decide)))
      _ ≤ _ := hB.trans hsize
  have he : 10 ^ 15 * (N * E) ≤ 40000 * C ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < P ^ 2 by positivity)
    calc
      _ = N * (10 ^ 15 * P ^ 2 * E) := by ring
      _ ≤ N * N := Nat.mul_le_mul_left _ hE
      _ ≤ _ := by rw [← sq]; exact hsize
  have hu := Nat.pow_le_pow_left hA 2
  have hb' := Nat.mul_le_mul_right (M ^ 2) hb
  have he' := Nat.mul_le_mul_right (M ^ 2) he
  linarith only [hu, hb', he', hW, h₁, h₂, h₃, h₄, Nat.zero_le (M ^ 2 * C ^ 2)]

private theorem family_cost_any {α β : Type*} [DecidableEq β] {U : Finset α}
    (A : α → Finset β) {c m n : ℕ} (hu : U.card ≤ n)
    (hb : ∀ i ∈ U, c * (A i).card ≤ m) : c * (U.biUnion A).card ≤ n * m := by
  refine (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_card_nsmul U _ m hb).trans (Nat.mul_le_mul_right _ hu)

open Classical in
private theorem cost_four_any {α : Type*} (W A B C D : Finset α)
    (h : ∀ x ∈ W, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) :
    W.card ≤ A.card + B.card + C.card + D.card := by
  have he : W ⊆ A ∪ B ∪ C ∪ D := fun x hx => by
    simp only [Finset.mem_union]
    have := h x hx
    tauto
  have hh (U V : Finset α) := Finset.card_union_le U V
  exact (Finset.card_le_card he).trans ((hh _ _).trans
    (Nat.add_le_add_right ((hh _ _).trans
      (Nat.add_le_add_right (hh _ _) _)) _))

open Classical in
theorem star_close_any {P : ℕ} (hp : 1 ≤ P) (hm : ∀ f ∈ S, f.Monic) (hL : 10 ^ 48 ≤ L)
    (hM : 32 * L ≤ M) (hC : C ⊆ S) (hn : S.card ≤ 200 * P * C.card)
    (ht : ∀ f ∈ C, M ≤ 2 * (slopes S o f).card ∧ (slopes S o f).card ≤ 2 * M)
    (hE : 10 ^ 15 * P ^ 2 * E.card ≤ S.card)
    (he : ∀ f ∈ S, 2 * L ≤ (slopes S o f).card → f ∉ C → f ∈ E)
    (hb : 10 ^ 20 * P ^ 3 * ((S ×ˢ S).filter fun z => triBad (ratioBad L S) o z.1 z.2).card ≤
      S.card ^ 2) :
    M * C.card ≤ 2 * (star S C o).card ∧
    10000 * (((star S C o) ×ˢ (star S C o)).filter
      fun z => z.1 - z.2 ∉ star S C o).card ≤ (star S C o).card ^ 2 := by
  classical
  let A := star S C o
  have hA : M * C.card ≤ 2 * A.card := by
    unfold A
    rw [star_card hm hC, Finset.mul_sum]
    simpa only [Finset.sum_const, smul_eq_mul, mul_comm C.card] using
      Finset.sum_le_sum (s := C) (fun f hf => (ht f hf).1)
  refine ⟨hA, ?_⟩
  let B := triBad (ratioBad L S) o
  let H := (S ×ˢ S).filter fun z => B z.1 z.2
  let U := (C ×ˢ C).filter fun z => B z.1 z.2
  let V := (C ×ˢ C).filter fun z => ¬ B z.1 z.2
  let R := (C ×ˢ S).filter fun z => (slopes S z.1 z.2).card ≤ 4 * M ∧
    (B z.1 z.2 ∨ z.2 ∈ E)
  let T := (C ×ˢ C).filter fun z => L ≤ (slopes S z.1 z.2).card ∧
    (slopes S z.1 z.2).card ≤ 4 * M ∧ ¬ B z.1 z.2
  let W₁ := U.biUnion fun z => starBox S o z.1 z.2
  let W₂ := V.biUnion fun z => starBoxMiss S o z.1 z.2
  let W₃ := R.biUnion fun z => turned S o z.1 z.2
  let W₄ := T.biUnion fun z => turnedMiss S o z.1 z.2
  have hlen (f) (hf : f ∈ C) : 2 * L ≤ (slopes S o f).card := by
    have := (ht f hf).1
    omega
  have hw : ((A ×ˢ A).filter fun z => z.1 - z.2 ∉ A).card ≤
      W₁.card + W₂.card + W₃.card + W₄.card := by
    apply cost_four_any
    intro z hz
    obtain ⟨hz,hout⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨f,g⟩, hfg, hz⟩ := Finset.mem_biUnion.mp (star_product S C o hz)
    obtain ⟨hf,hg⟩ := Finset.mem_product.mp hfg
    by_cases h : B f g
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨(f,g), Finset.mem_filter.mpr ⟨hfg,h⟩, hz⟩)
    right
    change z ∈ starBox S o f g at hz
    rcases starBox_cases hm (hC hf) (hC hg) hz with hmiss | ⟨w,hw,heq,hu⟩
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨(f,g), Finset.mem_filter.mpr ⟨hfg,h⟩, hmiss⟩)
    right
    obtain ⟨_,_,hlo,hhi⟩ := tri_good (by omega) h (hlen f hf) (hlen g hg)
    have hh : 2 * L ≤ (slopes S f w).card ∧ (slopes S f w).card ≤ 4 * M := by
      rw [heq]
      obtain ⟨h₁,h₂⟩ := ht f hf
      constructor
      · have ha : 2 * (2 * L) ≤ (slopes S o f).card :=
          Nat.le_of_mul_le_mul_left (le_trans (by omega) h₁) (by decide : 0 < 2)
        exact Nat.le_of_mul_le_mul_left (ha.trans hlo) (by decide : 0 < 2)
      · exact hhi.trans ((Nat.mul_le_mul_left 2 h₂).trans (by omega))
    by_cases h' : B f w ∨ w ∈ E
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨(f,w), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hf,hw⟩,hh.2,h'⟩,hu⟩)
    have hnb := fun hb : B f w => h' (Or.inl hb)
    have hnw : ¬ ratioBad L S f o w := fun he => hnb (.inr (.inr (.inl he)))
    have hlw : L ≤ (slopes S w f).card := by rw [slopes_card_comm]; omega
    have hcomp := (ratio_good (by omega) hnw (by have := hlen f hf; omega) hlw).1
    have hwC : w ∈ C := by
      by_contra hbad
      have := ht f hf
      exact h' (.inr (he _ hw (by omega) hbad))
    exact Or.inr (Finset.mem_biUnion.mpr ⟨(f,w), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hf,hwC⟩,by change L ≤ (slopes S f w).card; omega,
        hh.2,hnb⟩, (turned_cases hwC hu).resolve_right hout⟩)
  have huu : U ⊆ H := Finset.filter_subset_filter _ (Finset.product_subset_product hC hC)
  have hvv : (C ×ˢ C).card ≤ C.card ^ 2 := by rw [Finset.card_product, sq]
  have hrr : R.card ≤ H.card + S.card * E.card := by
    rw [← Finset.card_product]
    refine (Finset.card_le_card (t := H ∪ S ×ˢ E) ?_).trans (Finset.card_union_le ..)
    intro z hz
    obtain ⟨hz,_,hz'⟩ := Finset.mem_filter.mp hz
    obtain ⟨hf,hg⟩ := Finset.mem_product.mp hz
    apply Finset.mem_union.mpr
    exact hz'.imp (fun h => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC hf,hg⟩,h⟩)
      (fun h => Finset.mem_product.mpr ⟨hC hf,h⟩)
  refine secant_ledger_any hp hn hA hE hb hw ?_ ?_ ?_ ?_
  · rw [← one_mul W₁.card]
    refine family_cost_any _ (Finset.card_le_card huu) ?_
    rintro ⟨f,g⟩ hz
    obtain ⟨hf,hg⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    rw [one_mul, sq]
    exact Finset.card_image_le.trans ((Finset.card_product ..).le.trans
      (Nat.mul_le_mul (ht f hf).2 (ht g hg).2))
  · refine family_cost_any _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans hvv) ?_
    rintro ⟨f,g⟩ hz
    obtain ⟨hz,h⟩ := Finset.mem_filter.mp hz
    obtain ⟨hf,hg⟩ := Finset.mem_product.mp hz
    have h1 : ¬ ratioBad L S o f g := fun hu => h (.inl hu)
    have hf' := hlen f hf
    have hg' := hlen g hg
    have hp := (ratio_good (by omega) h1 (by rw [slopes_card_comm]; omega)
      (by rw [slopes_card_comm]; omega)).2.2
    rw [slopes_card_comm S f o, slopes_card_comm S g o] at hp
    rw [sq]
    exact (Nat.mul_le_mul_left _ (starBoxMiss_card S o f g)).trans
      (hp.le.trans (Nat.mul_le_mul (ht f hf).2 (ht g hg).2))
  · rw [← one_mul W₃.card, mul_assoc]
    refine family_cost_any _ hrr ?_
    rintro ⟨f,w⟩ hz
    obtain ⟨hz,ht',_⟩ := Finset.mem_filter.mp hz
    obtain ⟨hf,_⟩ := Finset.mem_product.mp hz
    rw [one_mul]
    exact Finset.card_image_le.trans ((Finset.card_product ..).le.trans
      (Nat.mul_le_mul (ht f hf).2 ht'))
  · rw [mul_assoc]
    refine family_cost_any _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans hvv) ?_
    rintro ⟨f,w⟩ hz
    obtain ⟨hz,hlo,hhi,hh⟩ := Finset.mem_filter.mp hz
    obtain ⟨hf,_⟩ := Finset.mem_product.mp hz
    have h2 : ¬ ratioBad L S f o w := fun he => hh (.inr (.inr (.inl he)))
    have hp := (ratio_good (by omega) h2 (by have := hlen f hf; omega)
      (by rw [slopes_card_comm]; exact hlo)).2.2
    rw [slopes_card_comm S w f] at hp
    exact (Nat.mul_le_mul_left _ (turnedMiss_card S o f w)).trans
      (hp.le.trans (Nat.mul_le_mul (ht f hf).2 hhi))

end
end FunctionFieldLRC.Quadratic.LinearRange

