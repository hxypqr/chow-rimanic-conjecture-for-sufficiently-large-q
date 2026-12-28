import FunctionFieldLRC.Quadratic.PrimeSieve

/-!
# Minimal events inside each deletion class

The sieve discards a sample as soon as a single further prime can be
cancelled. The two height inequalities below control the extra cost
of intersecting two deletion events sharing the speed f.
-/

namespace FunctionFieldLRC.Quadratic.Removal

open Polynomial

variable {F : Type*} [Field F] {D n r s k : ℕ} {a b d p f g u : F[X]}

private theorem div_degree (ha : a ≠ 0) (hd : d ∣ a) :
    d.natDegree + (a / d).natDegree = a.natDegree ∧ a / d ≠ 0 := by
  have hd' := ne_zero_of_dvd_ne_zero ha hd
  have he := EuclideanDomain.mul_div_cancel' hd' hd
  have hn : a / d ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact ha he.symm
  exact ⟨by rw [← natDegree_mul hd' hn, he], hn⟩

/-- The part of the first centre removed by forming the gcd has degree
at most the degree lost from f at the second centre. -/
theorem center_delta (hf : f ≠ 0) (ha : a ∣ f) (hb : b ∣ f) :
    a.natDegree + b.natDegree ≤ (center a b).natDegree + f.natDegree := by
  have ha' := ne_zero_of_dvd_ne_zero hf ha
  have hb' := ne_zero_of_dvd_ne_zero hf hb
  have hqa := div_degree ha' (center_left a b)
  have hqb := div_degree hf hb
  have h := natDegree_le_of_dvd (quotient_dvd ha' hb' ha hb).1 hqb.2
  omega

noncomputable def jointHeight (f g u : F[X]) : ℕ :=
  max (max f.natDegree g.natDegree) (max f.natDegree u.natDegree) -
    (center (center f g) (center f u)).natDegree

theorem joint_bounds (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (hu : u ≠ 0) (hDu : u.natDegree ≤ D) :
    let d := center (center f g) (center f u)
    let t := jointHeight f g u
    (center f g).natDegree + pairHeight f g ≤ d.natDegree + t ∧
    (center f u).natDegree + pairHeight f u ≤ d.natDegree + t ∧
    d.natDegree + t ≤ D ∧ t ≤ pairHeight f g + pairHeight f u := by
  have h₁ := height_add_center hf hg
  have h₂ := height_add_center hf hu
  have h₃ := center_delta hf (center_left f g) (center_left f u)
  have h₄ := natDegree_le_of_dvd (center_left (center f g) (center f u)) (center_ne hf g)
  dsimp only [jointHeight]
  omega

variable [Fintype F]

noncomputable def primesAt (n r k : ℕ) (a : F[X]) : Finset F[X] := by
  classical
  exact (standardCover F k).filter (relevant n r k a)

theorem primesAt_spec : p ∈ primesAt n r k a ↔ relevant n r k a p := by
  classical
  rw [primesAt, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨(mem_standardCover F).mpr ⟨?_, ?_⟩, h⟩⟩
  · rcases h.1 with ⟨hm, _⟩ | ⟨_, h1⟩
    · exact hm
    · rw [h1]
      exact monic_one
  · exact (le_max_right _ _).trans h.2.1

noncomputable def trim (n r k : ℕ) (a : F[X]) : Finset (CoeffSpace F n) :=
  avoidAll (samples n r a) (refineEvent r a) (primesAt n r k a)

theorem trim_spec {x : CoeffSpace F n} :
    x ∈ trim n r k a ↔ event a r x ∧ ∀ p, relevant n r k a p → ¬refineEvent r a p x := by
  simp only [trim, avoidAll_spec, samples_spec, primesAt_spec]

theorem samples_card (ha : a ≠ 0) (hs : a.natDegree + r ≤ n) :
    (samples n r a).card = Fintype.card F ^ (n - r) := by
  classical
  rw [← event_card ha hs, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem sample_weight (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (hnear : pairHeight f g ≤ k) :
    Fintype.card F ^ (k - pairHeight f g) * Fintype.card F ^ D =
      (samples (D + k) (k + pairHeight f g) (center f g)).card * Fintype.card F ^ k := by
  have := height_add_center hf hg
  rw [samples_card (center_ne hf g) (by omega), ← pow_add, ← pow_add]
  congr 1
  omega

end FunctionFieldLRC.Quadratic.Removal
