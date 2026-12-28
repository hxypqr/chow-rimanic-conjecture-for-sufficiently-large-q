import FunctionFieldLRC.Quadratic.LabelGap
import FunctionFieldLRC.Quadratic.SingleWindow
import FunctionFieldLRC.Quadratic.PartialCount

/-!
# A near cover of quadratic degree for a linear field-size requirement

The small-singleton case uses a single simultaneous deletion-cost
truncation before checking all the prime-power layers. The other case
needs only one generator and can use the coarse window directly.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

variable [Fintype F]

theorem sharp_model (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 6 ^ 16 ≤ Fintype.card F) (hlin : 100000000 * k ≤ Fintype.card F) :
    ∃ d ≤ 2000000 * k ^ 2, Model k (2048 * k + 1) d 32 S := by
  classical
  by_cases hs : smallSingletons k S
  case neg => exact single_window hk hc hN (by omega) hs
  obtain ⟨v, hv, hvs, hm⟩ := linear_window_capture hk hc hN hq (by omega)
  let a := 4097 * k
  let R := 1000 * a
  let L := 104 * a + 2048 * k
  let U := excluded a S v
  have hU : U ⊆ S := fun _ h => (excluded_spec.mp h).1
  have he := wide_enlarge_of_bound (M := a) (by omega) hc hN (by omega) hm
    (by unfold a; omega)
  rw [Finset.card_sdiff_of_subset hU] at he
  obtain ⟨idx, hidx⟩ := exists_numbering S
  obtain ⟨V, M, hVU, hsize, hM, hgood, hrare⟩ :=
    cheap_core (by omega) hc hN (by omega) idx hU he
  have hV := hVU.trans hU
  obtain ⟨ι, fi, b, w, B, _, _, hi, hw, _, hr⟩ := seedBlocks_of_tuple hc.1 hvs L a
  obtain ⟨e, E, A, hr'⟩ := reduced_labels hVU hr
  have hgap := fun P (hP : Irreducible P) =>
    label_gap (by omega) hc hN hs (by unfold R a; omega : 20 * R ≤ Fintype.card F)
      hidx hV hsize hM hgood (hi L le_rfl) (by unfold L; omega) hr' hP (hrare P hP)
  obtain ⟨d, hd, h⟩ := sharp_window hk hc hN (by omega) hV hsize
    (by unfold a; omega) (le_refl R) (le_refl L) (hi L le_rfl)
    (hw.trans (Nat.mul_le_mul_right _ hv)) hr' hgap
  refine ⟨d, hd.trans ?_, h⟩
  dsimp [L, a]
  nlinarith

theorem quadratic_model (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 6 ^ 16 ≤ Fintype.card F) (hlin : 100000000 * k ≤ Fintype.card F) :
    ∃ d ≤ 2000000 * k ^ 2, RegularModel k (2048 * k + 1) d S := by
  obtain ⟨d, hd, hm⟩ := sharp_model hk hc hN hq hlin
  obtain ⟨e, he, hr⟩ := hm.regularize hk hc hN (by omega)
  exact ⟨e, he.trans hd, hr⟩


end
end FunctionFieldLRC.Quadratic.LinearRange
