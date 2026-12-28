import FunctionFieldLRC.Quadratic.DescentCompress

/-!
# Pull a short capture back before recompressing

The retained image has nearly full size. Relations up to degree 2048k
transfer back exactly, so a capture in the image supplies a capture of
a fixed proportion of the original cover.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] [Fintype F] {D d k A : ℕ}
    {S I : Finset F[X]} {τ : F[X] → F[X]}

open Classical in
theorem descent_lift (ho : Obstruction k D S) (hk : 2 ≤ k)
    (hI : I ⊆ S) (hi : Set.InjOn τ (I : Set F[X]))
    (hp : Preserves (2048 * k + 1) I τ)
    (hs : Screened d k S.card (I.image τ))
    (hA : 1 ≤ A) (hq : 10 ^ 10 * A * k ≤ Fintype.card F)
    (v : List F[X]) (hv : ∀ f ∈ v, f ∈ I.image τ)
    (hm : (1 / (A : ℝ)) * ((I.image τ).card : ℝ) ≤
      8 * ((excluded (2048 * k) (I.image τ) v).card : ℝ)) :
    ∃ e ≤ 10000000 * (v.length + 1) * k, RegularModel k (2048 * k + 1) e S := by
  classical
  obtain ⟨u, hl, hu, _, hc⟩ := hp.lift_excluded_le hi hI
    (show 2048 * k < 2048 * k + 1 by omega) hv
  have hq' : 1000000 ≤ Fintype.card F := by
    have h := (Nat.le_mul_of_pos_right (10 ^ 10 * A) (show 0 < k by omega)).trans hq
    omega
  have he := near_full_size hs.near hq'
  have hap : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hap] at hm
  have hm' : (I.image τ).card ≤
      8 * (excluded (2048 * k) (I.image τ) v).card * A := by exact_mod_cast hm
  have hsize : S.card ≤ 16 * A * (excluded (2048 * k) S u).card := by
    calc
      _ ≤ 2 * (I.image τ).card := by omega
      _ ≤ 2 * (8 * (excluded (2048 * k) (I.image τ) v).card * A) :=
        Nat.mul_le_mul_left _ hm'
      _ = 16 * A * (excluded (2048 * k) (I.image τ) v).card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  have hq'' : 100000000 * (16 * A) * k ≤ Fintype.card F :=
    (Nat.mul_le_mul_right k (show 100000000 * (16 * A) ≤ 10 ^ 10 * A by omega)).trans hq
  rw [← hl]
  exact descent_compress hk ho.cover ho.small (by omega) hq'' u hu hsize

end FunctionFieldLRC.Quadratic.LinearRange
