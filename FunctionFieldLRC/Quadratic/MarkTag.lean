import FunctionFieldLRC.Quadratic.MarkShape
import FunctionFieldLRC.Quadratic.MarkChart
import FunctionFieldLRC.Quadratic.RoughRatio

/-! # A coordinate distinguishing marked samples with the same numerator -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Removal
noncomputable section

variable {F : Type*} [Field F] {k J : ℕ} {x y f z a b p r s : F[X]} {e : Edge F}

variable {w G : F[X]} {D : ℕ}

theorem mark_short {u : F[X]} {n : ℕ} (hu : u ≠ 0) :
    u ∈ degreeLT F n ↔ u.natDegree < n := by
  rw [mem_degreeLT, degree_eq_natDegree hu]
  exact WithBot.coe_lt_coe

theorem chart_tag_small (hf : f ≠ 0) (hz : z ∈ degreeLT F f.natDegree) :
    G * z / f ∈ degreeLT F G.natDegree := by
  have hh : G * z ∈ degreeLT F (f.natDegree + G.natDegree) := by
    by_cases h : G * z = 0
    · rw [h]; exact zero_mem _
    have hn := (mul_ne_zero_iff.mp h).2
    rw [mark_short hn] at hz
    rw [mark_short h]
    exact natDegree_mul_le.trans_lt (by omega)
  have hr : G * z % f ∈ degreeLT F (f.natDegree + G.natDegree) := by
    apply degreeLT_mono (Nat.le_add_right ..)
    rw [mem_degreeLT, ← degree_eq_natDegree hf]
    exact degree_mod_lt _ hf
  have hc := (degreeLT F _).sub_mem hh hr
  rw [show G * z - G * z % f = f * (G * z / f) by
    rw [sub_eq_iff_eq_add, add_comm, EuclideanDomain.mod_add_div]] at hc
  by_cases h : G * z / f = 0
  · rw [h]; exact zero_mem _
  rw [mark_short (mul_ne_zero hf h),natDegree_mul hf h] at hc
  rw [mark_short h]
  omega

theorem chart_tag_inj (hf : f ≠ 0) (hG : G ≠ 0)
    (hd : f ∣ G * (z - w)) (ht : G * z / f = G * w / f) : z = w := by
  have he : G * (z - w) = G * z % f - G * w % f := by
    have h1 := EuclideanDomain.mod_add_div (G * z) f
    rw [ht] at h1
    linear_combination -h1 + EuclideanDomain.mod_add_div (G * w) f
  have hm (u : F[X]) : u % f ∈ degreeLT F f.natDegree := by
    rw [mem_degreeLT, ← degree_eq_natDegree hf]
    exact degree_mod_lt _ hf
  have hs := (degreeLT F _).sub_mem (hm (G * z)) (hm (G * w))
  rw [← he] at hs
  by_contra hn
  have hn' := mul_ne_zero hG (sub_ne_zero.mpr hn)
  rw [mark_short hn'] at hs
  exact hs.not_ge (natDegree_le_of_dvd hd hn')

def chartMark (k J : ℕ) (f x z : F[X]) : Prop :=
  IsCoprime f z ∧ ResidueMark k J f z x (z * x / f) (z * x % f)

theorem mark_tag_inj (hf : f ≠ 0) (he : e.Valid k x f y)
    (hx : chartMark k J f x z) (hy : chartMark k J f y z)
    (hx' : chartMark k J f x w) (hy' : chartMark k J f y w)
    (hr : z * x % f = w * x % f)
    (ht : center (center f x) (center f y) * z / f =
      center (center f x) (center f y) * w / f) : z = w := by
  have hr' : z * y % f = w * y % f := by
    apply mul_right_cancel₀ he.C_ne
    rw [← (residue_identities hf hx.2 hy.2 (he.A_le.trans he.lt.le)
      (he.C_le.trans he.lt.le) he.relation).1, hr]
    exact (residue_identities hf hx'.2 hy'.2 (he.A_le.trans he.lt.le)
      (he.C_le.trans he.lt.le) he.relation).1
  have hd (u : F[X]) (hu : u ≠ 0) (hm : z * u % f = w * u % f) :
      f ∣ center f u * (z - w) := by
    refine (dvd_center_mul hf hu).mpr ⟨dvd_mul_right .., (z * u / f) - (w * u / f), ?_⟩
    have h1 := EuclideanDomain.mod_add_div (z * u) f
    rw [hm] at h1
    linear_combination -h1 + EuclideanDomain.mod_add_div (w * u) f
  exact chart_tag_inj hf (center_ne (center_ne hf x) _)
    ((dvd_center_mul (center_ne hf x) (center_ne hf y)).mpr
      ⟨hd x hx.2.nonzero hr, hd y hy.2.nonzero hr'⟩) ht

end
end FunctionFieldLRC.Quadratic.LinearRange
