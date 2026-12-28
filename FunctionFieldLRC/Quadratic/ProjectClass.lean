import FunctionFieldLRC.Quadratic.ProjectCompatible
import FunctionFieldLRC.Quadratic.ProjectLit
import FunctionFieldLRC.Quadratic.ProjectSingle

/-!
# A common hit in every active ratio class

The top coordinate of a polynomial of degree below k vanishes.
This makes the prescribed core functional compatible with a common hit.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

variable {A B : F[X] → F[X]} {b : F[X] → ℕ}

theorem lit_compatible (hM : M ≠ 0)
    (hl : ∀ f ∈ S, ProjectLabel M f (A f) (B f) m d (b f))
    (ht : ∀ f ∈ S, b f < k → aeval t (A f) ≠ 0)
    (hα : α ≠ 0) {ℓ : K →ₗ[F] F} {x : CoeffSpace F (m + d + k)}
    (hℓ : ∀ j ≤ k, ∀ z : K, (∀ p ∈ degreeLT F (k - j), ℓ (z * aeval t p) = 0) ↔
      ∃ U ∈ degreeLT F (j + 1), aeval t U = z)
    (hx : ∀ p ∈ degreeLT F (d + k), coeffPairing x (coeffVector (m + d + k) (M * p)) =
      ℓ (α * aeval t p))
    (g : F[X]) (hg : g ∈ litSet k t α A b S) :
    ∃ y, agrees (coeffSubspace (m+d+k) (polynomialBlock (d+k) M)) x y ∧
      ∀ h ∈ litSet k t α A b S, ¬splitRatio k t α A b g h → InKernel (m+d) k h y := by
  classical
  let U := fun f => pick k t α (A f) (b f)
  let J := (litSet k t α A b S).filter fun h => ¬splitRatio k t α A b g h
  obtain ⟨hgS, hgl⟩ := mem_lit.mp hg
  have hge := ht _ hgS hgl.1
  have hS : ∀ f ∈ J, f ∈ S ∧ lit k t α (A f) (b f) :=
    fun f hf => mem_lit.mp (Finset.mem_filter.mp hf).1
  have he : ∀ f ∈ J, U g * A f = A g * U f :=
    fun f hf => not_not.mp (Finset.mem_filter.mp hf).2
  have hu : ∀ f ∈ J, U f ≠ 0 ∧ (U f).natDegree ≤ b f := by
    intro f hf
    obtain ⟨hfS,hfl⟩ := hS f hf
    exact ⟨pick_ne hfl (ht _ hfS hfl.1) hα, pick_degree hfl⟩
  have hw : ∀ z ∈ degreeLT F (d + k), (∃ w ∈ degreeLT F k, U g * z = A g * w) →
      coeffPairing x (coeffVector (m+d+k) (M*z)) = 0 := by
    rintro z hz ⟨w, hw, heq⟩
    have hv := congrArg (aeval t) heq
    have hv' : aeval t (U g) = α * aeval t (A g) := (pick_spec hgl).2
    rw [map_mul, map_mul, hv', mul_comm α, mul_assoc] at hv
    rw [hx z hz, mul_left_cancel₀ hge hv]
    have h0 := (hℓ 0 (Nat.zero_le _) 1).mpr
      ⟨1, by simp [mem_degreeLT], map_one _⟩
    simpa using h0 w (by simpa using hw)
  obtain ⟨y, hy, hy'⟩ := project_compatible hM (hl _ hgS).A_ne (pick_ne hgl hge hα)
    (fun f hf => hl f (hS f hf).1) he hu hw
  exact ⟨y, hy, fun f hf hn => hy' f (Finset.mem_filter.mpr ⟨hf,hn⟩)⟩

end
end FunctionFieldLRC.Quadratic.LinearRange
