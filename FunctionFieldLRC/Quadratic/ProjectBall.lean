import FunctionFieldLRC.Quadratic.ProjectPrincipal
import FunctionFieldLRC.Quadratic.ProjectDegree
import FunctionFieldLRC.Quadratic.ProjectLift

/-!
# A quantitative height-ball alternative for covers of arbitrary degree

A dense ball forces the exact lower bound. Conversely every height ball
in a strict counterexample, and every sufficiently short ball in a
relation-preserving model, has density O(1/q).
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

variable [Fintype F] {C r n : ℕ} {f : F[X]} {τ : F[X] → F[X]}

open Classical in
theorem lower_of_dense_ball (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hC : 0 < C) (hq : 1000 * C ≤ Fintype.card F)
    (hw : 1000000 * (4 * r + 2 * k + 1) ≤ Fintype.card F) (hf : f ≠ 0)
    (hball : S.card ≤ C * (S.filter (fun g => pairHeight f g ≤ r)).card) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  by_contra! hN
  obtain ⟨m, d, M, rfl, hM, hm, hd, hcore⟩ :=
    project_degree hk hc hN.le hC hq hf hball
  exact hN.not_ge (principal_projection hk hc hM hm (by omega) hcore)

open Classical in
theorem sparse_ball (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k)
    (hw : 1000000 * (4 * r + 2 * k + 1) ≤ Fintype.card F) (hf : f ≠ 0) :
    (Fintype.card F / 1000) * (S.filter (fun g => pairHeight f g ≤ r)).card < S.card := by
  by_contra! h
  exact hN.not_ge (lower_of_dense_ball hk hc (by omega) (by omega) hw hf h)

theorem strict_small_singletons (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k)
    (hq : 51000000 * k ≤ Fintype.card F) : smallSingletons k S := by
  classical
  intro f hf
  have hf0 := (hc.1 f hf).1
  have he : excluded (12*k) S [f] ⊆ S.filter (fun g => pairHeight f g ≤ 12*k) := by
    intro g hg
    obtain ⟨hgS, _, hr⟩ := excluded_spec.mp hg
    exact Finset.mem_filter.mpr ⟨hgS, height_of_singleton hf0 (hc.1 g hgS).1 hr⟩
  exact (Nat.mul_le_mul (by omega : 1000 ≤ Fintype.card F / 1000)
    (Finset.card_le_card he)).trans (sparse_ball hk hc hN (by omega) hf0).le

open Classical in
theorem Preserves.sparse_ball (hp : Preserves n I τ) (hI : I ⊆ S)
    (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k)
    (hw : 1000000 * (4 * r + 2 * k + 1) ≤ Fintype.card F) (hr : r < n)
    (ht : ∀ g ∈ I, τ g ≠ 0) (hf : f ∈ I.image τ) :
    (Fintype.card F / 1000) * ((I.image τ).filter (fun g => pairHeight f g ≤ r)).card <
      S.card := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hf
  exact (Nat.mul_le_mul_left _ (hp.pull_ball hI hc.1 hr hu ht)).trans_lt
    (LinearRange.sparse_ball hk hc hN hw (hc.1 _ (hI hu)).1)

/-- The width of every regular model must exceed the full transfer
radius if that radius satisfies the projection bound. -/
theorem regular_degree_gt (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k)
    (hw : 1000000 * (4 * r + 2 * k + 1) ≤ Fintype.card F) (hr : r < n)
    (h : RegularModel k n d S) : r < d := by
  classical
  obtain ⟨I, τ, hI, _, hp, hn, _⟩ := h
  have hsize : S.card ≤ 2 * (I.image τ).card := by
    have hl := hn.loss
    have h1 := (Nat.mul_le_mul_left (S.card - (I.image τ).card)
      (show 360 ≤ Fintype.card F - 1 by omega)).trans hl
    omega
  have hpos := (pow_pos Fintype.card_pos k).trans_le (power_le_family_card_of_cover hc)
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (I.image τ).card)
  have hb := hp.sparse_ball hI hk hc hN hw hr
    (fun _ hg => (hn.degree _ (Finset.mem_image_of_mem τ hg)).1) hf
  by_contra! hle
  have he : (I.image τ).filter (fun g => pairHeight f g ≤ r) = I.image τ := by
    apply Finset.filter_true_of_mem
    intro g hg
    have ⟨hf0,hd⟩ := hn.degree f hf
    have ⟨hg0,hd'⟩ := hn.degree g hg
    have := height_add_center hf0 hg0
    omega
  rw [he] at hb
  exact hb.not_ge (hsize.trans (Nat.mul_le_mul_right _ (by omega)))

end
end FunctionFieldLRC.Quadratic.LinearRange
