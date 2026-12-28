import FunctionFieldLRC.Quadratic.SecantLines
import FunctionFieldLRC.Quadratic.ProjectBlocking

/-!
# From additive closure to an exact blocking set

If many elements of A differ by z, a missing direction z forces all
these elements onto secants of S. A secant bound rules out this case.
When B is closed under differences and larger than the target vector
space, the pigeonhole principle then tests every map to k coordinates.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S A B : Finset F[X]}

open Classical in
theorem secant_overlaps
    (hA : ∀ a ∈ A, ∃ f ∈ S, ∃ c : F, c ≠ 0 ∧ a = c • f)
    {z : F[X]} (hz : ¬ ∃ f ∈ S, ∃ c : F, z = c • f) :
    (A.filter fun y => y - z ∈ A).card ≤ Fintype.card F * (secants z S).card := by
  classical
  let T := (Finset.univ : Finset F) ×ˢ secants z S
  have hc : T.card = Fintype.card F * (secants z S).card := by simp [T]
  rw [← hc]
  refine le_trans (b := (T.image (fun p => p.1 • p.2)).card)
    (Finset.card_le_card ?_) Finset.card_image_le
  intro y hy
  obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
  obtain ⟨f, hf, a, ha, rfl⟩ := hA y hy
  obtain ⟨g, hg, b, hb, he⟩ := hA _ hy'
  have hne : f ≠ g := by
    rintro rfl
    exact hz ⟨f, hf, a - b, by rw [sub_smul, ← he, sub_sub_cancel]⟩
  have hline : OnLine z f g := by
    refine ⟨-b⁻¹, b⁻¹ * a, mul_ne_zero (inv_ne_zero hb) ha, ?_⟩
    rw [neg_smul, neg_add_eq_sub, ← smul_smul, ← smul_sub, he, inv_smul_smul₀ hb]
  refine Finset.mem_image.mpr ⟨(a, f), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  exact Finset.mem_filter.mpr ⟨hf, g, hg, hne, hline⟩

theorem secant_block_directions (hS : S ⊆ standardCover F D)
    (hsub : ∀ x ∈ B, ∀ y ∈ B, x - y ∈ B)
    (hbig : Fintype.card F ^ k < B.card)
    (hrep : ∀ z ∈ B, z ≠ 0 → ∃ f ∈ S, ∃ c : F, z = c • f) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  classical
  let V := degreeLT F (D + 1)
  have hs (f) (hf : f ∈ S) : f ∈ V := by
    unfold V
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le]
    exact ((mem_standardCover F).mp (hS hf)).2
  have hv (z) (hz : z ∈ B) : z ∈ V := by
    by_cases he : z = 0
    · rw [he]; exact V.zero_mem
    obtain ⟨f, hf, c, rfl⟩ := hrep z hz he
    exact V.smul_mem c (hs _ hf)
  let τ := fun f : S => (⟨f, hs f f.property⟩ : V)
  let T := S.attach.image τ
  have hcard : T.card ≤ S.card := Finset.card_image_le.trans_eq Finset.card_attach
  have h0 : (0 : V) ∉ T := by
    intro he
    obtain ⟨f, _, he⟩ := Finset.mem_image.mp he
    exact ((mem_standardCover F).mp (hS f.property)).1.ne_zero (congrArg Subtype.val he)
  refine le_trans (project_blocking h0 ?_) hcard
  intro u
  let β := fun z : B => (⟨z, hv z z.property⟩ : V)
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun z : B => u (β z))
    (by simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hbig)
  have hn : (x : F[X]) - y ≠ 0 := sub_ne_zero.mpr (fun h => hxy (Subtype.ext h))
  obtain ⟨f, hf, c, hc⟩ := hrep _ (hsub _ x.property _ y.property) hn
  have hne : c ≠ 0 := fun hz => hn (by rw [hc, hz, zero_smul])
  have hb : β x - β y = c • τ ⟨f, hf⟩ := Subtype.ext hc
  have hh : u (β x - β y) = 0 := by rw [map_sub, he, sub_self]
  rw [hb, map_smul] at hh
  exact ⟨τ ⟨f, hf⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
    (smul_eq_zero.mp hh).resolve_left hne⟩

open Classical in
theorem secant_block (hS : S ⊆ standardCover F D)
    (hA : ∀ a ∈ A, ∃ f ∈ S, ∃ c : F, c ≠ 0 ∧ a = c • f)
    (hclose : ∀ z ∈ B, A.card ≤ 2 * (A.filter fun y => y - z ∈ A).card)
    (hsub : ∀ x ∈ B, ∀ y ∈ B, x - y ∈ B) (hsize : A.card ≤ 2 * B.card)
    (hn : Fintype.card F ^ k ≤ S.card) (hbig : 30000 * S.card < A.card)
    (hsec : ∀ z : F[X], z ≠ 0 → z.natDegree ≤ D → (¬ ∃ f ∈ S, ∃ c : F, z = c • f) →
      Fintype.card F * (secants z S).card ≤ 10000 * S.card) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  classical
  apply secant_block_directions hS hsub (by omega)
  intro z hz hnz
  have h : 0 < (A.filter fun y => y - z ∈ A).card := by
    have := hclose z hz
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h
  obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
  have hu : ∀ a ∈ A, a.natDegree ≤ D := by
    intro a ha
    obtain ⟨f, hf, c, _, rfl⟩ := hA a ha
    exact (natDegree_smul_le c f).trans ((mem_standardCover F).mp (hS hf)).2
  have hd : z.natDegree ≤ D := by
    have hle := (natDegree_sub_le y (y - z)).trans (max_le (hu _ hy1) (hu _ hy2))
    rwa [sub_sub_cancel] at hle
  by_contra hdir
  have hsum := (secant_overlaps hA hdir).trans (hsec z hnz hd hdir)
  have hb := hclose z hz
  omega

end FunctionFieldLRC.Quadratic.LinearRange
