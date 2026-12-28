import FunctionFieldLRC.Quadratic.SecantUniform
import FunctionFieldLRC.Quadratic.SecantBad
import FunctionFieldLRC.Quadratic.SecantClosure
import FunctionFieldLRC.Quadratic.SecantAdd
import FunctionFieldLRC.Quadratic.SecantStar
import FunctionFieldLRC.Quadratic.SecantBlock
import FunctionFieldLRC.Quadratic.SecantTransport

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
open Association Association.Law
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S I J : Finset F[X]}
    {x z f g : F[X]}

open Classical in
theorem short_lines {L : ℕ} (hS : Obstruction k D S) (hk : 2 ≤ k)
    (hq : 10 ^ 40 ≤ Fintype.card F) (hlin : 11000000 * k ≤ Fintype.card F)
    (hL : 10 ^ 48 ≤ L) :
    40 * ((S ×ˢ S).filter (fun z => 32 * L ≤ (slopes S z.1 z.2).card)).card < S.card ^ 2 := by
  classical
  by_contra! hden
  have hm : ∀ f ∈ S, f.Monic := fun f hf => ((mem_standardCover F).mp (hS.monic hf)).1
  have hbound := uniform_secants (by omega) hS.cover hS.small hlin
  have hp : 10 ^ 40 ≤ S.card :=
    hq.trans ((Nat.le_self_pow (by omega : k ≠ 0) _).trans hS.large.le)
  let t := fun f g => (slopes S f g).card
  obtain ⟨o,_,hd,hb⟩ := secant_center S t (L := L) (ratioBad L S) hp hden
    (fun f hf g hg hfg => secant_bad hm hf hg hfg hL hbound hS.cover.1)
  obtain ⟨M,C,E,hM,hC,hn,ht,hE,he⟩ := secant_star S t o (triBad (ratioBad L S) o)
    (L := L) (by omega) (fun f _ g _ => tri_good (by omega)) hd (by omega) hb
  obtain ⟨hs,hclose⟩ := star_close hm hL hM hC hn ht hE he hb
  have hbig : 30000 * S.card < (star S C o).card := by
    have hmc := Nat.mul_le_mul_right C.card (by omega : 10 ^ 12 ≤ M)
    omega
  obtain ⟨B,_,hsub,hsize,hrep⟩ := secant_add
    (Finset.card_pos.mp (by omega : 0 < (star S C o).card)) hclose
  apply hS.small.not_ge
  refine secant_block hS.monic ?_ hrep hsub hsize hS.large.le hbig hbound
  intro a ha
  obtain ⟨f,hf,c,hc,rfl⟩ := mem_star.mp ha
  exact ⟨f,hC hf,c,(mem_slopes.mp hc).2.1,rfl⟩

open Classical in
theorem screened_short {d L : ℕ} (h : DescentData k D d S)
    (hq : 10 ^ 40 ≤ Fintype.card F) (hlin : 8200000000 * k ≤ Fintype.card F)
    (hL : 10 ^ 48 ≤ L) :
    ∃ (I : Finset F[X]) (τ : F[X] → F[X]), I ⊆ S ∧ Set.InjOn τ (I : Set F[X]) ∧
      Preserves (2048 * k + 1) I τ ∧ Screened d k S.card (I.image τ) ∧
      shortEdges L d k (I.image τ) ∧ shortCore L d k (I.image τ) :=
  secant_transport h hq hlin (short_lines h.original h.order hq (by omega) hL)

end
end FunctionFieldLRC.Quadratic.LinearRange
