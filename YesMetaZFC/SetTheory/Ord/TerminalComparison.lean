import YesMetaZFC.SetTheory.Ord.TerminalCode

/-! # 末界字典序与有限参数序的等价
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}
variable {o : M.Domain}
variable {ω j P i x a b r δ t h D u v m Q s C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (empty : ∀ x, ¬ M.mem x o) (od : M.IsOrdinal δ)
    (hp : Ot_pair_d k ω δ P a) (hq : Ot_pair_d k ω δ Q b)
    (left : Ot_word_d k o P a C) (right : Ot_word_d k o Q b D)
include Z empty od hp hq left right

/-- 首次差异或者出现在右边的参数位，或者在读完它的全部参数之后。
在同一位直接结束时，允许左边的末界恰等于右边的这个参数。 -/
theoremₛ ot_compare_l : Ot_lt_d P a Q b ↔ Op_lt_d C D := by
  have za := hp.nonzero_l Z empty
  have zb := hq.nonzero_l Z empty
  haveₛ⟨u,au⟩ := oc_pair_exists_l I Z hp.2.1 (hp.2.1.mem za)
  haveₛ⟨v,bv⟩ := oc_pair_exists_l I Z hq.2.1 (hq.2.1.mem zb)
  constructor
  · rintro (⟨i,iq,ip,ai,below⟩ | ⟨_,ab,below⟩)
    · have oi := od.mem (hq.1.2.1 _ iq)
      have zi := hq.high_l Z empty iq
      haveₛ⟨r,ir⟩ := oc_pair_exists_l I Z oi oi
      refine ⟨r,(right.high_l Z zi ir).mpr iq,fun h => ip ((left.high_l Z zi ir).mp h),?_⟩
      intro t tc td
      rcases (left t).mp tc with ⟨x,xp,xt⟩ | at'
      · have xq := fun h => td ((right t).mpr (.inl ⟨x,h,xt⟩))
        exact (ot_order_l Z (.inl rfl) (.inl rfl) xt ir).mpr (.inl (below x xp xq))
      refine (ot_order_l Z (.inr za) (.inl rfl) at' ir).mpr ?_
      rcases KP.ordinal_trichotomy_l k hp.2.1 oi with eq | lt | gt
      · exact .inr ⟨eq,zi⟩
      · exact .inl lt
      exact (KP.mem_irrefl_d k _ (ai _ gt)).elim
    have ne : b ≠ a := fun h => KP.mem_irrefl_d k _ (h ▸ ab)
    refine ⟨v,(right.end_l Z zb bv).mpr rfl,fun h => ne ((left.end_l Z zb bv).mp h),?_⟩
    intro t tc td
    rcases (left t).mp tc with ⟨x,xp,xt⟩ | at'
    · have xq := fun h => td ((right t).mpr (.inl ⟨x,h,xt⟩))
      exact (ot_order_l Z (.inl rfl) (.inr zb) xt bv).mpr (.inl (below x xp xq))
    exact (ot_order_l Z (.inr za) (.inr zb) at' bv).mpr (.inl ab)
  rintro ⟨t,td,tc,below⟩
  have low {i j} (tag : Oc_pair_d I i j t) (ji : j = i ∨ M.mem j i) :
      ∀ x, M.mem x P → ¬ M.mem x Q → M.mem x i := by
    intro x xp xq
    have ox := od.mem (hp.1.2.1 _ xp)
    have zx := hp.high_l Z empty xp
    haveₛ⟨s,xs⟩ := oc_pair_exists_l I Z ox ox
    have st := below s ((left.high_l Z zx xs).mpr xp) fun h => xq ((right.high_l Z zx xs).mp h)
    rcases (ot_order_l Z (.inl rfl) ji xs tag).mp st with lt | ⟨rfl,xj⟩
    · exact lt
    rcases ji with rfl | jx
    · exact (KP.mem_irrefl_d k _ xj).elim
    exact (KP.mem_irrefl_d k _ (ox.transitive _ jx _ xj)).elim
  have uc := (left.end_l Z za au).mpr rfl
  rcases (right t).mp td with ⟨i,iq,it⟩ | bt
  · refine .inl ⟨i,iq,fun h => tc ((left t).mpr (.inl ⟨i,h,it⟩)),?_,low it (.inl rfl)⟩
    by_cases eq : a = b
    · exact eq.symm ▸ hq.1.2.2 i iq
    have ut := below u uc fun h => eq ((right.end_l Z za au).mp h)
    exact ((ot_order_l Z (.inr za) (.inl rfl) au it).mp ut).elim
      (fun h => (od.mem (hq.1.2.1 _ iq)).transitive _ h) (fun h => h.1 ▸ fun _ m => m)
  have ne : a ≠ b := fun h => tc ((left.end_l Z zb bt).mpr h.symm)
  have ut := below u uc fun h => ne ((right.end_l Z za au).mp h)
  have ab := ((ot_order_l Z (.inr za) (.inr zb) au bt).mp ut).resolve_right fun h => ne h.1
  have small := low bt (.inr zb)
  by_cases sub : M.MemberSubset Q P
  · exact .inr ⟨sub,ab,small⟩
  obtain ⟨i,out⟩ := Classical.not_forall.mp sub
  haveₛ⟨iq,ip⟩ := Classical.not_imp.mp out
  have bi := hq.1.2.2 i iq
  exact .inl ⟨i,iq,ip,fun _ h => bi _ (hq.2.1.transitive _ ab _ h),fun x xp xq => bi _ (small x xp xq)⟩

end YesMetaZFC.SetTheory
