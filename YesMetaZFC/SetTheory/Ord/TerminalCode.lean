import YesMetaZFC.SetTheory.Ord.TerminalParameter

/-! # 带末界参数的唯一有限码
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}
variable {o : M.Domain}
variable {ω e R f P i x a b δ t h D Q θ C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (empty : ∀ x, ¬ M.mem x o) (od : M.IsOrdinal δ)
include Z

theoremₛ Ot_word_d.high_l (word : Ot_word_d k o P a C)
    (ox : M.mem o x) (tag : Oc_pair_d I x x t) : M.mem t C ↔ M.mem x P := by
  refine (word t).trans ⟨?_,fun h => .inl ⟨x,h,tag⟩⟩
  rintro (⟨_,xp,other⟩ | goal)
  · exact (oc_pair_injective_l I Z other tag).1 ▸ xp
  exact (KP.mem_irrefl_d k _ ((oc_pair_injective_l I Z tag goal).2 ▸ ox)).elim

theoremₛ Ot_word_d.end_l (word : Ot_word_d k o P a C)
    (ox : M.mem o x) (tag : Oc_pair_d I x o t) : M.mem t C ↔ x = a := by
  refine (word t).trans ⟨?_,fun e => .inr (e ▸ tag)⟩
  rintro (⟨_,_,other⟩ | goal)
  · haveₛ⟨rfl,rfl⟩ := oc_pair_injective_l I Z tag other
    exact (KP.mem_irrefl_d k _ ox).elim
  exact (oc_pair_injective_l I Z tag goal).1

theoremₛ Ot_word_d.unique_l (left : Ot_word_d k o P a C) (right : Ot_word_d k o P a D) :
    C = D := Z.1.eq_of_same_members C D fun i => (left i).trans (right i).symm

include empty od
theoremₛ Ot_pair_d.code_l (hw : M.IsOmega ω) (bound : Oc_pair_d I δ δ θ)
    (ok : Ot_pair_d k ω δ P a) :
    ∃ C, Ot_word_d k o P a C ∧ Finite_d I ω C ∧ M.MemberSubset C θ := by
  have oa := ok.2.1
  have za := ok.nonzero_l Z empty
  haveₛ⟨b,mark⟩ := oc_pair_exists_l I Z oa (oa.mem za)
  have bt : M.mem b θ := by
    refine (ot_order_l Z (.inr za) (.inl rfl) mark bound).mpr ?_
    rcases KP.ordinal_trichotomy_l k oa od with rfl | lt | gt
    · exact .inr ⟨rfl,za⟩
    · exact .inl lt
    exact (KP.mem_irrefl_d k _ (ok.2.2.2 _ gt)).elim
  obtainₛ (point) f,fn,read := ⟪x ∈ P ↦ i ∈ θ | Oc_pair_d(x,x,i)⟫ using I
  case value =>
    intro x xp
    have xd := ok.1.2.1 _ xp
    haveₛ⟨i,key⟩ := oc_pair_exists_l I Z (od.mem xd) (od.mem xd)
    exact ⟨i,(ot_order_l Z (.inl rfl) (.inl rfl) key bound).mpr (.inl xd),key,
      fun _ => oc_pair_unique_l I Z key⟩
  haveₛ⟨R,im⟩ := ev_image_l I Z fn (fun _ h => h)
  obtainₛ C,ins := ⟪R ∪ {b}⟫
  have fin := im.finite_l I Z hw fn (fun _ h => h) ok.1.1
  refine ⟨C,fun i => (ins i).trans ?_,ZF.finite_insert_l I Z hw fin ins,fun i h =>
    ((ins _).mp h).elim (im.sub_l I fn i) (fun e => e.symm ▸ bt)⟩
  refine or_congr ((im i).trans ?_) ⟨fun e => e.symm ▸ mark,fun hi => oc_pair_unique_l I Z hi mark⟩
  exact exists_congr fun x => and_congr_right fun xp => (read x i).trans (and_iff_right xp)

theoremₛ Ot_word_d.injective_l (hp : Ot_pair_d k ω δ P a) (hq : Ot_pair_d k ω δ Q b)
    (left : Ot_word_d k o P a C) (right : Ot_word_d k o Q b C) : P = Q ∧ a = b := by
  have eq x (xd : M.mem x δ) (ox : M.mem o x) : M.mem x P ↔ M.mem x Q := by
    haveₛ⟨_,tag⟩ := oc_pair_exists_l I Z (od.mem xd) (od.mem xd)
    exact (left.high_l Z ox tag).symm.trans (right.high_l Z ox tag)
  have za := hp.nonzero_l Z empty
  haveₛ⟨_,last⟩ := oc_pair_exists_l I Z hp.2.1 (hp.2.1.mem za)
  exact ⟨Z.1.eq_of_same_members P Q fun x =>
    ⟨fun h => (eq x (hp.1.2.1 _ h) (hp.high_l Z empty h)).mp h,
     fun h => (eq x (hq.1.2.1 _ h) (hq.high_l Z empty h)).mpr h⟩,
    (right.end_l Z za last).mp ((left.end_l Z za last).mpr rfl)⟩

end YesMetaZFC.SetTheory
