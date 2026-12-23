import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableRows
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableReflection

/-! # 从截断表的目标逐次回收可数共同赋值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X R S j d d' f g P i x b A V n t H D q p E B : M.Domain}
variable {C Q T U W H' K m K' K₁ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 目标中的一条赋值先回到超幂。源内测试、自然数位置串和同一张图
给出一个有界条件，于是只需反射一次存在量词。 -/
theoremₛ Ex_derived_d.countable_l (src : Ep_source_d I ω d K V R)
    (next : Ep_source_d I ω d' K' W S) (dst : Ep_source_d I ω d' K₁ U T)
    (od : M.IsOrdinal d') (both : Ea_agree_d ω d' W U)
    (emb : Spred_s1_emb_d I V H W H' j) (db : Rd_entry_d d b j) (low : M.MemberSubset d' b)
    (table : Ek_table_d ω d d' V U E) (image : Ex_derived_d j K' E) :
    Ek_countable_d ω d d' V U E := by
  have map := emb.bounded_l k src.transitive next.transitive
  intro B Q list pos
  have qu := pos.move_l Z src next dst od both.subset_l map
  haveₛ⟨C,cu,send⟩ := list.move_l Z src next dst od both.subset_l map table image
  refine ⟨qu,C,cu,send,?_⟩
  intro f fu sol
  have back : Ea_subset_d ω d' U W := fun n D X nw sp sub => (both _ _ _ nw sp sub).mpr
  have fw := back.relation_l Z dst next fu (by
    intro p pf
    haveₛ⟨i,iw,x,xd,key⟩ := sol.1.1 p pf
    exact ⟨i,dst.below _ iw,x,xd,key⟩)
  have upper i A q (ia : Rd_entry_d i A B) (iq : Rd_entry_d i q Q) :
      ∃ n P, M.mem n ω ∧ Fn0_d n ω q ∧ Rd_entry_d A P j ∧
        ∃ t, M.mem t P ∧ Cp0_d n ω b q f t := by
    haveₛ⟨X,_,ix⟩ := cu.2.1.2.1 _ (list.2.1.bound_l ia).1
    haveₛ⟨P,ap,cut⟩ := image _ _ (send _ _ _ ia ix)
    haveₛ⟨n,t,fn,tx,eq⟩ := sol.2 i X q ix iq
    haveₛ⟨m,mw,fm⟩ := pos.2.2 i q iq
    obtain rfl := fn.domain_eq_l Z.1 fm
    exact ⟨n,P,mw,fn,ap,t,((cut _).mp tx).2,cp0_mono_l low eq⟩
  haveₛ⟨g,gv,fg,row⟩ := ew_reflect_l Z src.omega src.transitive next.transitive
    (src.generated_source_l Z).closed src.omega_mem emb db list.1 pos.1 list.2.1 pos.2.1 fw
    (sol.1.mono_target_l low) upper
  refine ⟨g,gv,fg,?_⟩
  intro i A q ia iq
  haveₛ⟨n,fn,t,ta,eq⟩ := row _ _ _ ia iq
  exact ⟨n,t,fn,ta,eq⟩

end YesMetaZFC.SetTheory.LargeCardinal
