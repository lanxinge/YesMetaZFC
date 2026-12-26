import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftSource
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelUniqueness

/-! # 正次数名字移位的存在与唯一性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d d' f f' g P P' x a b r δ A n t h : M.Domain}
variable {H D D' q p u v E B L s T U H' b' π L' K l : M.Domain}

variable {g h : Ru_kind M}

/-- 移动支撑用 s，移动正次数函数的参数用 π，二者可来自不同分支。 -/
def Ej_move_d {l : M.Models KP} (shift : Ej_map_d l ω c X A R d H P e Y B S δ H' P' d' π g h)
    (L L' s p q : M.Domain) : Prop :=
  ∃ n a f b f' T, Rd_triple_d p n a f ∧ Rd_triple_d q n b f' ∧ Cp0_d n L L' a s b ∧
    Ep_space_d δ n T ∧ Rj_graph_d shift.src.model shift.dst.model π g h T f f'

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h)
include Z shift

omit shift in
theoremₛ Eu_base_d.source_l (src : Eu_base_d k ω c X A R d H P g) :
    Eg_source_d ω d X ∧ M.MemberSubset H X := by
  haveₛ⟨_,_,_,_,lh,ht,dt,_,cut⟩ := src.levels
  have sub := ja_value_mono_l K cut.above lh cut.level
  exact ⟨ja_generated_source_l Z src.omega cut.ordinal cut.level (sub _ ((ht _).mp dt).1),sub⟩

/-- 有限幂在低层，且限制输入界后仍包含全部目标输入。 -/
theoremₛ Ej_map_d.spaces_l (nw : M.mem n ω) (se : Ep_space_d δ n E) :
    ∃ D D', M.mem D H ∧ Ep_space_d d n D ∧ Rd_entry_d D D' π ∧
      Ep_space_d d' n D' ∧ M.MemberSubset E D' := by
  haveₛ⟨_,_,_,lt,lh,ht,dt,_,_⟩ := shift.src.levels
  have hw := shift.src.omega
  haveₛ⟨D,dh,sp⟩ := (ja_generated_source_l Z hw lt.1 lh ((ht _).mp dt).1).space n nw
  haveₛ⟨src,sub⟩ := shift.src.source_l Z
  haveₛ⟨D',_,dd⟩ := shift.lang.map.inject.1.2.2 D (sub _ dh)
  have sq := src.space_l Z hw shift.lang.map shift.bound nw sp dd
  exact ⟨D,D',dh,sp,dd,sq,fun t te => (sq t).mpr (((se t).mp te).mono_target_l shift.sub)⟩

theoremₛ Ej_map_d.move_l (inj : Co_inj0_d L L' s) (np : Eg_word_d ω P d L X p) :
    ∃ q, Eg_word_d ω P' δ L' Y q ∧ Ej_move_d shift L L' s p q := by
  haveₛ⟨n,a,f,pt,nw,ha,fp,fn⟩ := np
  haveₛ⟨b,ab⟩ := cp0_exists_l k ha.1 inj.1
  haveₛ⟨E,ey,se⟩ := (shift.dst.source_l Z).1.space _ nw
  haveₛ⟨D,D',dh,sp,dd,_,sub⟩ := shift.spaces_l Z nw se
  haveₛ⟨_,_,_,_,_,_,_,_,cut⟩ := shift.src.levels
  haveₛ⟨U,_,_,_,_,_,_,_,out⟩ := shift.dst.levels
  have ly : Ra_level_d U Y := ⟨_,out.ordinal,out.level⟩
  have hw := shift.src.omega
  have form := shift.src.ready.entry_l Z hw cut.ordinal cut.level shift.src.model shift.src.amenable
    ((shift.src.pool _).mp fp)
  haveₛ⟨f',fn',graph,copy⟩ := (shift.trace _ _ dh dd).copy_l Z shift.lang hw dd sub ey ly
    shift.dst.amenable shift.dst.ready form (fn.at_l Z.1 sp)
  haveₛ⟨q,qt⟩ := pc_triple_exists_l k n b f'
  exact ⟨q,⟨n,b,f',qt,nw,ew_move_inj_l k ha inj ab,(shift.dst.pool _).mpr graph,E,se,fn'⟩,
    n,a,f,b,f',E,pt,qt,ab,se,copy⟩

theoremₛ Ej_move_d.unique_l (fs : Fn0_d L L' s) (np : Eg_word_d ω P d L X p)
    (nq : Eg_word_d ω P' δ L' Y q) (nr : Eg_word_d ω P' δ L' Y r)
    (one : Ej_move_d shift L L' s p q) (two : Ej_move_d shift L L' s p r) : q = r := by
  haveₛ⟨n,a,f,b,u,T,pt,qt,ab,sp,first⟩ := one
  haveₛ⟨_,_,_,b',v,U,pt',rt,ab',sq,second⟩ := two
  obtain ⟨rfl,rfl,rfl⟩ := pt.unique_l pt'
  haveₛ⟨_,_,_,tag,nw,ha,_,fn⟩ := np
  obtain ⟨rfl,rfl,rfl⟩ := pt.unique_l tag
  obtain rfl := cp0_unique_l Z.1 ha.1 fs ab ab'
  obtain rfl := Z.1.eq_of_same_members T U (fun x => (sp x).trans (sq x).symm)
  haveₛ⟨_,_,_,tq,_,_,_,fu⟩ := nq
  haveₛ⟨_,_,_,tr,_,_,_,fv⟩ := nr
  obtain ⟨rfl,rfl,rfl⟩ := qt.unique_l tq
  obtain ⟨rfl,rfl,rfl⟩ := rt.unique_l tr
  haveₛ⟨_,_,dh,sd,dd,_,sub⟩ := shift.spaces_l Z nw sp
  obtain rfl := (shift.trace _ _ dh dd).unique_l Z shift.lang dd sub (fn.at_l Z.1 sd)
    first second (fu.at_l Z.1 sp) (fv.at_l Z.1 sp)
  exact pn_triple_unique_l Z.1 qt rt

end YesMetaZFC.SetTheory.LargeCardinal
