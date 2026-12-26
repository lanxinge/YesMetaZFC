import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftNames

/-! # 正次数名字上的内部移位映射
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d d' f g P P' a b r δ A V n t h H : M.Domain}
variable {F F' q p v m B L s T U W G N V' W' H' π L' G' K l : M.Domain}

variable (l : M.Models KP) in
/-- 名字移位的内部判据。参数 W、W' 是两个模型各自的合法低级输入集。 -/
set_predicate Eji_move_d / eji_move_m (ω c X W e Y W' L L' δ π s p q) in M using l,l.1 :=
  ⟪∃ n a f b v T, rd_triple0_sat_l(p,n,a,f) ∧ rd_triple0_sat_l(q,n,b,v) ∧ Cp0_d(n,L,L',a,s,b) ∧
    Ep_space_d(δ,n,T) ∧ Rji_graph_d(ω,c,X,W,e,Y,W',π,T,f,v)⟫

variable {g h : Ru_kind M}

def Ej_motion_d {l : M.Models KP} (shift : Ej_map_d l ω c X A R d H P e Y B S δ H' P' d' π g h)
    (L L' s G G' N : M.Domain) : Prop :=
  Fn0_d G G' N ∧ ∀ ⦃p q⦄, Rd_entry_d p q N → Ej_move_d shift L L' s p q

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h)
include Z shift

theoremₛ Ej_map_d.move_iff_l (left : Rj_args_d X g W) (right : Rj_args_d Y h W')
    (np : Eg_word_d ω P d L X p) :
    Eji_move_d k ω c X W e Y W' L L' δ π s p q ↔ Ej_move_d shift L L' s p q := by
  have hw := shift.src.omega
  constructor
  · rintro ⟨n,a,f,b,v,T,pt,qt,ab,sp,code⟩
    haveₛ⟨U,_,_,_,_,_,_,_,cut⟩ := shift.src.levels
    haveₛ⟨V,_,_,_,_,_,_,_,out⟩ := shift.dst.levels
    have lx : Ra_level_d U X := ⟨_,cut.ordinal,cut.level⟩
    have ly : Ra_level_d V Y := ⟨_,out.ordinal,out.level⟩
    exact ⟨n,a,f,b,v,T,pt,qt,ab,sp,code.external_l Z hw lx ly shift.src.model shift.dst.model
      shift.src.amenable shift.dst.amenable shift.lang left right⟩
  rintro ⟨n,a,f,b,v,T,pt,qt,ab,sp,graph⟩
  haveₛ⟨_,_,_,tag,nw,_⟩ := np
  obtain ⟨rfl,rfl,rfl⟩ := pt.unique_l tag
  haveₛ⟨_,_,_,_,tt,_,sub⟩ := shift.spaces_l Z nw sp
  have ty := shift.lang.ty _ (shift.lang.map.inject.1.output_mem_of_pairMember tt)
  exact ⟨n,a,f,b,v,T,pt,qt,ab,sp,graph.internal_l Z hw shift.lang shift.dst.amenable.1 left right
    (fun t h => ty t (sub _ h))⟩

/-- 仅靠内部替换收集所有名字的像，不选取标准程序，也不使用商的良基性。 -/
theoremₛ Ej_map_d.motion_l (inj : Co_inj0_d L L' s)
    (raw : Ew_raw_d ω d L P X F G V) (out : Ew_raw_d ω δ L' P' Y F' G' V') :
    ∃ N, Ej_motion_d shift L L' s G G' N := by
  haveₛ⟨W,left⟩ := rj_args_l Z shift.lang.mx
  haveₛ⟨W',right⟩ := rj_args_l Z shift.lang.my
  have equiv {p q} (pg : M.mem p G) :=
    shift.move_iff_l Z left right ((raw.node _).mp pg) (q := q) (s := s) (L' := L')
  obtainₛ N,fn,read := ⟪p ∈ G ↦ q ∈ G' | q ∈ G' ∧ Eji_move_d(ω,c,X,W,e,Y,W',L,L',δ,π,s,p,q)⟫ using I
  case total =>
    intro p pg
    haveₛ⟨q,nq,m⟩ := shift.move_l Z inj ((raw.node _).mp pg)
    exact ⟨q,(out.node _).mpr nq,(equiv pg).mpr m⟩
  case unique =>
    rintro p pg q r ⟨qg,m⟩ ⟨rg,n⟩
    exact Ej_move_d.unique_l Z shift inj.1 ((raw.node _).mp pg) ((out.node _).mp qg) ((out.node _).mp rg)
      ((equiv pg).mp m) ((equiv pg).mp n)
  refine ⟨N,fn0_of_function_l k fn,fun p q pq => ?_⟩
  haveₛ⟨pg,_,m⟩ := (read p q).mp pq
  exact (equiv pg).mp m

end YesMetaZFC.SetTheory.LargeCardinal
