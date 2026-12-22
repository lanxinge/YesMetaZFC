import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedUltrapower
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeightImage

/-! # 临界点后继层中的名字

一个名字只记支撑和低层中的函数。合法性不使用超幂图。
在自然长度以内给出同一批名字，分别得到临界点像以下的序数
和目标 Jensen 层中的全部对象。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

set_predicate Eg_name_d / eg_name_m (ω V d χ C n q f) in M using (Extensional M) :=
  ⟪n ∈ ω ∧ Co_inj0_d(n,χ,q) ∧ f ∈ V ∧ Ep_fun_d(d,C,n,f)⟫

set_predicate Eg_named_d / eg_named_m (ω V j d χ C y) in M using (Extensional M) :=
  ⟪∃ n q f, Eg_name_d(ω,V,d,χ,C,n,q,f) ∧ Ee_value_d(j,q,f,y)⟫

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
include hw src emb crit

variable (ty : M.TransitiveSet Y) (span : Eg_hull_d ω X j d L Y)
    (cd : M.MemberSubset χ d') (ol : M.IsOrdinal L) (bound : Eg_bound_d ω X j d L χ)

omit crit in
/-- 每个名字有唯一的实际值，且这个值在指定值域的像内。 -/
theoremₛ Eg_name_d.value_l (image : Rd_entry_d d d' j) (vx : M.MemberSubset V X) (cd : M.MemberSubset χ d')
    (cc : Rd_entry_d C c' j) (name : Eg_name_d ω V d χ C n q f) :
    ∃ y, M.mem y c' ∧ Ee_value_d j q f y ∧ ∀ z, Ee_value_d j q f z → y = z := by
  obtain_dep ⟨D,D',_,sp,dd,sp'⟩ := src.spaces_l Z hw emb image name.1
  obtain_dep ⟨g,_,fg⟩ := emb.inject.1.2.2 f (vx f name.2.2.1)
  have fn := name.2.2.2.at_l Z.1 sp
  have to' : Fn0_d D' c' g := by
    transferₛ from fn via emb.delta using [dd,cc,fg,fn0_delta_l] reading fn0_sat_l
  obtain_dep ⟨y,yc,qy⟩ := to'.2.1 q ((sp' q).mpr (name.2.1.1.mono_target_l cd))
  refine ⟨y,yc,⟨g,fg,qy⟩,?_⟩
  rintro z ⟨h,fh,qz⟩
  obtain rfl := emb.inject.1.1.2 f g h fg fh
  exact (fn0_function_l k to').1.2 q y z qy qz

include ty span cd ol bound in
theoremₛ Eg_hull_d.names_iff_l (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (agree : Ra_agree_d d V X) (cv : M.mem C V) (cc : Rd_entry_d C c' j) (y : M.Domain) :
    M.mem y c' ↔ Eg_named_d ω V j d χ C y := by
  constructor
  · intro yc
    have rep := (span.read y).mp (ty _ (emb.inject.1.output_mem_of_pairMember cc) _ yc)
    balance via [rep.low_function_l Z hw src emb crit ty cd ol bound ob lv agree cv cc yc]
  · rintro ⟨n,q,f,name,val⟩
    obtain_dep ⟨z,zc,_,uniq⟩ := name.value_l Z hw src emb crit.image agree.sub cd cc
    exact uniq y val ▸ zc

omit src in
include ty in
/-- 截取源谓词的实际迹。共尾嵌入的目标也是 Jensen 层。
    从源中高度为 d 的初段出发，层号必为 d，像的层号和高度也同为 j(d)。 -/
theoremₛ Wd_crit_d.critical_level_l (co : Ra_cofinal_d Y j)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X) :
    M.mem d α ∧ ∃ D E B, InnerModel.Ja_value_d A d D ∧ Ra_height_d d D ∧
      Rd_entry_d D E j ∧ Ra_height_d d' E ∧ M.MemberSubset B Y ∧
      Ra_level_d B Y ∧ Ra_fin_map_d k X A Y B j ∧ InnerModel.Ja_value_d B d' E := by
  have tx := ja_value_trans_l K lx
  obtain_dep ⟨a,D,aa,dx,ld,ht⟩ := ja_en_prefix_layer_l Z hw oa lx (crit.limit_l Z emb) crit.source
  obtain_dep ⟨E,_,de⟩ := emb.inject.1.2.2 D dx
  have he := emb.height_l k crit.image de ht
  obtain_dep ⟨P,cut⟩ := ra_cut_exists_l k A X
  have lx' := ja_value_trace_l K oa lx cut
  have oa' := oa.mem aa
  have ld' := ja_value_congr_l K oa' ld (B := P) (fun x h =>
    ⟨fun p => cut.2 x (tx D dx x h) p,fun p => (cut.1 x p).2⟩)
  obtain_dep ⟨B,by',lev,⟨u,U,v,S,sx,sy,map⟩,fin⟩ := emb.active_l Z oa lx' ty co hw ⟨D,dx⟩
    (fun x h => (cut.1 x h).1)
  have cl := ja_value_closed_l K oa lx'
  have lift := map.s0_l I
  -- 若 a < d，a 被固定，其像层同时有高度 ω·a = d 和 j(d)。
  have eq : a = d := by
    rcases KP.ordinal_trichotomy_l k oa' crit.ordinal with eq | ad | da
    · exact eq
    · have lt := (lift.level_l I Z sx sy tx ty cl (crit.fixed a ad) de oa' ld').2
      obtain_dep ⟨r,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa'
      have hd := ja_height_l Z hw oa' mul ld
      have dr := Z.1.eq_of_same_members r d (fun i => (hd i).trans (ht i).symm)
      subst r
      have old := ja_height_l Z hw oa' mul lt
      exact (KP.mem_irrefl_d k d ((old d).mpr ((he d).mp (crit.moves_l Z emb)))).elim
    · exact (KP.mem_irrefl_d k d ((ht d).mpr ⟨ja_value_ordinals_l K oa' ld d da,crit.ordinal⟩)).elim
  subst a
  have le := (lift.level_l I Z sx sy tx ty cl crit.image de crit.ordinal ld').2
  have full : Ra_fin_map_d k X A Y B j := by
    refine ⟨fin.inject,fin.member,fin.transitive,?_,fin.rud⟩
    intro u v w z uw vz q
    have ux := emb.inject.1.input_mem_of_pairMember uw
    apply fin.cut uw vz
    exact ⟨fun i iv => ⟨(q.1 i iv).1,cut.2 i (tx u ux i (q.1 i iv).1) (q.1 i iv).2⟩,
      fun i iu ip => q.2 i iu (cut.1 i ip).2⟩
  exact ⟨aa,D,E,B,ld,ht,de,he,by',lev,full,le⟩

omit src in
include ty span cd ol bound in
/-- 共用同一份 J_b 和同一支撑界。低名字恰好穷尽 J_{j(d)}，d 值名字恰好穷尽 j(d)。 -/
theoremₛ Eg_hull_d.low_names_l (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (acc : Ra_acceptable_d k A α) (db : M.mem d b) (card : Ra_card_d b X)
    (small : Ra_local_size_d d b X) :
    ∃ V D B E, InnerModel.Ja_value_d A b V ∧ Ra_agree_d d V X ∧
      InnerModel.Ja_value_d A d D ∧ Ra_height_d d D ∧ M.mem D V ∧ Rd_entry_d D E j ∧
      Ra_height_d d' E ∧
      M.MemberSubset B Y ∧ Ra_level_d B Y ∧ Ra_fin_map_d k X A Y B j ∧ InnerModel.Ja_value_d B d' E ∧
      (∀ y, M.mem y E ↔ Eg_named_d ω V j d χ D y) ∧
      (∀ y, M.mem y d' ↔ Eg_named_d ω V j d χ d y) := by
  obtain_dep ⟨_,lim,V,lv,ht,low,cut⟩ :=
    card.successor_level_l Z hw (crit.limit_l Z emb) oa lx db small acc
  have agree := cut.agree_l Z hw lim lv ht db low
  have base := ja_generated_source_l Z hw oa lx crit.source
  have co := span.cofinal_l Z hw base emb crit.image
  obtain_dep ⟨_,D,E,B,ld,hd,de,he,by',lev,fin,le⟩ := crit.critical_level_l Z hw emb ty co oa lx
  have dv := ja_value_mem_l K db ld lv
  exact ⟨V,D,B,E,lv,agree,ld,hd,dv,de,he,by',lev,fin,le,
    span.names_iff_l Z hw base emb crit ty cd ol bound lim.1 lv agree dv de,
    span.names_iff_l Z hw base emb crit ty cd ol bound lim.1 lv agree agree.index crit.image⟩

end YesMetaZFC.SetTheory.LargeCardinal
