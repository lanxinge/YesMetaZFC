import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptanceImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeightImage

/-! # 极限层的像之并

对有界嵌入 j 和极限宏层 V=J_b[A]，集合 j(T)（T∈V）的并是
指标为 sup j[b] 的目标宏层。这里允许 j 在 b 处不连续。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

set_predicate Ra_image_union_d / ra_image_union_m (j V W) in M using (Extensional M) :=
  ⟪∀ x, x ∈ W ↔ ∃ T ∈ V, ∃ U, rd_entry0_sat_l(T,U,j) ∧ x ∈ U⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Rd_closed_d.naturals_l (hw : M.IsOmega ω) (cv : Rd_closed_d V) (xv : M.mem x V) :
    M.MemberSubset ω V := by
  apply hw.induction (fun i => M.mem i V)
  · obtainₛ L,read := ⟪i ∈ ω | i ∈ V⟫
    exact ⟨L,read⟩
  · intro i zero
    have diff : Rd_fun_d .diff x x x i :=
      fun y => iff_of_false (zero y) (fun h => h.2 h.1)
    exact cv .diff x x x xv xv xv i diff
  · exact fun _ _ h _ ij => rd_succ_closed_l k cv h ij

theoremₛ ra_local_size_delta_l {d} (κ θ V : Term d) : (ra_local_size_m κ θ V).IsDelta0 :=
  .forallMem _ (.existsMem _ (co_inj0_delta_l ..))

set_predicate Ra_subset_cut_d / ra_subset_cut_m (U d V) in M :=
  ⟪∀ x ∈ U, x ⊆ d → x ∈ V⟫

theoremₛ ra_subset_cut_delta_l {m} (U d V : Term m) : (ra_subset_cut_m U d V).IsDelta0 :=
  .forallMem _ (.imp (.atom ..) (.mem ..))

variable (map : Ra_delta_map_d k X Y j) (fin : Ra_fin_map_d k X A Y B j)
include map fin

theoremₛ Ra_delta_map_d.limit_image_l (lb : M.IsLimitOrdinal b) (sub : M.MemberSubset b X) :
    ∃ ρ, M.IsLimitOrdinal ρ ∧ Ra_image_union_d j b ρ ∧
      ∀ i t, M.mem i b → Rd_entry_d i t j → M.mem t ρ := by
  obtainₛ F,res := ⟪j ↾ b⟫ using I
  obtainₛ R,ran := ⟪ranₛ(F)⟫ via res.isSetFunctionFromTo map.inject.1 sub
  obtainₛ ρ,un := ⟪⋃R⟫
  have law : Ra_image_union_d j b ρ := by
    intro x
    refine (un x).trans ⟨?_,?_⟩
    · rintro ⟨t,tr,xt⟩
      obtain_dep ⟨i,e⟩ := (ran t).mp tr
      have ⟨ib,it⟩ := (res.2 i t).mp e
      exact ⟨i,ib,t,it,xt⟩
    · rintro ⟨i,ib,t,it,xt⟩
      exact ⟨t,(ran t).mpr ⟨i,(res.2 i t).mpr ⟨ib,it⟩⟩,xt⟩
  have step (i t) (ib : M.mem i b) (it : Rd_entry_d i t j) : M.mem t ρ := by
    obtain_dep ⟨r,rb,ir⟩ := lb.2.2 i ib
    obtain_dep ⟨s,_,rs⟩ := map.inject.1.2.2 r (sub _ rb)
    exact (law t).mpr ⟨r,rb,s,rs,(fin.member it rs).mp ir⟩
  have ord : M.IsOrdinal ρ := by
    refine Structure.IsOrdinal.of_union k un ?_
    intro t tr
    obtain_dep ⟨i,e⟩ := (ran t).mp tr
    obtain ⟨ib,it⟩ := (res.2 i t).mp e
    have oi := lb.1.mem ib
    transferₛ from oi via map.delta using [it,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  refine ⟨ρ,⟨ord,?_,?_⟩,law,step⟩
  · obtain_dep ⟨i,ib⟩ := lb.2.1
    obtain_dep ⟨t,_,it⟩ := map.inject.1.2.2 i (sub _ ib)
    exact ⟨t,step _ _ ib it⟩
  · intro x h
    obtain_dep ⟨i,ib,t,it,xt⟩ := (law x).mp h
    exact ⟨t,step _ _ ib it,xt⟩

omit map in
theoremₛ Ra_image_union_d.sub_l (ob' : M.IsOrdinal b') (bb : Rd_entry_d b b' j)
    (low : Ra_image_union_d j b ρ) : M.MemberSubset ρ b' := by
  intro x h
  obtain_dep ⟨i,ib,t,it,xt⟩ := (low x).mp h
  exact ob'.transitive _ ((fin.member it bb).mp ib) _ xt

variable {d' V' : M.Domain}
variable (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (lb : M.IsLimitOrdinal b)
    (lv : Ja_value_d A b V) (vx : M.mem V X) (bb : Rd_entry_d b b' j)
include oa lx lb lv vx bb

omit vx bb in
/-- 允许 V 正好是源的全高，故不要求 b 或 V 自身有像。 -/
theoremₛ Ra_delta_map_d.initial_limit_l (sub : M.MemberSubset V X) :
    ∃ ρ W, M.IsLimitOrdinal ρ ∧ Ra_image_union_d j b ρ ∧
      Ja_value_d B ρ W ∧ Ra_image_union_d j V W := by
  obtain_dep ⟨ρ,lr,low,step⟩ := map.limit_image_l Z fin lb (fun i h =>
    sub _ (ja_value_ordinals_l K lb.1 lv i h))
  obtain_dep ⟨W,lw⟩ := ja_value_exists_l K B ρ
  have at_i {i t} (ib : M.mem i b) (it : Rd_entry_d i t j) :
      ∃ T U, M.mem T V ∧ Ja_value_d A i T ∧ Rd_entry_d T U j ∧ Ja_value_d B t U := by
    obtain_dep ⟨T,lt⟩ := ja_value_exists_l K A i
    have tv := ja_value_mem_l K ib lt lv
    obtain_dep ⟨U,_,tu⟩ := map.inject.1.2.2 T (sub _ tv)
    obtain_dep ⟨_,_,_,hist,_⟩ := map.history_l Z fin (ja_value_trans_l K lx)
      (ja_value_closed_l K oa lx) (lb.1.mem ib) lt it tu
    exact ⟨T,U,tv,lt,tu,(ra_history_sound_l Z hist).1⟩
  refine ⟨ρ,W,lr,low,lw,fun x => ?_⟩
  constructor
  · intro xw
    obtain_dep ⟨a,ar,Q,lq,xq⟩ := (ja_limit_l K lr lw _).mp xw
    obtain_dep ⟨i,ib,t,it,at'⟩ := (low a).mp ar
    obtain_dep ⟨T,U,tv,_,tu,lu⟩ := at_i ib it
    exact ⟨T,tv,U,tu,ja_value_trans_l K lu Q (ja_value_mem_l K at' lq lu) _ xq⟩
  · rintro ⟨D,dv,E,de,xe⟩
    obtain_dep ⟨i,ib,Q,lq,dq⟩ := (ja_limit_l K lb lv _).mp dv
    obtain_dep ⟨t,_,it⟩ := map.inject.1.2.2 i (sub _ (ja_value_ordinals_l K lb.1 lv _ ib))
    obtain_dep ⟨T,U,_,lt,tu,lu⟩ := at_i ib it
    have dt := ja_value_unique_l K lq lt ▸ dq
    have xu := ja_value_trans_l K lu E ((fin.member de tu).mp dt) _ xe
    exact (ja_limit_l K lr lw x).mpr ⟨t,step i t ib it,U,lu,xu⟩

omit vx in
/-- 内部后继以下的低编号，以及同一前驱的全部子集，一起送到目标层。 -/
theoremₛ Ra_delta_map_d.successor_image_l (hw : M.IsOmega ω) (ty : M.TransitiveSet Y)
    (co : Ra_cofinal_d Y j) (db : M.mem d b) (dd : Rd_entry_d d d' j) (vv : Rd_entry_d V V' j)
    (ht : Ra_height_d b V) (num : Ra_local_size_d d b V) (agree : Ra_agree_d d V X) :
    M.IsLimitOrdinal b' ∧ Ja_value_d B b' V' ∧ Ra_height_d b' V' ∧
      Ra_local_size_d d' b' V' ∧ Ra_agree_d d' V' Y := by
  obtain_dep ⟨_,_,_,hist,_⟩ := map.history_l Z fin (ja_value_trans_l K lx)
      (ja_value_closed_l K oa lx) lb.1 lv bb vv
  have ly := (ra_history_sound_l Z hist).1
  have height := map.height_l k bb vv ht
  have lim : M.IsLimitOrdinal b' := by
    transferₛ from lb via map.delta using [bb,k,KP.limit0_delta_l] reading KP.limit0_sat_l
  have small : Ra_local_size_d d' b' V' := by
    transferₛ from num via map.delta using [dd,bb,vv,ra_local_size_delta_l] reading ra_local_size_sat_l
  have db' := (fin.member dd bb).mp db
  refine ⟨lim,ly,height,small,(fin.member dd vv).mp agree.index,
    ty _ (map.inject.1.output_mem_of_pairMember vv),ja_enumerable_l Z hw lim ly height db' small,?_⟩
  intro y hy yd
  obtain_dep ⟨U,W,uw,yw⟩ := co y hy
  have sub := ja_value_trans_l K lx U (map.inject.1.input_mem_of_pairMember uw)
  have old : Ra_subset_cut_d U d V := fun t tu => agree.power t (sub t tu)
  have new : Ra_subset_cut_d W d' V' := by
    transferₛ from old via map.delta using [uw,dd,vv,ra_subset_cut_delta_l] reading ra_subset_cut_sat_l
  exact new y yw yd

omit oa lx lb lv vx bb fin in
theoremₛ Ra_delta_map_d.natural_l (hw : M.IsOmega ω) (tx : M.TransitiveSet X)
    (nw : M.mem n ω) (nx : M.mem n X) : Rd_entry_d n n j := by
  apply hw.induction (fun i => M.mem i X → Rd_entry_d i i j) ?_ ?_ ?_ n nw nx
  · obtainₛ P,read := ⟪i ∈ ω | i ∈ X → rd_entry0_sat_l(i,i,j)⟫
    exact ⟨P,read⟩
  · intro e empty ex
    obtain_dep ⟨v,_,ev⟩ := map.inject.1.2.2 e ex
    have zero : Num_d 0 e := empty
    have val : Num_d 0 v := by
      transferₛ from zero via map.delta using [ev,num0_delta_l,num0_closed_l 0 (.bound 0 : Term 1) rfl] reading num0_sat_l
    exact num_unique_l Z.1 val zero ▸ ev
  · intro i _ ih t step tt
    have ii := ih (tx _ tt _ step.predecessor_mem)
    obtain_dep ⟨v,_,tv⟩ := map.inject.1.2.2 t tt
    have next : M.SuccessorOf v i := by
      transferₛ from step via map.delta using [tv,ii] reading KP.succ0_sat_l
    exact next.eq Z.1 step ▸ tv

omit oa lx lb lv vx bb fin in
/-- 两个内部自然数之间的函数是位置表，任意有界嵌入都固定它。 -/
theoremₛ Ra_delta_map_d.positions_l (hw : M.IsOmega ω) (tx : M.TransitiveSet X)
    (wx : M.MemberSubset ω X) (mw : M.mem m ω) (nw : M.mem n ω)
    (fx : M.mem f X) (fn : Fn0_d m n f) : Rd_entry_d f f j := by
  obtain_dep ⟨g,_,fg⟩ := map.inject.1.2.2 f fx
  have fix i (iw : M.mem i ω) := map.natural_l Z hw tx iw (wx _ iw)
  have new : Fn0_d m n g := by
    transferₛ from fn via map.delta using [fix m mw,fix n nw,fg,fn0_delta_l] reading fn0_sat_l
  have eq : f = g := by
    refine fn.ext_l Z.1 new fun i im => ?_
    obtain_dep ⟨t,tn,it⟩ := fn.2.1 i im
    have ii := fix i ((hw.isOrdinal k).transitive m mw _ im)
    have tt := fix t ((hw.isOrdinal k).transitive n nw _ tn)
    refine ⟨t,it,?_⟩
    transferₛ from it via map.delta using [ii,tt,fg,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact eq.symm ▸ fg

omit oa lb bb in
theoremₛ Ra_image_union_d.pair_l (cl : Rd_closed_d W) (low : Ra_image_union_d j V W)
    (xw : M.mem x W) (yw : M.mem y W) :
    ∃ T U, M.mem T V ∧ Rd_entry_d T U j ∧ M.mem x U ∧ M.mem y U := by
  obtain_dep ⟨p,pw,tag⟩ := cl.exists_l k .pair xw yw xw
  obtain_dep ⟨D,dv,E,de,pe⟩ := (low p).mp pw
  obtain_dep ⟨T,tv,tr,dt⟩ := ja_transitive_enclosure_l Z lv dv
  obtain_dep ⟨U,_,tu⟩ := map.inject.1.2.2 T (ja_value_trans_l K lx _ vx _ tv)
  have tr' := fin.transitive tu tr
  have pu := tr' p (tr' E ((fin.member de tu).mp dt) _ pe)
  exact ⟨T,U,tv,tu,pu x ((tag x).mpr (.inl rfl)),pu y ((tag y).mpr (.inr rfl))⟩

omit oa lx vx bb in
theoremₛ Ra_image_union_d.height_l (ht : Ra_height_d b V) (sub : M.MemberSubset V X)
    (lr : M.IsLimitOrdinal ρ) (low : Ra_image_union_d j b ρ)
    (lw : Ja_value_d B ρ W) (span : Ra_image_union_d j V W) : Ra_height_d ρ W := by
  intro x
  refine ⟨fun xr => ⟨ja_value_ordinals_l K lr.1 lw x xr,lr.1.mem xr⟩,?_⟩
  rintro ⟨xw,ox⟩
  obtain_dep ⟨D,dv,E,de,xe⟩ := (span x).mp xw
  obtain_dep ⟨i,ib,T,lt,dt⟩ := (ja_limit_l K lb lv D).mp dv
  have tv := ja_value_mem_l K ib lt lv
  obtain_dep ⟨a,av,part⟩ := ja_ordinal_part_l Z lb.1 lv tv
  have ha : Ra_height_d a T := part
  have oa' := (ha.nonempty_limit_l Z (lb.1.mem ib) lt dt).1
  obtain_dep ⟨t,_,at'⟩ := map.inject.1.2.2 a (sub _ av)
  obtain_dep ⟨U,_,tu⟩ := map.inject.1.2.2 T (sub _ tv)
  have tr := fin.transitive tu (ja_value_trans_l K lt)
  exact (low x).mpr ⟨a,(ht a).mpr ⟨av,oa'⟩,t,at',(map.height_l k at' tu ha x).mpr
    ⟨tr _ ((fin.member de tu).mp dt) _ xe,ox⟩⟩

end YesMetaZFC.SetTheory.InnerModel
