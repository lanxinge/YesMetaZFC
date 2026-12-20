import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveReturn

/-! # 同一不动点上检验测度程序

对一张代表的每个输入选取决定集。定义域严格小于 θ，故可以只取一个
公共不动点，同时满足所有源端计算和给定的目标端计算。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} {ω θ L V W F G v f η B j Y P U Y' P' F' G' : M.Domain} {ret : Bool}

variable (e : Extensional M) (ret : Bool) in
private set_predicate Dj_sample_row_d / dj_sample_row_m (C i W F G f) bound in M using e,ret :=
  ⟪∀ x, rd_entry0_sat_l(i,x,f) → Dj_sample_d(W,F,G,x,C)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_sampled_d.simultaneous_l (hw : M.IsOmega ω) (wt : M.mem ω θ)
    (reg : M.IsRegularCardinal I θ) (club : Oc_club_filter_d θ L) (pos : M.MemberSubset V L)
    (src : Dj_sampled_d ret V W F G) (vt : M.mem v θ) (fn : Fn0_d v W f) :
    ∃ H, Oc_club_d θ H ∧ ∀ i x, Rd_entry_d i x f → Dj_sample_d ret W F G x H := by
  let φ : BinarySchema 4 := ⟨closedₛ dj_sample_row_m ret⟩
  let ρ : Env M 4 := ⟨fun i => [W,F,G,f].get i,fun _ => f⟩
  have sat i A : φ.denote ρ i A ↔ Dj_sample_row_d ret A i W F G f := readₛ dj_sample_row_sat_l Z.1 ret _
  obtain_dep ⟨g,gn,read⟩ := ZFC.uniformize_formula_l I C φ ρ (X := v) (Y := V) (by
    intro i iv
    obtain_dep ⟨x,xw,ix⟩ := fn.2.1 i iv
    obtain_dep ⟨A,av,val⟩ := src x xw
    exact ⟨A,av,(sat i A).mpr fun y iy => (fn0_function_l k fn).1.2 _ _ _ ix iy ▸ val⟩)
  obtain_dep ⟨H,ch,all⟩ := oc_filter_small_inter_l C hw wt reg vt club
    ((fn0_of_function_l k gn).mono_target_l pos)
  refine ⟨H,ch,fun i x ix => ?_⟩
  obtain_dep ⟨A,_,ia⟩ := gn.2.2 i (fn.bound_l ix).1
  exact fun z zh => (sat i A).mp (read i A ia) x ix z (all i A ia z zh)

namespace Dj_regular_lift_d
variable {h : Dj_active_lift_m k ω η B j θ V W Y P} (r : Dj_regular_lift_d L h)
  (src : Dj_sampled_d ret V W F G) (dst : Dj_sampled_d ret U h.target.U F' G')
  (pos : M.MemberSubset V L) (pos' : M.MemberSubset U L)
include r

theoremₛ sample_point_l {H D} (ch : Oc_club_d θ H) (dl : M.mem D L) :
    ∃ z, M.mem z H ∧ M.mem z D ∧ Rd_entry_d z z h.target.g := by
  obtain_dep ⟨E,ce,fix⟩ := r.fixed
  obtain_dep ⟨_,A,ca,ad⟩ := (r.club D).mp dl
  obtain_dep ⟨B,cb,ab⟩ := oc_inter_club_l I Z h.omega r.uncountable r.regular ch ca
  obtain_dep ⟨K,ck,all⟩ := oc_inter_club_l I Z h.omega r.uncountable r.regular cb ce
  obtain_dep ⟨z,zk,_⟩ := ck.2 ω r.uncountable
  obtain ⟨zb,ze⟩ := (all z).mp zk
  obtain ⟨zh,za⟩ := (ab z).mp zb
  exact ⟨z,zh,ad z za,fix z ze⟩

include src dst pos pos'

/-- 常值参数的计算只需一个共同点，不要求整个运算图在常值映射的定义域中。 -/
theoremₛ sample_comm_l (fn : Fn0_d W W F) (fn' : Fn0_d h.target.U h.target.U F')
    (gn : Fn0_d W W G) (comm : Ra_comm_d h.target.g F F') :
    Ra_comm_d h.target.g G G' := by
  intro x a y b xa xy ab
  have xw := (gn.bound_l xy).1
  have au := h.target.map.inject.1.output_mem_of_pairMember xa
  obtain_dep ⟨A,av,left⟩ := src x xw
  obtain_dep ⟨D,du,right⟩ := dst a au
  obtain_dep ⟨_,H,ch,ha⟩ := (r.club A).mp (pos A av)
  obtain_dep ⟨z,zh,zd,zz⟩ := r.sample_point_l C ch (pos' D du)
  obtain_dep ⟨p,pw,xz⟩ := (h.target.base_l Z).closed.pair_l k xw (h.tall z (ch.1.1 z zh))
  obtain_dep ⟨q,qu,pq⟩ := h.target.map.inject.1.2.2 p pw
  have az : KPair_d M q a z := by
    transferₛ from xz via h.target.map.delta using [pq,xa,zz,kpair0_delta_l] reading kpair0_sat_l
  obtain_dep ⟨w,_,pw'⟩ := fn.2.1 p pw
  obtain_dep ⟨v,_,qv⟩ := fn'.2.1 q qu
  have wv := comm p q w v pq pw' qv
  obtain_dep ⟨c,_,yc⟩ := h.target.map.inject.1.2.2 y (gn.bound_l xy).2
  have hit := left z (ha z zh) w y ⟨p,pw,xz,pw'⟩ xy
  have obs : Dj_observe_d ret z a v c := by
    transferₛ from hit via h.target.map.delta using [zz,xa,wv,yc,dj_observe_delta_l]
  exact obs.unique_l Z.1 (right z zd v b ⟨q,qu,az,qv⟩ ab) ▸ yc

end Dj_regular_lift_d
end YesMetaZFC.SetTheory.InnerModel
