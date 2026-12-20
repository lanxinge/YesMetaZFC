import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseLow
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateReserve
import YesMetaZFC.Model.SetTheory.LevyReflection.Intersection

/-! # 为首只短鼠的全部后续迭代预留坐标

早期参数为生成界、原像基族和一次初始移动的位置。初始移动后的临界点
不低于生成界。反证可以取自此后任意一站，只保留一份反证用到的目标坐标。
另把原鼠前 ω 个临界点的逐点像作为一个对象加入壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω η τ S T n ν s d X U B j P O : M.Domain}

section
variable (l : M.Models KP)

set_predicate Dj_mouse_at_d / dj_mouse_at_m (s n d X U) in M using l :=
  ⟪∃ D Y V, Rd_triple_d(s,D,Y,V) ∧ Dj_iterate_d(D,Y,V,n,d,X,U)⟫

set_predicate Dj_mouse_scan_d / dj_mouse_scan_m (ω τ T ν B j O) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ η S n s d X U, rd_entry0_sat_l(η,τ,j) ∧ rd_entry0_sat_l(S,T,j) ∧ rd_entry0_sat_l(n,ν,j) ∧
    Dj_first_d(ω,η,S,s) ∧ Dj_mouse_at_d(s,n,d,X,U) ∧ η ⊆ d ∧
    ∃ i b Y V L r w, Dj_iterate_d(d,X,U,i,b,Y,V) ∧ Dj_table_domain_d(η,B,Y,L) ∧
      Formula.satisfies_isRestriction_iff(r,j,L) ∧ Dj_gap_bad_d(ω,η,Y,r,w,O)⟫

set_predicate Dj_mouse_reserve_d / dj_mouse_reserve_m (ω τ T ν B j O) in M using l :=
  ⟪Dj_mouse_scan_d(ω,τ,T,ν,B,j,O) ∨
    ((¬ ∃ C, Dj_mouse_scan_d(ω,τ,T,ν,B,j,C)) ∧ ∀ x, x ∉ O)⟫

set_predicate Dj_critical_line_d / dj_critical_line_m (ω τ T j f) in M using l,l.1 :=
  ⟪Fn0_d(ω,τ,f) ∧ ∃ η S s D Y V, rd_entry0_sat_l(η,τ,j) ∧ rd_entry0_sat_l(S,T,j) ∧
    Dj_first_d(ω,η,S,s) ∧ Rd_triple_d(s,D,Y,V) ∧
    ∀ i ∈ ω, ∃ a ∈ η, ∃ b ∈ τ, Dj_index_value_d(D,Y,V,i,a) ∧ rd_entry0_sat_l(a,b,j) ∧ rd_entry0_sat_l(i,b,f)⟫

end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_mouse_at_d.unique_l {e Y V} (p : Dj_mouse_at_d k s n d X U)
    (q : Dj_mouse_at_d k s n e Y V) : d = e ∧ X = Y ∧ U = V := by
  obtain_dep ⟨_,_,_,code,run⟩ := p
  obtain_dep ⟨_,_,_,code',run'⟩ := q
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l code code'
  exact run.unique_l Z run'

theoremₛ Dj_mouse_at_d.stage_l (mouse : Dj_mouse_code_d k ω s)
    (p : Dj_mouse_at_d k s n d X U) : Dj_iterable_d k d X U ∧ M.MemberSubset U X := by
  obtain_dep ⟨_,_,_,code,m⟩ := mouse
  obtain_dep ⟨_,_,_,tag,run⟩ := p
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l tag code
  refine ⟨run.iterable_l Z m.2.1,?_⟩
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,rec',tip⟩ := run
  exact (((dj_history0_iff_l k).mp rec').trace_model_l Z m.2.2.1 tip).2.2.1

theoremₛ dj_mouse_reserve_l (hw : M.IsOmega ω) (τ T ν B j : M.Domain) :
    ∃ O, Dj_mouse_reserve_d k ω τ T ν B j O ∧ M.CardinalLessOrEqual I O ω := by
  by_cases h : ∃ O, Dj_mouse_scan_d k ω τ T ν B j O
  · obtain_dep ⟨O,scan⟩ := h
    refine ⟨O,.inl scan,?_⟩
    have ex : ∃ η Y r w, Dj_gap_bad_d ω η Y r w O := by balance via [scan]
    obtain_dep ⟨_,_,_,_,bad⟩ := ex
    obtain_dep ⟨_,_,raw,fn,_,pts⟩ := dj_gap_bad_iff_l.mp bad
    obtain_dep ⟨C,read,sm⟩ := raw.points_l Z hw fn
    exact (Z.1.eq_of_same_members C O fun x => (read x).trans (pts x).symm) ▸ sm
  · obtainₛ O,zero := ⟪∅[M]⟫
    exact ⟨O,.inr ⟨h,zero⟩,ZF.exists_inclusionInjection Z I fun x hx => (zero x hx).elim⟩

end

theoremₛ Dj_mouse_reserve_d.inside_l {l : M.Models KP} {W} (tr : M.TransitiveSet W)
    (pw : M.MemberSubset P W) (inv : Lr_inverse_d l P B j)
    (res : Dj_mouse_reserve_d l ω τ T ν B j O) : M.MemberSubset O W := by
  intro y yo
  have scan := res.resolve_right fun h => h.2 y yo
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cut,bad⟩ := scan
  obtain_dep ⟨_,_,raw,fn,_,pts⟩ := dj_gap_bad_iff_l.mp bad
  obtain_dep ⟨i,_,p,_,ip,tag⟩ := (pts y).mp yo
  obtain_dep ⟨x,px⟩ := (raw.domain p).mp (fn.bound_l ip).2
  have vp := inv.2.1.1.output_mem_of_pairMember ((cut.2 _ _).mp x.move).2
  exact (kpair_injective_l M px tag).2 ▸ tr x.image (pw x.image vp) x.pt x.index

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inj : M.IsSetInjectionFromTo I j B P)
include hw inj

theoremₛ Dj_critical_line_d.unique_l {f g} (a : Dj_critical_line_d k ω τ T j f)
    (b : Dj_critical_line_d k ω τ T j g) : f = g := by
  obtain_dep ⟨fn,η,S,s,D,Y,V,et,st,first,code,read⟩ := a
  obtain_dep ⟨gn,_,_,_,_,_,_,et',st',first',code',read'⟩ := b
  obtain rfl := inj.2 _ _ _ et' et
  obtain rfl := inj.2 _ _ _ st' st
  obtain rfl := first'.unique_l C hw first
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l code' code
  refine fn.ext_l Z.1 gn ?_
  intro i iw
  obtain_dep ⟨x,_,u,_,⟨_,_,_,_,_,_,step,h,ix⟩,xu,iu⟩ := read i iw
  obtain_dep ⟨y,_,v,_,val,yv,iv⟩ := read' i iw
  have run := (dj_history0_iff_l k).mp h
  obtain rfl := run.index_function.2 _ _ _ ix ((run.index_value_iff_l Z step.predecessor_mem).mp val)
  exact ⟨v,inj.1.1.2 _ _ _ xu yv ▸ iu,iv⟩

/-- 预留时可以改变迭代长度。首只短鼠及给定位置的迭代根均不变。 -/
theoremₛ Dj_mouse_reserve_d.replay_l {i b Y V L r w F}
    (res : Dj_mouse_reserve_d k ω τ T ν B j O)
    (et : Rd_entry_d η τ j) (st : Rd_entry_d S T j) (nv : Rd_entry_d n ν j)
    (first : Dj_first_d k ω η S s) (move : Dj_mouse_at_d k s n d X U) (ed : M.MemberSubset η d)
    (next : Dj_iterate_d k d X U i b Y V) (dom : Dj_table_domain_d η B Y L)
    (cut : M.IsRestrictionOf I r j L) (bad : Dj_gap_bad_d ω η Y r w F) :
    ∃ a c H W E q z, Dj_iterate_d k d X U a c H W ∧ Dj_table_domain_d η B H E ∧
      M.IsRestrictionOf I q j E ∧ Dj_gap_bad_d ω η H q z O := by
  have scan : Dj_mouse_scan_d k ω τ T ν B j F :=
    ⟨η,S,n,s,d,X,U,et,st,nv,first,move,ed,i,b,Y,V,L,r,w,next,dom,cut,bad⟩
  obtain_dep ⟨_,_,_,_,_,_,_,et',st',nv',first',move',_,rest⟩ :=
    res.resolve_right fun h => h.1 ⟨F,scan⟩
  obtain rfl := inj.2 _ _ _ et' et
  obtain rfl := inj.2 _ _ _ st' st
  obtain rfl := inj.2 _ _ _ nv' nv
  obtain rfl := first'.unique_l C hw first
  obtain ⟨rfl,rfl,rfl⟩ := move'.unique_l Z move
  exact rest

end YesMetaZFC.SetTheory.InnerModel
