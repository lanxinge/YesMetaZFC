import YesMetaZFC.SetTheory.Descriptive.Topology.Continuous
import YesMetaZFC.SetTheory.Descriptive.Topology.Topology
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionIntersection
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite
open scoped YesMetaZFC.Tactic.Slim

/-! # 从连续函数取有限判定表

一行 (s,t) 表示读到 s 后，输出必须延长 t。扩张中只用表的相容性
为任意输入生成一个相容输出。地面上由连续性知道每一位都已被确定。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

structure Tj_table_d (ω F J : M.Domain) : Prop where
  space : Fseq_space_d I ω ω F
  graph : M.IsSetRelation I J
  bound : ∀ s t, Rd_entry_d s t J → M.mem s F ∧ M.mem t F
  compatible : ∀ s t u v, Rd_entry_d s t J → Rd_entry_d u v J → M.MemberSubset s u →
    ∃ y, Fn0_d ω ω y ∧ M.MemberSubset t y ∧ M.MemberSubset v y

set_predicate Tj_eval_d / tj_eval_m (J x y) in M :=
  ⟪∀ s t, Rd_entry_d(s,t,J) → s ⊆ x → t ⊆ y⟫

private set_predicate Tj_digit_d / tj_digit_m (J x i a) in M :=
  ⟪∃ s t, Rd_entry_d(s,t,J) ∧ s ⊆ x ∧ Rd_entry_d(i,a,t)⟫

variable {ω B F f J x y : M.Domain}

theoremₛ tj_table_l (base : Baire_d I ω B) (space : Fseq_space_d I ω ω F)
    (cont : Cont_d I F B f) :
    ∃ J, Tj_table_d Z ω F J ∧ ∀ x y, Rd_entry_d x y f → ∀ z, Fn0_d ω ω z →
      (Tj_eval_d J x z ↔ y = z) := by
  have hw := base.1
  obtainₛ J,rel,read := ⟪s, t ∈ F | Cov_d(f,t,s)⟫ using I
  refine ⟨J,⟨space,rel.1,fun s t h => ⟨((read s t).mp h).1,((read s t).mp h).2.1⟩,?_⟩,?_⟩
  · intro s t u v st uv su
    obtain ⟨uf,_,cv⟩ := (read _ _).mp uv
    obtain ⟨m,mw,fu⟩ := (space u).mp uf
    obtain ⟨o,_,ow⟩ := hw.1.1
    obtain ⟨x,fx,cut,_⟩ := ds_extend_l I Z hw mw fu ow
    obtain ⟨y,yb,xy⟩ := cont.1.2.2 x ((base.2 x).mpr fx)
    have ux := (ds_restrict_iff_l I fu fx.1).mp cut
    exact ⟨y,fn0_of_function_l k ((base.2 y).mp yb),
      ((read _ _).mp st).2.2 _ _ xy (fun p hp => ux _ (su _ hp)),cv _ _ xy ux⟩
  · intro x y xy z fz
    have fy := (base.2 y).mp (cont.1.output_mem_of_pairMember xy)
    constructor
    · intro h
      apply (fn0_of_function_l k fy).ext_l Z.1 fz
      intro i hi
      obtain ⟨m,mi,mw⟩ := hw.1.2 i hi
      obtain ⟨t,ft,cut,_⟩ := ds_prefix_l I Z hw fy mw
      have tf := (space t).mpr ⟨m,mw,ft⟩
      have ty := (ds_restrict_iff_l I ft fy.1).mp cut
      obtain ⟨s,sf,sx,cov⟩ := cont.2 _ _ _ xy tf ty
      have tz := h _ _ ((read _ _).mpr ⟨sf,tf,cov⟩) sx
      obtain ⟨a,_,ia⟩ := ft.2.2 i mi.predecessor_mem
      exact ⟨a,((cut.2 _ _).mp ia).2,ia.elim fun p hp => ⟨p,hp.1,tz _ hp.2⟩⟩
    · rintro rfl s t st sx
      exact ((read _ _).mp st).2.2 x _ xy sx

theoremₛ Tj_table_d.total_l (hw : M.IsOmega ω) (table : Tj_table_d Z ω F J)
    (fx : Fn0_d ω ω x) : ∃ y, Fn0_d ω ω y ∧ Tj_eval_d J x y := by
  classical
  obtain ⟨o,_,ow⟩ := hw.1.1
  have unique i a b (ia : Tj_digit_d J x i a) (ib : Tj_digit_d J x i b) : a = b := by
    obtain ⟨s,t,st,sx,it⟩ := ia
    obtain ⟨u,v,uv,ux,iv⟩ := ib
    obtain ⟨n,nw,fs⟩ := (table.space s).mp (table.bound _ _ st).1
    obtain ⟨m,mw,fu⟩ := (table.space u).mp (table.bound _ _ uv).1
    obtain ⟨y,fy,ty,vy⟩ : ∃ y, Fn0_d ω ω y ∧ M.MemberSubset t y ∧ M.MemberSubset v y := by
      rcases ds_prefix_compare_l I Z.1 (hw.isOrdinal k) nw mw fs fu (fn0_function_l k fx).1 sx ux with h | h
      · exact table.compatible _ _ _ _ st uv h
      · obtain ⟨y,fy,vy,ty⟩ := table.compatible _ _ _ _ uv st h
        exact ⟨y,fy,ty,vy⟩
    exact (fn0_function_l k fy).1.2 i a b (it.elim fun p hp => ⟨p,hp.1,ty _ hp.2⟩)
      (iv.elim fun p hp => ⟨p,hp.1,vy _ hp.2⟩)
  obtainₛ y,fy,read := ⟪i ∈ ω ↦ a ∈ ω |
    Tj_digit_d(J,x,i,a) ∨ (a = o ∧ ¬ ∃ b, Tj_digit_d(J,x,i,b))⟫ using I
  case total =>
    intro i _
    by_cases h : ∃ b, Tj_digit_d J x i b
    · exact h.imp fun _ hb => Or.inl hb
    · exact ⟨o,.inr ⟨rfl,h⟩⟩
  case unique =>
    rintro i _ a b (ha | ⟨ha,no⟩) (hb | ⟨hb,none⟩)
    · exact unique i a b ha hb
    · exact (none ⟨a,ha⟩).elim
    · exact (no ⟨b,hb⟩).elim
    · exact ha.trans hb.symm
  case bound =>
    rintro i a _ (⟨s,t,st,_,ia⟩ | ⟨rfl,_⟩)
    · obtain ⟨_,_,ft⟩ := (table.space t).mp (table.bound _ _ st).2
      exact ft.output_mem_of_pairMember ia
    · exact ow
  refine ⟨y,fn0_of_function_l k fy,fun s t st sx p hp => ?_⟩
  obtain ⟨n,nw,ft⟩ := (table.space t).mp (table.bound _ _ st).2
  obtain ⟨i,a,pair⟩ := ft.1.1 p hp
  have ia : Rd_entry_d i a t := ⟨p,pair,hp⟩
  have iw := hw.transitive k n nw i (ft.input_mem_of_pairMember ia)
  obtain ⟨q,qa,qy⟩ := (read _ _).mpr ⟨iw,.inl ⟨s,t,st,sx,ia⟩⟩
  exact kpair_unique_l M Z.1 qa pair ▸ qy

variable (ZN : N.Models ZF) (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "I₁" => kp_pair_l (ZF.modelsKP ZN)

include ei ef in
theoremₛ Tj_table_d.image_l (hw : M.IsOmega ω) (wn : N.IsOmega (e ω)) (tab : Tj_table_d Z ω F J) :
    Tj_table_d ZN (e ω) (e F) (e J) := by
  have mem {a b} := (@image_member_l M N e ei ef a b).mpr
  have edge := image_entries_l e ef tab.graph
  refine ⟨image_fseq_l Z ZN e ei ef hw wn tab.space,?_,?_,?_⟩
  · intro p hp
    obtain ⟨p,h,rfl⟩ := (ef _ _).mp hp
    obtain ⟨s,t,st⟩ := tab.graph _ h
    exact ⟨_,_,image_kpair_l e ef st⟩
  · intro s t st
    obtain ⟨s,t,h,rfl,rfl⟩ := (edge _ _).mp st
    exact ⟨mem (tab.bound _ _ h).1,mem (tab.bound _ _ h).2⟩
  · intro s t u v st uv su
    obtain ⟨s,t,h,rfl,rfl⟩ := (edge _ _).mp st
    obtain ⟨u,v,g,rfl,rfl⟩ := (edge _ _).mp uv
    obtain ⟨y,fy,ty,vy⟩ := tab.compatible _ _ _ _ h g ((image_subset_iff_l e ei ef).mp su)
    exact ⟨e y,(rq_fn_image_l Z ZN e ei ef _ _ _).mp fy,(image_subset_iff_l e ei ef).mpr ty,
      (image_subset_iff_l e ei ef).mpr vy⟩

end YesMetaZFC.SetTheory.LargeCardinal
