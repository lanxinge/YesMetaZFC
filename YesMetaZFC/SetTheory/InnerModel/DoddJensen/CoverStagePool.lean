import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageFloor

/-! # 同步逆坍塌中每个短鼠的迭代

只使用两个固定的公式，不为不同短鼠各预留一个目标。η 次迭代的载体
确实在原像域中，且其像是 τ 次迭代的载体。这里不把任意长度的迭代
与逆坍塌本身等同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U S P E F X V T R : M.Domain}
  {Φ : List Lr_formula}

variable (k : M.Models KP) in
set_predicate Dj_run_ready_d / dj_run_ready_m (i s) in M using k :=
  ⟪∃ Y V, Dj_target_d(i,s,Y,V)⟫

noncomputable def dj_run_tests : List Lr_formula :=
  [⟨2,dj_run_ready_m .newest (.bound 1),by simp -implicitDefEqProofs⟩,
   ⟨4,dj_target_m .newest (.bound 1) (.bound 2) (.bound 3),by simp -implicitDefEqProofs⟩]

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (hw : M.IsOmega ω)
variable (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include hw g

theoremₛ Dj_lift_d.run_target_l {s y}
    (read : ∀ f ∈ dj_run_tests, f ∈ Φ)
    (sy : Rd_entry_d s y j) (mouse : Dj_mouse_code_d k ω y) :
    ∃ N H N' H', Rd_entry_d N N' j ∧ Rd_entry_d H H' j ∧
      Dj_target_d k η s N H ∧ Dj_target_d k τ y N' H' ∧
      Dj_core_d k ω N' ∧ Dj_core_d k ω H' := by
  have m := g.toLr_map_d
  let J := rt_model_l B m.ne_l
  let p := (KPi.models_iff_l.mp m.native).1
  let i : J.Domain := ⟨η,m.src_l g.image⟩
  let a : J.Domain := ⟨s,m.src_l sy⟩
  let ρ : Env J 2 := ⟨Fin.cases i (fun _ => a),fun _ => i⟩
  let σ : Env M 2 := ⟨Fin.cases τ (fun _ => y),fun _ => τ⟩
  have eq := m.sat_l Z hw (read _ (List.mem_cons_self ..)) ρ σ
    (Fin.cases g.image (fun _ => sy))
  obtain_dep ⟨_,_,_,_,lim,_⟩ := g.slice
  have inner : Dj_run_ready_d p i a :=
    (dj_run_ready_sat_l p ρ .newest (.bound 1)).mp
      (eq.mpr ((dj_run_ready_sat_l k σ .newest (.bound 1)).mpr (mouse.target_l Z lim.1)))
  obtain_dep ⟨N,H,h⟩ := inner
  obtain_dep ⟨N',nn⟩ := m.value_l N.property
  obtain_dep ⟨H',hh⟩ := m.value_l H.property
  let e : Env J 4 := ⟨Fin.cases i (Fin.cases a (Fin.cases N (fun _ => H))),fun _ => i⟩
  let e' : Env M 4 := ⟨Fin.cases τ (Fin.cases y (Fin.cases N' (fun _ => H'))),fun _ => τ⟩
  have eq' := m.sat_l Z hw (read _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) e e'
    (Fin.cases g.image (Fin.cases sy (Fin.cases nn (fun _ => hh))))
  have target : Dj_target_d k τ y N' H' :=
    (dj_target_sat_l k e' .newest (.bound 1) (.bound 2) (.bound 3)).mp
      (eq'.mp ((dj_target_sat_l p e .newest (.bound 1) (.bound 2) (.bound 3)).mpr h))
  refine ⟨N.val,H.val,N',H',nn,hh,
    h.image_l p k Subtype.val (fun _ _ he => Subtype.ext he) (rt_model_full_l m.trans m.ne_l),target,?_⟩
  obtain_dep ⟨_,_,_,t,m₁⟩ := mouse
  obtain_dep ⟨_,_,_,_,t',b⟩ := target
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l t t'
  exact m₁.iterate_core_l Z hw lim.1 b

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
include hw inf hd bad g

theoremₛ Dj_reduction_d.pool_iterate_l {s d}
    (read : ∀ f ∈ dj_run_tests, f ∈ Φ)
    (club : Oc_club_filter_d δ R)
    (ss : M.mem s S) (tag : Rd_triple_d s d X V) :
    ∃ a N H, M.IsOrdinal a ∧ M.mem δ a ∧ Dj_iterate_d k d X V δ δ N H ∧
      Dj_iterable_d k δ N H ∧ Ja_value_d R a N ∧ Ra_cut_d R N H ∧
      Dj_no_collapse_d k η N ∧
      ∀ ⦃u x⦄, M.mem u η → M.mem x N → Ra_bounded_d u x → M.mem x E := by
  have m := g.toLr_map_d
  have sb := m.trans S (m.src_l g.pool) s ss
  obtain_dep ⟨y,sy⟩ := m.value_l sb
  have cy := ((g.basis y).mp ((m.mem_l Z hw sy g.pool).mp ss)).mouse_l
  obtain_dep ⟨Z₀,H₀,R₀,_,zr,_,first,_,cr,_⟩ := g.toDj_lift_d.run_target_l Z hw read sy cy
  obtain_dep ⟨_,_,_,tag₀,mouse⟩ := (g.span.front s ss).1.mouse_l
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l tag tag₀
  have it := mouse.2.1
  obtain_dep ⟨_,_,_,c,tag₁,short⟩ := first
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l tag tag₁
  have ec : M.MemberSubset η c := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,h,u⟩ := short
    exact ((dj_history0_iff_l k).mp h).index_bound_l Z it u.1
  have xb := (rd_triple_mem_l tag m.trans sb).2.1
  obtainₛ _, inc := ⟪X ↪ B⟫ using I via (m.trans X xb)
  obtain_dep ⟨_,size⟩ := g.size
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain_dep ⟨N,H,long,iter,cut,a,oa,lev⟩ := it.regular_iterate_l C hw
    (ZFC.hartogs_regular_l I C hw inf hd) wd md (ZF.exists_compositionInjection Z I inc size) club
  refine ⟨a,N,H,oa,dj_stage_index_l C hw inf hd oa lev (iter.stage_l Z).index,long,iter,lev,cut,
    g.iterate_no_collapse_l C hw inf hd bad zr cr short ec long,?_⟩
  intro u x ue xn bound
  obtainₛ Q',sq := ⟪u ×ₖ u⟫
  exact g.iterate_hered_l C hw inf hd bad zr cr short ec long ue sq
    ((ra_bounded_iff_l sq).mp bound) xn

omit hw inf hd bad g in
/-- 首次偏离 E 之后的所有层都含同一反例码。 -/
theoremₛ dj_floor_bound_l (Z : M.Models ZF) {b N a L Y}
    (gap : Ra_first_gap_d R η E a L Y) (ob : M.IsOrdinal b) (lev : Ja_value_d R b N)
    (old : ∀ ⦃u x⦄, M.mem u η → M.mem x N → Ra_bounded_d u x → M.mem x E) :
    M.MemberSubset b a ∧ M.MemberSubset N L := by
  let K := ZF.models_kpi_l Z
  have le : M.MemberSubset b a := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ob gap.ordinal with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact gap.ordinal.transitive b lt
    obtain_dep ⟨c,_,sc⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) gap.ordinal
    obtain_dep ⟨Y',ly⟩ := ja_value_exists_l K R c
    obtain rfl := ja_step_unique_l K gap.step (ja_successor_l K gap.ordinal sc gap.level ly)
    have cb : M.MemberSubset c b := fun t tc => ((sc t).mp tc).elim (ob.transitive a gt t)
      (fun e => (Z.1.eq_of_same_members t a e).symm ▸ gt)
    obtain_dep ⟨u,ue,x,xy,low,out⟩ := gap.new
    exact (out (old ue (ja_value_mono_l K cb ly lev x xy) low)).elim
  exact ⟨le,ja_value_mono_l K le lev gap.level⟩

theoremₛ Dj_reduction_d.pool_floor_l {a L Y}
    (read : ∀ f ∈ dj_run_tests, f ∈ Φ)
    (club : Oc_club_filter_d δ R) (gap : Ra_first_gap_d R η E a L Y) :
    ∀ s, M.mem s S → ∃ b N H, M.IsOrdinal b ∧ M.mem δ b ∧ M.MemberSubset b a ∧
      M.MemberSubset N L ∧ Dj_target_d k δ s N H ∧ Dj_iterable_d k δ N H ∧
      Ja_value_d R b N ∧ Ra_cut_d R N H ∧ Dj_no_collapse_d k η N := by
  intro s ss
  obtain_dep ⟨d,X,V,tag,_⟩ := (g.span.front s ss).1.mouse_l
  obtain_dep ⟨b,N,H,ob,db,long,it,lev,cut,nc,old⟩ :=
    g.pool_iterate_l C hw inf hd bad read club ss tag
  obtain ⟨ba,nl⟩ := dj_floor_bound_l Z gap ob lev old
  exact ⟨b,N,H,ob,db,ba,nl,⟨d,X,V,δ,tag,long⟩,it,lev,cut,nc⟩

end YesMetaZFC.SetTheory.InnerModel
