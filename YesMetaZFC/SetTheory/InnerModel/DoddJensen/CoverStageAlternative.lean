import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageReplay
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeedReserve

/-! # 从任意最小覆盖反例得到种子或严格的双像比较

第二支不假设层的存在、原像完整或迹可数完备。所有参数、迹和遗漏码
都出自同一张最终的逆坍塌图。两支都还须另行排除。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ R T : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ T)
  (no : ¬ Im_measurable_d Z) (extra : M.CardinalLessOrEqual I R μ)
local_alias "t" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
include hw inf wm hd bad no extra

theoremₛ Dj_failure_d.stage_replay_l (Φ : List Lr_formula) :
    (∃ i H, M.mem i δ ∧ Dj_local_seed_d k ω i δ H) ∨
    ∃ (G b Y V : D.Domain) (L κ η B j A Q U S P E F X W' : M.Domain),
      Oc_club_filter_d t G ∧ Dj_club_top_d l t G b Y V ∧
      Dj_local_stage_d k ω δ Y.val V.val ∧ Oc_club_filter_d δ L ∧
      Ja_value_d L b.val Y.val ∧ Ra_cut_d L Y.val V.val ∧ Dj_cc_d ω δ V.val ∧
      Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ ∧
      (∀ y, M.mem y T → ∃ x, Rd_entry_d x y j) ∧
      (∀ y, M.mem y R → ∃ x, Rd_entry_d x y j) ∧ ¬ Dj_agree_d k ω κ Q A ∧
      Rd_entry_d X Y.val j ∧ Rd_entry_d W' V.val j ∧
      Dj_core_d k ω X ∧ Dj_core_d k ω W' ∧ Dj_iterable_d k κ X W' ∧
      Ra_cut_d U X W' ∧ Dj_club_positive_d κ W' ∧ Dj_cc_d ω κ W' ∧
      (∀ u, M.mem u κ → ∀ q, M.IsCartesianProduct I q u u → ∀ x,
        (M.MemberSubset x u ∨ M.MemberSubset x q) → (M.mem x X ↔ M.mem x A)) ∧
      M.mem A Y.val ∧ M.mem E Y.val ∧ Ra_height_d η E ∧ Dj_elementary_d k ω X Y.val j ∧
      (M.mem X E ∧ Dj_small_d k ω κ X ∧ ∃ f, Dj_core_d k ω f ∧ M.IsRestrictionOf I f j X) ∧
      (M.mem W' E ∧ Dj_small_d k ω κ W' ∧ ∃ f, Dj_core_d k ω f ∧ M.IsRestrictionOf I f j W') ∧
      (∃ i d : D.Domain, D.IsCardinal J i ∧ D.IsHartogsNumber J d i ∧
        Dj_stage_front_d k ω μ δ κ η B j A S X Y.val i.val d.val) ∧
      (∃ Z₀ R₀ c H₀, Rd_entry_d Z₀ R₀ j ∧ Dj_core_d k ω R₀ ∧
        Dj_destination_d k δ Y.val V.val τ R₀ ∧ Dj_iterate_d k κ X W' η c Z₀ H₀ ∧ M.MemberSubset η c) ∧
      Dj_floor_test_d Z hw ⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ L δ η E S j ∧
      ∃ a N H, M.mem δ a ∧ M.mem a b.val ∧ M.mem N Y.val ∧ Dj_iterate_d k κ X W' δ δ N H ∧
        Dj_iterable_d k δ N H ∧ Ja_value_d L a N ∧ Ra_cut_d L N H ∧
        Dj_no_collapse_d k η N ∧
        (∀ ⦃u x⦄, M.mem u η → M.mem x N → Ra_bounded_d u x → M.mem x E) ∧
        ∃ x, Dj_core_d k ω x ∧ (M.MemberSubset x κ ∨ M.MemberSubset x Q) ∧
          M.mem x Y.val ∧ ¬ M.mem x N ∧ ¬ M.mem x A := by
  have reg := ZFC.hartogs_regular_l I C hw inf hd
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  rcases dj_local_club_l C hw wd (dj_core_regular_l C hw (v := t) reg) no with
    seed | ⟨G,b,Y,V,club,top,s⟩
  · exact .inl seed
  right
  obtain_dep ⟨L,ext⟩ := oc_club_filter_exists_l Z δ
  obtain ⟨ob,lev,cut,_,cc,pos⟩ := dj_core_club_l C hw (t := t) (F := G) (b := b)
    (y := Y) (v := V) wd reg club top ext
  obtain_dep ⟨R₀,cr,dst⟩ := s.destination_l Z hw bad.ordinal
  obtainₛ R₁,add := ⟪R ∪ {R₀}⟫
  obtain_dep ⟨R₂,low,inc,chart⟩ := dj_chart_reserve_l C hw inf hd
    ⟨δ,(s.2.2.1.stage_l Z).index⟩ (ZF.infinite_insert_l I Z hw inf extra add)
  obtain_dep ⟨R₃,low₃,inc₃,replay⟩ := bad.high_reserve_l C hw inf hd s ext low
  let q : Lr_formula := ⟨5,dj_destination_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4),
    by simp -implicitDefEqProofs⟩
  let p : Lr_formula := ⟨2,dj_club_positive_m .newest (.bound 1),by simp -implicitDefEqProofs⟩
  obtain_dep ⟨κ,η,B,j,A,Q,U,S,P,E,F,g,cover,hit,out,X,W',H,trace,xy,wv,cx,cw,sub,it,same,
    i,d,ci,nd,front⟩ := bad.stage_hull_l C hw inf wm hd no low₃ s (p :: q :: (Φ ++ dj_high_tests))
  have held y h := hit y (inc₃ y h)
  obtain_dep ⟨Z₀,zr⟩ := held _ (inc _ ((add _).mpr (.inr rfl)))
  have eq : H = V.val := Z.1.eq_of_same_members H V.val fun x =>
    ⟨fun h => (trace.1 x h).2,fun h => trace.2 x (cut.1 x h).1 h⟩
  have r : Rd_entry_d W' V.val j := eq ▸ wv
  obtain ⟨good,derived⟩ := g.toDj_lift_d.club_trace_l Z hw (List.mem_cons_self ..)
    pos r g.filter (it.stage_l Z) sub
  have wk := g.limit.1.transitive μ g.lower ω wm
  have actual := good.cc_l C hw g.limit.1 g.wide wk
  have old := g.toDj_lift_d.restrict_l (Ψ := Φ)
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h))))
  obtain_dep ⟨c,H₀,short,ec⟩ := g.toDj_lift_d.destination_l Z hw
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) xy r zr it dst
  obtain ⟨ay,ey,xE,wE⟩ := g.stage_graph_l C hw inf hd bad (b := b) (G := G) (Y := Y) (H := V)
    club top s xy r
  have elem := chart.elementary_l C hw g.toDj_hull_map_d held xy ⟨κ,(it.stage_l Z).index⟩
  obtain_dep ⟨a,N,H',ab,ny,long,iter,ln,cut',miss⟩ :=
    front.compare_l C hw inf hd old ext ob lev g.square xy it
  have da := dj_stage_index_l C hw inf hd (ob.mem ab) ln (iter.stage_l Z).index
  have floor := g.iterate_no_collapse_l C hw inf hd bad zr cr short ec long
  have early ⦃u x⦄ (ue : M.mem u η) (xn : M.mem x N) (bound : Ra_bounded_d u x) : M.mem x E := by
    obtainₛ Q',sq := ⟪u ×ₖ u⟫
    exact g.iterate_hered_l C hw inf hd bad zr cr short ec long ue sq
      ((ra_bounded_iff_l sq).mp bound) xn
  have test := replay g
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h)))) hit
  exact ⟨G,b,Y,V,L,κ,η,B,j,A,Q,U,S,P,E,F,X,W',club,top,s,ext,lev,cut,cc,
    {g with toDj_lift_d := old},cover,fun y hy => held y (inc y ((add y).mpr (.inl hy))),
    out,xy,r,cx,cw,it,derived,good,actual,same,ay,ey,g.part_height_l C hw inf hd bad,
    elem,xE,wE,⟨i,d,ci,nd,front⟩,⟨Z₀,R₀,c,H₀,zr,cr,dst,short,ec⟩,test,
    a,N,H',da,ab,ny,long,iter,ln,cut',floor,early,miss⟩

/-- 保留未显式请求重放的原接口。 -/
theoremₛ Dj_failure_d.stage_alternative_l (Φ : List Lr_formula) :
    (∃ i H, M.mem i δ ∧ Dj_local_seed_d k ω i δ H) ∨
    ∃ (G b Y V : D.Domain) (L κ η B j A Q U S P E F X W' : M.Domain),
      Oc_club_filter_d t G ∧ Dj_club_top_d l t G b Y V ∧
      Dj_local_stage_d k ω δ Y.val V.val ∧ Oc_club_filter_d δ L ∧
      Ja_value_d L b.val Y.val ∧ Ra_cut_d L Y.val V.val ∧ Dj_cc_d ω δ V.val ∧
      Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ ∧
      (∀ y, M.mem y T → ∃ x, Rd_entry_d x y j) ∧
      (∀ y, M.mem y R → ∃ x, Rd_entry_d x y j) ∧ ¬ Dj_agree_d k ω κ Q A ∧
      Rd_entry_d X Y.val j ∧ Rd_entry_d W' V.val j ∧
      Dj_core_d k ω X ∧ Dj_core_d k ω W' ∧ Dj_iterable_d k κ X W' ∧
      Ra_cut_d U X W' ∧ Dj_club_positive_d κ W' ∧ Dj_cc_d ω κ W' ∧
      (∀ u, M.mem u κ → ∀ q, M.IsCartesianProduct I q u u → ∀ x,
        (M.MemberSubset x u ∨ M.MemberSubset x q) → (M.mem x X ↔ M.mem x A)) ∧
      M.mem A Y.val ∧ M.mem E Y.val ∧ Ra_height_d η E ∧ Dj_elementary_d k ω X Y.val j ∧
      (M.mem X E ∧ Dj_small_d k ω κ X ∧ ∃ f, Dj_core_d k ω f ∧ M.IsRestrictionOf I f j X) ∧
      (M.mem W' E ∧ Dj_small_d k ω κ W' ∧ ∃ f, Dj_core_d k ω f ∧ M.IsRestrictionOf I f j W') ∧
      (∃ i d : D.Domain, D.IsCardinal J i ∧ D.IsHartogsNumber J d i ∧
        Dj_stage_front_d k ω μ δ κ η B j A S X Y.val i.val d.val) ∧
      (∃ Z₀ R₀ c H₀, Rd_entry_d Z₀ R₀ j ∧ Dj_core_d k ω R₀ ∧
        Dj_destination_d k δ Y.val V.val τ R₀ ∧ Dj_iterate_d k κ X W' η c Z₀ H₀ ∧ M.MemberSubset η c) ∧
      ∃ a N H, M.mem δ a ∧ M.mem a b.val ∧ M.mem N Y.val ∧ Dj_iterate_d k κ X W' δ δ N H ∧
        Dj_iterable_d k δ N H ∧ Ja_value_d L a N ∧ Ra_cut_d L N H ∧
        Dj_no_collapse_d k η N ∧
        (∀ ⦃u x⦄, M.mem u η → M.mem x N → Ra_bounded_d u x → M.mem x E) ∧
        ∃ x, Dj_core_d k ω x ∧ (M.MemberSubset x κ ∨ M.MemberSubset x Q) ∧
          M.mem x Y.val ∧ ¬ M.mem x N ∧ ¬ M.mem x A := by
  rcases bad.stage_replay_l C hw inf wm hd no extra Φ with seed |
    ⟨G,b,Y,V,L,κ,η,B,j,A,Q,U,S,P,E,F,X,W',club,top,s,ext,lev,cut,cc,g,cover,hit,out,
      xy,r,cx,cw,it,derived,good,actual,same,ay,ey,ht,elem,xE,wE,fr,dest,_,tail⟩
  · exact .inl seed
  exact .inr ⟨G,b,Y,V,L,κ,η,B,j,A,Q,U,S,P,E,F,X,W',club,top,s,ext,lev,cut,cc,g,cover,hit,out,
    xy,r,cx,cw,it,derived,good,actual,same,ay,ey,ht,elem,xE,wE,fr,dest,tail⟩

end YesMetaZFC.SetTheory.InnerModel
