import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPoolFloor

/-! # 首缺口两侧的鼠模型分离

同一份新码在由 u+1 生成的 η-短鼠里。把这只新鼠迭代到 δ 时，
它的高度严格超过前驱，而且仍含原来的码，不只是这个码的像。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F X V T R Y H G a b L p : M.Domain}
  {Φ : List Lr_formula}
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


theoremₛ Dj_reduction_d.new_mouse_l {u x}
    (read : ∀ f ∈ dj_pool_tests, f ∈ Φ) (club : Oc_club_filter_d δ R)
    (gap : Ra_first_gap_d R η E a H X) (it : Dj_iterable_d k δ X G)
    (ue : M.mem u η) (inX : M.mem x X) (rel : Ra_bounded_d u x) (out : ¬ M.mem x E) :
    ∃ s d Y V ρ q, Rd_triple_d s d Y V ∧ Dj_mouse1_d k ω d Y V ∧ M.mem u d ∧
      M.mem x Y ∧ M.SuccessorOf ρ u ∧ Dj_gen1_d k ω d Y V ρ q ∧
      Dj_short_d k ω η s ∧ ¬ M.mem s S ∧ Dj_mouse_construct_d s S ∧ Dj_mouse_construct_d s E ∧
      ∃ b N W, M.IsOrdinal b ∧ M.mem a b ∧ Dj_iterate_d k d Y V δ δ N W ∧
        Dj_iterable_d k δ N W ∧ Ja_value_d R b N ∧ Ra_cut_d R N W ∧
        Dj_core_d k ω N ∧ Dj_core_d k ω W ∧ M.mem x N ∧ M.mem H N ∧ M.MemberSubset X N := by
  obtainₛ Q',sq := ⟪u ×ₖ u⟫
  have lim := (g.toLr_map_d.limit_l Z hw g.image).mpr (bad.limit_l Z hw inf)
  have ed := g.toDj_lift_d.below_l Z hd
  have ud := hd.1.transitive η ed u ue
  have loc := (ra_bounded_iff_l sq).mp rel
  obtain_dep ⟨d,Y,V,m,uy,xy,ρ,q,suc,gen⟩ := loc.elim
    (it.ordinal_subset_mouse_l Z hw ud inX) (fun sub => it.relation_gen_l Z hw ud sq sub inX)
  obtain_dep ⟨s,tag⟩ := pc_triple_exists_l k d Y V
  have re := oc_succ_in_lim_l k lim ue suc
  have short : Dj_short_d k ω η s := ⟨d,Y,V,u,ρ,q,tag,m,re,suc,gen⟩
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have reg := ZFC.hartogs_regular_l I C hw inf hd
  obtain_dep ⟨ν,nd,big,sm,_⟩ := ZF.common_cardinal_l I Z hd.1 wd (hd.1.transitive η ed ρ re) wd
  obtain_dep ⟨N,W,move,iter,cut,b,ob,lev⟩ :=
    m.2.1.regular_iterate_l C hw reg wd nd (gen.2.2.2.bound_l C hw big sm) club
  obtain_dep ⟨T',rk⟩ := ZF.v_exists_l I Z (m.2.1.stage_l Z).ordinal
  have uv := ZF.v_ordinal_mem_l I Z rk uy
  have xv := loc.elim (v_subset_mem_l I rk uv)
    (v_subset_mem_l I rk (ZF.v_product_mem_l I Z rk (m.2.1.stage_l Z).limit_l uv uv sq))
  have xn := (move.low_rank_l Z (.inr rfl) rk x xv).mp xy
  have ab : M.mem a b := by
    rcases KP.ordinal_trichotomy_l k gap.ordinal ob with eq | lt | gt
    · exact (out (gap.old ue (ja_value_unique_l K (eq ▸ lev) gap.level ▸ xn) rel)).elim
    · exact lt
    exact (out (gap.old ue (ja_value_mono_l K (gap.ordinal.transitive _ gt) lev gap.level x xn) rel)).elim
  have miss : ¬ M.mem s S := by
    intro ss
    have sa := g.toDj_lift_d.pool_l C hw (bad.ordinal.transitive _ (bad.successor_below_l C hw inf hd) ω wd)
      rfl (bad.cardinal_l Z hw inf.1.1) g.basis g.pool
    have xa := g.transLevel Y (rd_triple_mem_l tag g.transLevel (sa s ss)).2.1 x xy
    obtain_dep ⟨y,e⟩ := g.toLr_map_d.value_l (g.subLevel x xa)
    exact out (g.low_hered_l C hw inf hd bad ue sq loc e (g.target _ _ xa e))
  have ps := g.span.front.missing_seed_l C hw g.height short miss
  obtain ⟨cn,cw⟩ := m.iterate_core_l Z hw hd.1 move
  refine ⟨s,d,Y,V,ρ,q,tag,m,uy,xy,suc,gen,short,miss,ps,
    ps.mono_l Z (g.seed_part_l C hw inf hd bad read),b,N,W,ob,ab,move,iter,lev,cut,
    cn,cw,xn,ja_value_mem_l K ab gap.level lev,?_⟩
  obtain_dep ⟨c,_,ac⟩ := KP.ordinal_successor_l k gap.ordinal
  obtain_dep ⟨X',lx⟩ := ja_value_exists_l K R c
  obtain rfl := ja_step_unique_l K gap.step (ja_successor_l K gap.ordinal ac gap.level lx)
  have cb : M.MemberSubset c b := fun t tc => ((ac t).mp tc).elim (ob.transitive a ab t)
    (fun e => (Z.1.eq_of_same_members t a e).symm ▸ ab)
  exact ja_value_mono_l K cb lx lev

end YesMetaZFC.SetTheory.InnerModel
