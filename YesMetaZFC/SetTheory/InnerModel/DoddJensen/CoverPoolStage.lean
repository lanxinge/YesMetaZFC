import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPoolWitness

/-! # 同一 club 首缺口的完整生成与新鼠证书

沿用原始 club 谓词的两张截迹。前驱与后继的构造、可迭代性、可数完备性、
临界生成以及在每个新码上生成的短鼠，全部由同一个还原壳给出。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F X V T R Y H G a b L p : M.Domain}
  {Φ : List Lr_formula}

def Dj_fresh_stage_d (k : M.Models KP) (ω δ κ η B A S E R b Y v a H X : M.Domain) : Prop :=
  M.mem H Y ∧ M.mem H X ∧ Dj_no_collapse_d k η H ∧
  Dj_core_d k ω H ∧ Dj_core_d k ω X ∧ M.MemberSubset X Y ∧
  Dj_small_d k ω δ X ∧ Dj_small_d k ω δ H ∧
  ∃ c L G p, M.SuccessorOf c a ∧ M.MemberSubset c b ∧ Ja_value_d R c X ∧
    Ra_cut_d R H L ∧ Ra_cut_d R X G ∧ Ra_cut_d G H L ∧
    Dj_core_d k ω L ∧ Dj_core_d k ω G ∧
    Dj_iterable_d k δ H L ∧ Dj_iterable_d k δ X G ∧ Dj_cc_d ω δ L ∧ Dj_cc_d ω δ G ∧
    Ja_value_d G a H ∧ Ja_step_d G H X ∧ Ja_value_d G c X ∧
    Rd_triple_d p δ H L ∧ Dj_mouse_construct_d p S ∧ Dj_mouse_construct_d p E ∧
    ∀ ⦃u x⦄, M.mem u η → M.mem x X → Ra_bounded_d u x → ¬ M.mem x E →
      Ra_generated_d k ω G X δ x ∧ M.MemberSubset v u ∧ ¬ M.mem x A ∧ (M.mem u κ → ¬ M.mem x B) ∧
      ∃ s d Y V ρ q, Rd_triple_d s d Y V ∧ Dj_mouse1_d k ω d Y V ∧ M.mem u d ∧
        M.mem x Y ∧ M.SuccessorOf ρ u ∧ Dj_gen1_d k ω d Y V ρ q ∧
        Dj_short_d k ω η s ∧ ¬ M.mem s S ∧ Dj_mouse_construct_d s S ∧ Dj_mouse_construct_d s E ∧
        ∃ b N W, M.IsOrdinal b ∧ M.mem a b ∧ Dj_iterate_d k d Y V δ δ N W ∧
          Dj_iterable_d k δ N W ∧ Ja_value_d R b N ∧ Ra_cut_d R N W ∧
          Dj_core_d k ω N ∧ Dj_core_d k ω W ∧ M.mem x N ∧ M.mem H N ∧ M.MemberSubset X N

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



local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw

theoremₛ Dj_reduction_d.fresh_stage_l {v : D.Domain}
    (read : ∀ f ∈ dj_pool_tests, f ∈ Φ) (run : ∀ f ∈ dj_run_tests, f ∈ Φ)
    (cv : D.IsCardinal (kp_pair_l (ZF.modelsKP W)) v) (wv : M.mem ω v.val)
    (fix : Dj_fixed_d k ω v.val j A)
    (s : Dj_local_stage_d k ω δ Y V) (club : Oc_club_filter_d δ R)
    (ob : M.IsOrdinal b) (lev : Ja_value_d R b Y) (cut : Ra_cut_d R Y V)
    (gap : Ra_first_gap_d R η E a H X) (da : M.mem δ a) (ab : M.mem a b) :
    Dj_fresh_stage_d k ω δ κ η B A S E R b Y v.val a H X := by
  obtain_dep ⟨hy,hx,nc,ch,cx,xy,c,L,G,next,cb,lx,low,high,lh,cl,cg,il,it,cc,cg',
    old,step,lg,_⟩ := g.successor_l C hw inf hd bad s club ob lev cut gap da ab
  obtain_dep ⟨p,code⟩ := pc_triple_exists_l k δ H L
  obtain ⟨ps,pe⟩ := g.floor_seed_l C hw inf hd bad read run club gap low code
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have ed := g.toDj_lift_d.below_l Z hd
  obtain_dep ⟨u,ue,x,inX,rel,out⟩ := gap.new
  obtain ⟨_,sx,sh⟩ := gap.critical_l C hw wd ed old step it ue inX rel out
  refine ⟨hy,hx,nc,ch,cx,xy,sx,sh,c,L,G,p,next,cb,lx,low,high,lh,cl,cg,il,it,
    cc,cg',old,step,lg,code,ps,pe,?_⟩
  intro u x ue inX rel out
  obtain ⟨vu,xa,xb⟩ := g.fresh_bound_l C hw inf hd bad cv wv fix ue (cx.transitive_l Z inX) rel out
  exact ⟨(gap.critical_l C hw wd ed old step it ue inX rel out).1,vu,xa,xb,
    g.new_mouse_l C hw inf hd bad read club gap it ue inX rel out⟩

end YesMetaZFC.SetTheory.InnerModel
