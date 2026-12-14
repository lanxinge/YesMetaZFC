import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageReplay
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGeneratedCount

/-! # 共同 club 层中首缺口的可迭代后继

这里的生成界是 δ+1 而非 η+1。背景 club 谓词不必在 K；
改用在 K 的实际截迹后，再给出同一层的生成与可迭代性。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F X V T R Y H G a b : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
include hw inf hd

/-- 先在 Y 的 K 迹上作相对 J，随后取与背景 club 滤子相同的截迹。 -/
theoremₛ Dj_local_stage_d.initial_core_l
    (s : Dj_local_stage_d k ω δ Y V) (club : Oc_club_filter_d δ R)
    (ob : M.IsOrdinal b) (lev : Ja_value_d R b Y) (cut : Ra_cut_d R Y V)
    (oa : M.IsOrdinal a) (le : M.MemberSubset a b) (lx : Ja_value_d R a X)
    (dx : M.mem δ X) :
    Dj_core_d k ω X ∧ M.MemberSubset X Y ∧
      ∃ G, Ra_cut_d R X G ∧ Ra_cut_d V X G ∧ Dj_core_d k ω G ∧
        Dj_iterable_d k δ X G ∧ Dj_cc_d ω δ G ∧ Ja_value_d G a X := by
  have xy := ja_value_mono_l K le lx lev
  have same x (xx : M.mem x X) : M.mem x R ↔ M.mem x V :=
    ⟨cut.2 x (xy x xx),fun h => (cut.1 x h).2⟩
  have cx := s.2.1.jensen_l Z hw oa (ja_value_congr_l K oa lx same)
  obtain_dep ⟨G,tr⟩ := ra_cut_exists_l k R X
  have sub : Ra_cut_d V X G :=
    ⟨fun x h => ⟨(tr.1 x h).1,(same x (tr.1 x h).1).mp (tr.1 x h).2⟩,
      fun x xX h => tr.2 x xX ((same x xX).mpr h)⟩
  have reg := ZFC.hartogs_regular_l I C hw inf hd
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  exact ⟨cx,xy,G,tr,sub,s.2.1.cut_l Z hw cx sub,
    s.2.2.1.initial_l Z (dj_initial_of_cut_l Z oa ob le lx lev tr cut) dx,
    dj_club_cc_l C hw wd reg club tr,ja_value_trace_l K oa lx tr⟩

variable (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
include bad g

/-- 对每一份新码，先降到同一后继的实际截迹再生成。 -/
theoremₛ Dj_reduction_d.successor_l
    (s : Dj_local_stage_d k ω δ Y V) (club : Oc_club_filter_d δ R)
    (ob : M.IsOrdinal b) (lev : Ja_value_d R b Y) (cut : Ra_cut_d R Y V)
    (gap : Ra_first_gap_d R η E a H X) (da : M.mem δ a) (ab : M.mem a b) :
    M.mem H Y ∧ M.mem H X ∧ Dj_no_collapse_d k η H ∧
      Dj_core_d k ω H ∧ Dj_core_d k ω X ∧ M.MemberSubset X Y ∧
      ∃ c L G, M.SuccessorOf c a ∧ M.MemberSubset c b ∧ Ja_value_d R c X ∧
        Ra_cut_d R H L ∧ Ra_cut_d R X G ∧ Ra_cut_d G H L ∧
        Dj_core_d k ω L ∧ Dj_core_d k ω G ∧
        Dj_iterable_d k δ H L ∧ Dj_iterable_d k δ X G ∧ Dj_cc_d ω δ L ∧ Dj_cc_d ω δ G ∧
        Ja_value_d G a H ∧ Ja_step_d G H X ∧ Ja_value_d G c X ∧
        ∀ ⦃u x⦄, M.mem u η → M.mem x X → Ra_bounded_d u x → ¬ M.mem x E →
          ∃ r, M.SuccessorOf r δ ∧ Ra_generated_d k ω G X r x := by
  obtain_dep ⟨c,oc,ac⟩ := KP.ordinal_successor_l k gap.ordinal
  obtain_dep ⟨X',lx⟩ := ja_value_exists_l K R c
  obtain rfl := ja_step_unique_l K gap.step (ja_successor_l K gap.ordinal ac gap.level lx)
  have cb : M.MemberSubset c b := fun t tc =>
    ((ac t).mp tc).elim (ob.transitive a ab t) (fun e => (Z.1.eq_of_same_members t a e).symm ▸ ab)
  have dh := ja_value_ordinals_l K gap.ordinal gap.level δ da
  have dx := (ja_step_spec_l K gap.step).2.1 δ dh
  have ed := g.toDj_lift_d.below_l Z hd
  have eh := ja_value_ordinals_l K gap.ordinal gap.level η (gap.ordinal.transitive δ da η ed)
  obtain_dep ⟨cx,xy,G,tr,_,cg,it,cc,lg⟩ :=
    s.initial_core_l C hw inf hd club ob lev cut oc cb lx dx
  obtain_dep ⟨ch,_,L,low,_,cl,il,lc,_⟩ :=
    s.initial_core_l C hw inf hd club ob lev cut gap.ordinal (ob.transitive a ab) gap.level dh
  have hx := (ja_step_spec_l K gap.step).2.1
  have sub : Ra_cut_d G H L :=
    ⟨fun z h => ⟨(low.1 z h).1,tr.2 z (hx z (low.1 z h).1) (low.1 z h).2⟩,
      fun z zh h => low.2 z zh (tr.1 z h).2⟩
  have same z (zx : M.mem z X) : M.mem z R ↔ M.mem z G :=
    ⟨tr.2 z zx,fun h => (tr.1 z h).2⟩
  have lh := ja_value_congr_l K gap.ordinal gap.level fun z hz => same z (hx z hz)
  have step := ja_step_congr_l K gap.step fun t ht z hz => same z (ja_value_trans_l K lx t ht z hz)
  refine ⟨ja_value_mem_l K ab gap.level lev,(ja_step_spec_l K gap.step).2.2,
    g.floor_cardinal_l C hw inf hd bad gap eh,ch,cx,xy,c,L,G,ac,cb,lx,low,tr,sub,
    cl,cg,il,it,lc,cc,lh,step,lg,?_⟩
  intro u x ue inX rel out
  exact ja_new_generated_l Z hw hd.1 (fun z h => .inl ((club z).mp (tr.1 z h).2).1)
    gap.ordinal lh step dx inX (rel.mono_l (hd.1.transitive u (hd.1.transitive η ed u ue)))
    (fun xh => out (gap.old ue xh rel))

/-- 首缺口中的每一份新码都避开整个秩段 A。对第一遗漏基数 v 以下的界，
v 的遗传小集固定这一事实便足够；不需要把整个 κ 上的幂集都拉回。 -/
theoremₛ Dj_reduction_d.fresh_bound_l {v : D.Domain} {u x}
    (cv : D.IsCardinal (kp_pair_l (ZF.modelsKP W)) v) (wv : M.mem ω v.val)
    (fix : Dj_fixed_d k ω v.val j A) (ue : M.mem u η)
    (cx : Dj_core_d k ω x) (rel : Ra_bounded_d u x) (out : ¬ M.mem x E) :
    M.MemberSubset v.val u ∧ ¬ M.mem x A ∧ (M.mem u κ → ¬ M.mem x B) := by
  obtainₛ L,sq := ⟪u ×ₖ u⟫
  have loc := (ra_bounded_iff_l sq).mp rel
  have miss : ¬ M.mem x A := by
    intro xa
    obtain_dep ⟨y,xy⟩ := g.toLr_map_d.value_l (g.subLevel x xa)
    exact out (g.low_hered_l C hw inf hd bad ue sq loc xy (g.target x y xa xy))
  refine ⟨?_,miss,fun uk => g.toDj_lift_d.absent_code_l Z hw uk sq cx loc miss⟩
  have im := dj_core_inner_l Z ω
  have ov := (KP.kp_ord_image_l (ZF.modelsKP W) k Subtype.val im.inj im.full).mp cv.1
  have ou := g.height.mem ue
  rcases KP.ordinal_trichotomy_l k ov ou with eq | vu | uv
  · exact eq ▸ fun _ h => h
  · exact ou.transitive v.val vu
  let i : D.Domain := ⟨u,dj_core_ordinal_l Z u ou⟩
  exact (miss (fix x (dj_bounded_hered_l C hw wv cv (v := i) uv sq cx loc)).1).elim

end YesMetaZFC.SetTheory.InnerModel
