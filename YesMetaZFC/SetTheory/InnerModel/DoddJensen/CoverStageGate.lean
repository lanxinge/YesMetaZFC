import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageSelection

/-! # 在第一份 κ 码以前截取长超幂的真实库存层

此处不用 H 是模型或幂集封闭，也不令 H ∈ H。只把它的 κ 和 κ²
测试与较小的原像层逐字比较。该结论不同于先前的 η-首缺口。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ σ R E a H X Y V b N : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
include hw inf hd

theoremₛ Dj_local_stage_d.gate_l
    (s : Dj_local_stage_d k ω δ Y V) (club : Oc_club_filter_d δ R)
    (ob : M.IsOrdinal b) (lev : Ja_value_d R b Y) (cut : Ra_cut_d R Y V)
    (ks : M.SuccessorOf σ κ) (sd : M.mem σ δ)
    (gap : Ra_first_gap_d R σ E a H X) (da : M.mem δ a) (ab : M.mem a b)
    (nh : M.MemberSubset N H)
    (same : ∀ y, Ra_bounded_d κ y → (M.mem y N ↔ M.mem y E)) :
    Dj_core_d k ω H ∧ Dj_host_d κ H ∧ M.mem H Y ∧ M.mem H X ∧
    (∀ y, Ra_bounded_d κ y → (M.mem y H ↔ M.mem y E)) ∧
    Dj_core_d k ω X ∧ M.MemberSubset X Y ∧
    ∃ G, Dj_core_d k ω G ∧ Ra_cut_d R X G ∧ Dj_iterable_d k δ X G ∧ Dj_cc_d ω δ G ∧
      Ja_value_d G a H ∧ Ja_step_d G H X ∧ Dj_small_d k ω δ H ∧ Dj_small_d k ω δ X ∧
      (∃ x, M.mem x X ∧ Ra_bounded_d κ x ∧ ¬ M.mem x E) ∧
      ∀ x, M.mem x X → Ra_bounded_d κ x → ¬ M.mem x E → Ra_generated_d k ω G X δ x := by
  obtain_dep ⟨c,oc,ac⟩ := KP.ordinal_successor_l k gap.ordinal
  obtain_dep ⟨X',lx⟩ := ja_value_exists_l K R c
  obtain rfl := ja_step_unique_l K gap.step (ja_successor_l K gap.ordinal ac gap.level lx)
  have cb : M.MemberSubset c b := fun t tc =>
    ((ac t).mp tc).elim (ob.transitive a ab t) (fun e => (Z.1.eq_of_same_members t a e).symm ▸ ab)
  have dh := ja_value_ordinals_l K gap.ordinal gap.level δ da
  have hx := (ja_step_spec_l K gap.step).2.1
  have inX := (ja_step_spec_l K gap.step).2.2
  obtain_dep ⟨cx,xy,G,tr,_,cg,it,cc,_⟩ :=
    s.initial_core_l C hw inf hd club ob lev cut oc cb lx (hx _ dh)
  have iff' z (zx : M.mem z X) : M.mem z R ↔ M.mem z G :=
    ⟨tr.2 z zx,fun h => (tr.1 z h).2⟩
  have lh := ja_value_congr_l K gap.ordinal gap.level fun z hz => iff' z (hx z hz)
  have step := ja_step_congr_l K gap.step fun t ht z hz => iff' z (ja_value_trans_l K lx t ht z hz)
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  obtain_dep ⟨i,is,x,xx,bd,nx⟩ := gap.new
  obtain ⟨_,small,small'⟩ := gap.critical_l C hw wd sd lh step it is xx bd nx
  have kd := hd.1.transitive σ sd κ ks.predecessor_mem
  have kh := ja_value_trans_l K gap.level δ dh κ kd
  have ik : M.MemberSubset i κ := ((ks i).mp is).elim
    ((hd.1.mem kd).transitive i) (fun h => (Z.1.eq_of_same_members i κ h) ▸ fun _ h => h)
  exact ⟨cx.transitive_l Z inX,⟨kh,G,a,gap.ordinal,lh⟩,
    ja_value_mem_l K ab gap.level lev,inX,
    fun y hy => ⟨fun h => gap.old ks.predecessor_mem h hy,fun h => nh y ((same y hy).mpr h)⟩,
    cx,xy,G,cg,tr,it,cc,lh,step,small',small,⟨x,xx,bd.mono_l ik,nx⟩,
    fun _ h p n => (gap.critical_l C hw wd sd lh step it ks.predecessor_mem h p n).1⟩

end YesMetaZFC.SetTheory.InnerModel
