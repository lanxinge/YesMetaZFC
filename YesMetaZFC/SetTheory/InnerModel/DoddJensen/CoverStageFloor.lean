import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageSynchronize
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateCollapse
import YesMetaZFC.SetTheory.Card.Arithmetic.Equinumerosity

/-! # 同步迭代之后的不可压缩性

秩恰好到达 η 的关系不能一律断言属于 E。但若它是注入 η 到某个
较小序数的函数，向 η 次迭代读回后，仍可用目标在 K 中的基数性排除。
对于以 E 为参照的第一个遗漏层，再利用层内关系编码得到遗传识别的一个方向。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U S P E F X V Y W' T R : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
include hw inf hd

/-- 宏索引的下界不能单凭层内序数就宣布，需先检查 ω 倍的大小。 -/
theoremₛ dj_stage_index_l {a N}
    (oa : M.IsOrdinal a) (lev : Ja_value_d R a N) (dn : M.mem δ N) : M.mem δ a := by
  apply Classical.byContradiction
  intro no
  have sub : M.MemberSubset a δ := by
    rcases KP.ordinal_trichotomy_l k hd.1 oa with eq | da | ad
    · exact eq ▸ fun _ h => h
    · exact (no da).elim
    exact hd.1.transitive a ad
  obtain_dep ⟨θ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa
  have dt := (ja_height_l Z hw oa mul lev δ).mpr ⟨dn,hd.1⟩
  obtain_dep ⟨u,ua,z,m,r,rw,add⟩ := (ZF.ordinalMultiplication_mem_iff Z I
    (hw.isOrdinal k) oa mul).mp dt
  obtain_dep ⟨s,sd,us⟩ := (ZFC.hartogs_regular_l I C hw inf hd).isLimitOrdinal.2.2 u (sub u ua)
  have os := hd.1.mem sd
  obtain_dep ⟨t,mt,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω os
  have dd : M.mem δ t := (ZF.ordinalMultiplication_mem_iff Z I
    (hw.isOrdinal k) os mt).mpr ⟨u,us,z,m,r,rw,add⟩
  obtainₛ p,sq := ⟪ω ×ₖ s⟫
  obtain_dep ⟨_,eq'⟩ := (ZF.equinumerous_cartesianProduct_ordinalMultiplication Z I
    (hw.isOrdinal k) os sq mt).symm Z I
  obtain_dep ⟨_,inj⟩ := ZF.infinite_product_l I Z hw inf inf.2 ((hd.2 s os).mp sd) sq
  exact KP.mem_irrefl_d k δ (hd.1.transitive t
    ((hd.2 t (ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) os mt)).mpr
      (ZF.exists_compositionInjection Z I eq'.1 inj)) δ dd)

variable (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
include bad g

theoremₛ Dj_reduction_d.iterate_no_collapse_l {d a N H L J'}
    (nr : Rd_entry_d N R j) (cr : Dj_core_d k ω R)
    (left : Dj_iterate_d k d X W' η a N H) (ea : M.MemberSubset η a)
    (right : Dj_iterate_d k d X W' δ δ L J') : Dj_no_collapse_d k η L := by
  intro b be f fl inj
  have st := left.stage_l
  obtain_dep ⟨G,rank⟩ := ZF.v_exists_l I Z st.ordinal
  have below u (ue : M.mem u η) := ZF.v_ordinal_mem_l I Z rank (ea u ue)
  have small : M.MemberSubset f G := by
    intro z zf
    obtain_dep ⟨u,v,uv⟩ := inj.1.1.1 z zf
    have p : Rd_entry_d u v f := ⟨z,uv,zf⟩
    exact ZF.v_kpair_mem_l Z st.limit_l rank (below u (inj.1.input_mem_of_pairMember p))
      (below v (g.height.transitive b be v (inj.1.output_mem_of_pairMember p))) uv
  have fn := left.later_rank_l Z (g.toDj_lift_d.below_l Z hd) right rank small fl
  exact g.toDj_lift_d.no_collapse_l Z hw rfl (bad.cardinal_l Z hw inf.1.1) nr cr b be f fn inj

theoremₛ Dj_reduction_d.part_height_l : Ra_height_d η E := by
  have m := g.toLr_map_d
  have ct := bad.cardinal_l Z hw inf.1.1
  obtain_dep ⟨_,_,_,_,lim,_,_⟩ := g.slice
  intro x
  constructor
  · intro xe
    obtain_dep ⟨y,xy⟩ := m.value_l (m.trans η (m.src_l g.image) x xe)
    have yt := (m.mem_l Z hw xy g.image).mp xe
    let i : D.Domain := ⟨y,dj_core_ordinal_l Z y (lim.1.mem yt)⟩
    have im := dj_core_inner_l Z ω
    have lt := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := t)).mpr lim
    obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J W ct
    have yh := ZF.h_ordinal_l J W lt hh (show D.mem i t from yt)
    exact ⟨(m.mem_l Z hw xy g.part).mpr ((g.targetPart y).mpr
      ((dj_region_l Z hw hh y).mp yh)),g.height.mem xe⟩
  · rintro ⟨xe,ox⟩
    have ne : ¬ M.mem η E := by
      intro ee
      obtain_dep ⟨V',rank⟩ := ZF.v_exists_l I Z bad.ordinal
      have tf := (m.mem_l Z hw g.image g.part).mp ee
      have tv := ((g.targetPart τ).mp tf).rank_l Z hw ct rank
      exact KP.mem_irrefl_d k τ (KP.v_ordinal_height_l k rank bad.ordinal tv)
    rcases KP.ordinal_trichotomy_l k ox g.height with eq | lt | gt
    · exact (ne (eq ▸ xe)).elim
    · exact lt
    exact (ne (g.sourceTrans x xe η gt)).elim

theoremₛ Dj_reduction_d.floor_small_l {a H L b f x}
    (gap : Ra_first_gap_d R η E a H L) (be : M.mem b η)
    (tr : M.TransitiveSet x) (xh : M.mem x H) (fh : M.mem f H)
    (inj : M.IsSetInjectionFromTo I f x b) : M.mem x E := by
  have ct := bad.cardinal_l Z hw inf.1.1
  obtain_dep ⟨_,_,_,sub,se,pe,iso⟩ := gap.code_l Z be tr xh fh inj
  obtain_dep ⟨_,_,β,H',bb,th,tr',small⟩ :=
    g.toDj_lift_d.collapse_l Z hw rfl ct be sub (g.subPart _ se) (g.subPart _ pe) iso
  have bt := (g.toLr_map_d.mem_l Z hw bb g.image).mp be
  let u : D.Domain := ⟨β,dj_core_ordinal_l Z β (bad.ordinal.mem bt)⟩
  let y : D.Domain := ⟨H',small.1⟩
  have ty : D.TransitiveSet y := fun z zy w wz => tr' z.val zy w.val wz
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨_,_,_,_,lim,_⟩ := g.slice
  have lt := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := t)).mpr lim
  obtain_dep ⟨M',hh⟩ := ZF.h_exists_l J W ct
  have yh := (hh y).mpr (ZF.hmem_of_subset_l J W lt ty (fun _ h => h)
    (μ := u) bt (dj_small_core_l Z hw (a := y) (d := u) small))
  exact (g.toLr_map_d.mem_l Z hw th g.part).mpr
    ((g.targetPart _).mpr ((dj_region_l Z hw hh H').mp yh))

theoremₛ Dj_reduction_d.floor_cardinal_l {a H L}
    (gap : Ra_first_gap_d R η E a H L) (eh : M.mem η H) : Dj_no_collapse_d k η H := by
  intro u ue f fh inj
  have ee := g.floor_small_l C hw inf hd bad gap ue g.height.transitive eh fh inj
  exact KP.mem_irrefl_d k η ((g.part_height_l C hw inf hd bad η).mpr ⟨ee,g.height⟩)

end YesMetaZFC.SetTheory.InnerModel
