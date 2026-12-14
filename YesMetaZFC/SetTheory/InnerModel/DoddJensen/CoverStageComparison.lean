import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageClub
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseRelation

/-! # 同一临界点的两种像并不相等

取壳图把 X 送到 Y；将 X 正规迭代到 δ 则只到 Y 的真初段。
缺少的码可以是二元关系，不假设它在 κ 上有界。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S X W Y R Q b i d : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

theoremₛ Dj_stage_front_d.compare_l (inf : M.IsInfiniteCardinal I ω μ)
    (hd : M.IsHartogsNumber I δ μ) (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (club : Oc_club_filter_d δ R) (ob : M.IsOrdinal b) (lev : Ja_value_d R b Y)
    (sq : M.IsCartesianProduct I Q κ κ) (xy : Rd_entry_d X Y j)
    (it : Dj_iterable_d k κ X W) (front : Dj_stage_front_d k ω μ δ κ η B j A S X Y i d) :
    ∃ a T V, M.mem a b ∧ M.mem T Y ∧ Dj_iterate_d k κ X W δ δ T V ∧
      Dj_iterable_d k δ T V ∧ Ja_value_d R a T ∧ Ra_cut_d R T V ∧
      ∃ x, Dj_core_d k ω x ∧ (M.MemberSubset x κ ∨ M.MemberSubset x Q) ∧
        M.mem x Y ∧ ¬ M.mem x T ∧ ¬ M.mem x A := by
  obtainₛ _, inc := ⟪X ↪ B⟫ using I via (g.trans X (g.toLr_map_d.src_l xy))
  obtain_dep ⟨_,size⟩ := g.size
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain_dep ⟨T,V,move,r,cut,a,oa,lt⟩ := it.regular_iterate_l C hw
    (ZFC.hartogs_regular_l I C hw inf hd) wd md (ZF.exists_compositionInjection Z I inc size) club
  obtain_dep ⟨_,_,ik,_,_,_,_,_,_,⟨H,x,prod,localize,cx,xY,na,nx,_⟩,_⟩ := front
  have low : M.MemberSubset x κ ∨ M.MemberSubset x Q := by
    rcases localize with xi | xh
    · exact .inl fun p px => ik p (xi p px)
    right
    intro p px
    obtain_dep ⟨s,si,t,ti,st⟩ := (prod p).mp (xh p px)
    exact (sq p).mpr ⟨s,ik s si,t,ik t ti,st⟩
  have nt : ¬ M.mem x T := fun xt => nx (low.elim
    (fun sub => (move.subsets_l Z sub).mpr xt) (fun sub => move.relation_back_l Z sq sub xt))
  have ab : M.mem a b := by
    rcases KP.ordinal_trichotomy_l k oa ob with eq | lt' | gt
    · exact (nt (ja_value_mono_l K (eq ▸ fun _ h => h) lev lt x xY)).elim
    · exact lt'
    exact (nt (ja_value_mono_l K (oa.transitive b gt) lev lt x xY)).elim
  exact ⟨a,T,V,ab,ja_value_mem_l K ab lt lev,move,r,lt,cut,x,cx,low,xY,nt,na⟩

end YesMetaZFC.SetTheory.InnerModel
