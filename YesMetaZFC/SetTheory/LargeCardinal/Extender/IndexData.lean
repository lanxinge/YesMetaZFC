import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedFloor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClubMap

/-! # 由一阶索引判据恢复支撑超幂
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d d' γ f y A V n h χ B L T K : M.Domain}

variable (l : M.Models KP) in
/-- 后继索引的一阶判据。只记录生成元上界、目标内部的后继计算，
以及每个目标点都有实际的有限支撑表示。 -/
set_predicate Eg_index_d / eg_index_m (ω X A γ Y j d d' χ L) in M using l,l.1,(kp_pair_l l) :=
  ⟪KP.ord0_sat_l(γ) ∧ InnerModel.ja_value_sat_l(A,L,X) ∧ InnerModel.ja_value_sat_l(A,γ,Y) ∧
    Ra_fin_map0_d(X,A,Y,A,j) ∧ wd_crit_sat_l(X,j,d,d') ∧
    d ∈ χ ∧ χ ∈ L ∧ Ra_card_d(L,Y) ∧ Ra_local_size_d(χ,L,Y) ∧ Eg_bound_d(ω,X,j,d,L,χ) ∧
    ∀ y ∈ Y, Eg_span_d(ω,X,j,d,L,y)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

include Z in
/-- 有限基的保持给出有界初等性。用代表函数值域取得共尾性，再由
临界点像的基数性和 χ 以下生成元上界推出 L ≤ j(d)。 -/
theoremₛ Eg_index_d.recover_l (hw : M.IsOmega ω)
    (idx : Eg_index_d k ω X A γ Y j d d' χ L) :
    Ra_delta_map_d k X Y j ∧ Ra_fin_map_d k X A Y A j ∧ M.MemberSubset L d' ∧
      Eg_hull_d ω X j d L Y := by
  haveₛ⟨og,lx,ly,f,crit,_,cl,card,num,bound,gen⟩ := idx
  have ol := card.2.1
  have fin := (ra_fin_map_iff_l k).mp f
  have ty := ja_value_trans_l K ly
  have emb := fin.delta_l Z ⟨L,ol,lx⟩ ty ⟨d,crit.source⟩
  have src := ja_generated_source_l Z hw ol lx crit.source
  have co : Ra_cofinal_d Y j := by
    intro y yy
    haveₛ⟨n,nw,_,_,rep⟩ := gen y yy
    haveₛ⟨T,V,_,tv,yv⟩ := rep.enclose_l Z hw src emb crit.image nw
    exact ⟨T,V,tv,yv⟩
  have lower := bound.below_l Z hw src emb crit cl
  have big := emb.card_l Z src.transitive co crit.image (crit.card_l Z emb (fun _ h => h) crit.source)
  have sub : M.MemberSubset L d' := by
    rcases KP.ordinal_trichotomy_l k ol crit.ordinal_image with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact crit.ordinal_image.transitive _ lt
    exact (big.2.2 χ lower (num _ gt)).elim
  haveₛ⟨B,h⟩ := eg_hull_l Z hw src emb crit ty sub
  have eq := Z.1.eq_of_same_members B Y fun y =>
    (h.read y).trans ⟨fun rep => rep.mem_l Z hw src emb crit.image ty,gen y⟩
  exact ⟨emb,fin,sub,eq ▸ h⟩

end YesMetaZFC.SetTheory.LargeCardinal
