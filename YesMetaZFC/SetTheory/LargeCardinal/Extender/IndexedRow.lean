import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexData
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedFamily
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge

/-! # 后继索引扩张子行的一阶编码
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S j d γ x y b A h F χ B L K : M.Domain}

variable (l : M.Models KP) in
/-- 行的完整数据。B 是供体上的谓词，索引超幂的谓词 A
只需在本行的初段上与 B 相同。 -/
set_predicate Eg_row_at_d / eg_row_at_m (ω B d L F X A χ) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ γ Y j b S, Eg_index_d(ω,X,A,γ,Y,j,d,b,χ,L) ∧ Ra_height_part_d(L,X) ∧
    (∀ x ∈ X, x ∈ B ↔ x ∈ A) ∧ Fseq_space_d(ω,L,S) ∧ Es_family_d(j,d,L,S,F)⟫

variable (l : M.Models KP) in
set_predicate Eg_row_d / eg_row_m (ω B d L F) in M using l,l.1 :=
  ⟪∃ X A χ, Eg_row_at_d(ω,B,d,L,F,X,A,χ)⟫

variable (l : M.Models KP) in
/-- 已有索引超幂的表示可直接写入一阶判据。 -/
theoremₛ Eg_hull_d.index_data_l (og : M.IsOrdinal γ)
    (lx : InnerModel.Ja_value_d A L X) (ly : InnerModel.Ja_value_d A γ Y)
    (fin : Ra_fin_map_d l X A Y A j) (crit : Wd_crit_d (kp_pair_l l) X j d b)
    (dc : M.mem d χ) (cl : M.mem χ L) (card : Ra_card_d L Y)
    (num : Ra_local_size_d χ L Y) (bound : Eg_bound_d ω X j d L χ)
    (hull : Eg_hull_d ω X j d L Y) : Eg_index_d l ω X A γ Y j d b χ L :=
  ⟨og,lx,ly,(ra_fin_map_iff_l l).mpr fin,crit,dc,cl,card,num,bound,fun y => (hull.read y).mp⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 对给定索引图实际构造全部支撑的测度。高度由后继索引推出。 -/
theoremₛ Eg_index_d.row_l (hw : M.IsOmega ω) (idx : Eg_index_d k ω X A γ Y j d b χ L)
    (acc : Ra_acceptable_d k A L) (same : ∀ x, M.mem x X → (M.mem x B ↔ M.mem x A)) :
    ∃ F, Eg_row_at_d k ω B d L F X A χ ∧ Eg_trace_d ω d L X j F := by
  haveₛ⟨map,fin,_,hull⟩ := idx.recover_l Z hw
  haveₛ⟨og,lx,ly,_,crit,dc,cl,card,num,bound,_⟩ := id idx
  haveₛ⟨_,ht,_⟩ := hull.indexed_floor_l Z hw og ly lx acc cl card num map fin crit dc bound
  haveₛ⟨S,seq⟩ := ZF.fseq_space_exists_l I Z hw L
  haveₛ⟨F,fam⟩ := es_family_exists_l I Z hw seq j d
  exact ⟨F,⟨γ,Y,j,b,S,idx,ra_height_part_iff_l.mpr ht,same,seq,fam⟩,
    fam.trace_l Z seq X⟩

/-- 从一阶索引记录中重建实际作用边及相干图。 -/
theoremₛ Eg_row_d.edge_l (hw : M.IsOmega ω) (row : Eg_row_d k ω B d L F) :
    ∃ X Y j A S, InnerModel.Ja_value_d B L X ∧ Ra_height_d L X ∧ Eg_edge_d k ω X Y j d L F ∧
      Ra_card_d L Y ∧ Ra_fin_map_d k X A Y A j ∧ (∀ x, M.mem x X → (M.mem x B ↔ M.mem x A)) ∧
      Fseq_space_d I ω L S ∧ Es_family_d I j d L S F ∧
    ∃ χ, M.mem χ L ∧ Eg_bound_d ω X j d L χ := by
  haveₛ⟨X,A,χ,γ,Y,j,b,S,idx,ht,same,seq,fam⟩ := row
  haveₛ⟨map,fin,sub,hull⟩ := idx.recover_l Z hw
  haveₛ⟨_,lx,ly,_,crit,dc,cl,card,_,bound,_⟩ := idx
  have ol := card.2.1
  have ls := ja_value_congr_l K ol lx (B := B) fun x h => (same x h).symm
  exact ⟨X,Y,j,A,S,ls,ra_height_part_iff_l.mp ht,
    ⟨ja_generated_source_l Z hw ol lx crit.source,ja_value_trans_l K ly,map,ol,ol.transitive _ cl _ dc,
      ⟨b,crit,sub⟩,hull,fam.trace_l Z seq X⟩,card,fin,same,seq,fam,χ,cl,bound⟩

end YesMetaZFC.SetTheory.LargeCardinal
